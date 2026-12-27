#!/usr/bin/env node
// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
/**
 * Standalone PerpUp v0.2-Alpha client. Talks to any Solana RPC endpoint and signs with your own Solana CLI key
 * file; it uses no PerpUp service, server or key. Every transaction is simulated first and only sent with --send.
 *
 * Usage: node client/perpup.mjs <command> [arguments] [--url <rpc>] [--keypair <file>] [--send] [--deployment devnet|<receipt.json>]
 *
 * Exit status: 0 success, 1 failure or refusal, 2 usage, 3 outcome unknown (check the printed signature on an
 * explorer before anything else), 4 expired (not found twice after the blockhash expired at finalized).
 *
 * Commands (amounts are atoms: 1 USDC = 1000000, 1 share = 1000000):
 *   info                                       program ids and accounts of the deployment
 *   curve <mint> [--owner <address>]           read a curve (and an owner's share and quote balances)
 *   open <mint>                                open the curve of a Mainnet token mint (you pay the rent)
 *   buy <mint> <quoteAtoms> [--min-shares n]   buy shares; the minimum defaults to the quoted amount
 *   sell <mint> <shares|all> [--min-quote n] [--accept-zero]
 *   reopen <mint>                              end a freeze after 600 s of cluster time
 *   graduate <mint> --venues <a>,<b> [--table <lookup table>]
 *                                              Aggregate the two FEED records and Graduate in one v0 transaction
 *   crank <mint>                               settle accrued trading fees through the fee splitter (80/20)
 *   start-wind-down <mint>                     Core StartWindDown once the mark is stale beyond the limit
 *   clear-dead-leg <mint> [--portfolio <a>]    Core ClearDeadLeg (default: the curve's vault portfolio)
 *   resolve <mint>                             Core ResolveMarket after wind-down
 *   claim-resolved <mint> [--portfolio <a>]    Core ClaimResolved
 *   portfolios <mint>                          list the portfolios with a leg in the curve's market (read-only;
 *                                              needs an endpoint that allows getProgramAccounts)
 *   resolve-market <mint>                      exit path B in one command: StartWindDown if stale, ClearDeadLeg for
 *                                              every portfolio with an open leg in this market, ResolveMarket,
 *                                              ClaimResolved for every portfolio (needs --send to run)
 *   claim <mint> <shares|all> --min-quote <n> [--accept-zero] [--forfeit-pnl] [--with-legs]
 *                                              redeem LP shares from the market's vault (settles fees first);
 *                                              --min-quote is required (a run with --min-quote 0 and no
 *                                              --send prints the simulated payout). Built only while the vault
 *                                              portfolio is flat; refused, with the options, while it holds a
 *                                              position or, in wind-down or after resolution, unsettled PnL
 *                                              (--forfeit-pnl claims without that PnL). --with-legs builds the
 *                                              22-account Claim alone: the caller must add RefreshLeg, and in an
 *                                              active market the Oracle Adapter crank before it, to the same
 *                                              transaction
 */
import {readFileSync, realpathSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
import {sellQuote, buyQuote} from '../protocol/generations/curve-first-1/release/rehearse-lib.mjs';
import {Connection, Keypair, decodeLookupTable, sendAndConfirm, simulate} from './lib/solana.mjs';
import {MKT} from '../protocol/generations/curve-first-1/release/rehearse-market.mjs';
import {CLAIM_CU_LIMIT, claimDecision, explainRefusal, vaultPosition} from './lib/claim.mjs';
import {marketPortfolios, marketState, resolveMarketFlow, statusName, windDownPlan} from './lib/exits.mjs';
import {GRADUATE_CU_LIMIT, associatedTokenAddress, build, curveFor, decodeCurveAccount, devnetDeployment, dexVaultOf, generation, marketFeedFor,
  migrationFor, mintSupply, receiptDeployment, recordFor, tokenAmount} from './lib/perpup.mjs';

export const DEFAULT_URL = 'https://api.devnet.solana.com';
export const TERMS = {feeBps: BigInt(generation.terms.fees.curveFeeBps), target: BigInt(generation.terms.fundingTargetUsdc) * 10n ** BigInt(generation.terms.launch.quoteDecimals)};

/** Parses `argv` into `{command, args, opts}`; flags without a value are booleans. */
export function parseArgs(argv) {
  const BOOLEAN = new Set(['--send', '--accept-zero', '--with-legs', '--forfeit-pnl', '--help']);
  const args = []; const opts = {};
  for (let i = 0; i < argv.length; i += 1) {
    const a = argv[i];
    if (!a.startsWith('--')) { args.push(a); continue; }
    if (BOOLEAN.has(a)) opts[a.slice(2)] = true;
    else if (i + 1 < argv.length) opts[a.slice(2)] = argv[++i];
    else throw new Error(`${a} needs a value`);
  }
  return {command: args.shift(), args, opts};
}

const atoms = (v, name) => { if (!/^\d+$/.test(v ?? '')) throw new Error(`${name} must be a whole number of atoms`); return BigInt(v); };

/** Loads the deployment: Devnet from the published manifest, or a local build receipt. */
export function loadDeployment(spec = 'devnet') {
  return spec === 'devnet' ? devnetDeployment() : receiptDeployment(JSON.parse(readFileSync(spec, 'utf8')));
}

async function context(opts) {
  const ids = loadDeployment(opts.deployment);
  const conn = new Connection(opts.url ?? DEFAULT_URL);
  if (ids.cluster === 'devnet') {
    const genesis = await conn.getGenesisHash();
    if (genesis !== ids.genesisHash) throw new Error(`the endpoint serves genesis ${genesis}, not Devnet (${ids.genesisHash})`);
  }
  return {ids, conn, opts};
}

const signer = opts => {
  if (!opts.keypair) throw new Error('--keypair <Solana CLI key file> is required to sign');
  return Keypair.fromFile(opts.keypair);
};

async function readCurve(cx, mint, {required = true} = {}) {
  const c = curveFor(cx.ids, mint);
  const acc = await cx.conn.getAccountInfo(c.curve);
  if (!acc) {
    if (required) throw new Error(`no curve exists for mint ${mint} (curve address ${c.curve}); open it first`);
    return {c, state: null};
  }
  if (acc.owner !== cx.ids.launch) throw new Error(`${c.curve} is not owned by the Launch`);
  return {c, state: decodeCurveAccount(acc.data)};
}

/** Simulates, and with --send submits, one transaction. Prints the outcome. */
async function run(cx, label, instructions, payer, signers = [], {tables = null, watch = null, explain = null} = {}) {
  const sim = await simulate(cx.conn, instructions, payer, signers, {tables, addresses: watch ? [watch] : undefined, preview: true});
  if (watch && sim.code === null && sim.accounts?.[0]) {
    const before = await balance(cx.conn, watch);
    console.log(`${label}: the simulation pays ${tokenAmount(sim.accounts[0]) - before} quote atoms into ${watch}`);
  }
  if (sim.code !== null) {
    console.log(`${label}: simulation refused with ${sim.code}${sim.unitsConsumed === null ? '' : ` after ${sim.unitsConsumed} compute units`}`);
    for (const l of sim.logs.slice(-8)) console.log(`  ${l}`);
    const why = explain?.(sim.code);
    if (why) console.log(`${label}: ${why}`);
    return {refused: sim.code};
  }
  if (!cx.opts.send) { console.log(`${label}: simulation ok${sim.unitsConsumed === null ? '' : `, ${sim.unitsConsumed} compute units`} (not sent; add --send to submit)`); return {simulated: true, unitsConsumed: sim.unitsConsumed}; }
  const r = await sendAndConfirm(cx.conn, instructions, payer, signers, {tables}).catch(error => {
    const why = explain?.(error.code);
    if (why) error.message = `${error.message}\n${label}: ${why}`;
    throw error;
  });
  console.log(`${label}: ${r.signature} confirmed in slot ${r.slot}${r.details === 'available' ? `, compute units ${r.computeUnits}` : ' (details unavailable)'}`);
  return r;
}

async function globalTable(cx) {
  const key = cx.opts.table ?? cx.ids.globalTable;
  if (!key) throw new Error('--table <address lookup table> is required for this deployment');
  const acc = await cx.conn.getAccountInfo(key);
  if (!acc) throw new Error(`lookup table ${key} not found`);
  return [{key, addresses: decodeLookupTable(acc.data)}];
}

const treasuryOf = ids => ids.treasuryAccount ?? associatedTokenAddress(ids.treasuryOwner, ids.quoteMint);
const balance = async (conn, k) => { const a = await conn.getAccountInfo(k); return a ? tokenAmount(a.data) : 0n; };

/** Buy and Sell need an Open curve (Launch 900 otherwise). */
function requireOpen(state, what) {
  if (state.phase === 'frozen') throw new Error(`the curve is frozen: Launch refuses a ${what} (900) until it graduates or is reopened (\`reopen\`, possible from cluster time ${state.frozenAt + BigInt(generation.terms.launch.reopenDelaySeconds)})`);
  if (state.phase !== 'open') throw new Error(`the curve is ${state.phase}: Launch refuses a ${what} (900)${state.phase === 'graduated' ? '; redeem shares with `claim`' : ''}`);
}

/** What a buy quote means for the curve's phase: this client sends the 9-account Buy, which never freezes a reopened curve. */
const buyTargetNote = q => (!q.reachesTarget ? ''
  : q.freezes ? ' (reaches the target: the curve freezes)'
    : ' (reaches the target; the curve was reopened, so this purchase leaves it open: shares can be sold until it graduates or freezes again)');

export const COMMANDS = {
  async info(cx) { console.log(JSON.stringify({...cx.ids, dexVault: dexVaultOf(cx.ids), treasuryAccount: treasuryOf(cx.ids)}, null, 2)); },

  async curve(cx, [mint]) {
    const {c, state} = await readCurve(cx, mint, {required: false});
    if (!state) { console.log(`no curve for ${mint} (curve address ${c.curve})`); return {missing: true}; }
    const supply = mintSupply((await cx.conn.getAccountInfo(c.shares)).data);
    const out = {curve: c.curve, ...state, shareSupply: supply, targetAtoms: TERMS.target,
      reopenAt: state.phase === 'frozen' ? state.frozenAt + BigInt(generation.terms.launch.reopenDelaySeconds) : null};
    if (cx.opts.owner) {
      out.ownerShares = await balance(cx.conn, associatedTokenAddress(cx.opts.owner, c.shares));
      out.ownerQuote = await balance(cx.conn, associatedTokenAddress(cx.opts.owner, cx.ids.quoteMint));
    }
    console.log(JSON.stringify(out, (_, v) => (typeof v === 'bigint' ? v.toString() : v), 2));
  },

  async open(cx, [mint]) {
    const w = signer(cx.opts);
    return run(cx, 'open', [build.open(cx.ids, w.publicKey, curveFor(cx.ids, mint))], w);
  },

  async buy(cx, [mint, amount]) {
    const w = signer(cx.opts);
    const {c, state} = await readCurve(cx, mint);
    const gross = atoms(amount, 'amount');
    requireOpen(state, 'buy');
    if (state.reserve >= TERMS.target) throw new Error(`the curve already holds the target (${TERMS.target} atoms): Launch refuses a buy (900). It stays open after a reopen until someone graduates it (\`graduate\`) or a holder sells`);
    const q = buyQuote(state, gross, TERMS);
    const min = cx.opts['min-shares'] !== undefined ? atoms(cx.opts['min-shares'], '--min-shares') : q.shares;
    console.log(`quote: spend ${q.spend} + fee ${q.fee} for ${q.shares} shares${buyTargetNote(q)}`);
    const treasury = treasuryOf(cx.ids);
    return run(cx, 'buy', [build.createAta(w.publicKey, w.publicKey, c.shares),
      build.buy(cx.ids, w.publicKey, associatedTokenAddress(w.publicKey, c.shares), associatedTokenAddress(w.publicKey, cx.ids.quoteMint), c, treasury, gross, min)], w);
  },

  async sell(cx, [mint, amount]) {
    const w = signer(cx.opts);
    const {c, state} = await readCurve(cx, mint);
    requireOpen(state, 'sell');
    const mine = associatedTokenAddress(w.publicKey, c.shares);
    const shares = amount === 'all' ? await balance(cx.conn, mine) : atoms(amount, 'shares');
    if (shares === 0n) throw new Error(`no shares to sell: ${amount === 'all' ? `${mine} holds none` : 'the amount is zero'} (Launch refuses zero shares with 902)`);
    const supply = mintSupply((await cx.conn.getAccountInfo(c.shares)).data);
    const q = sellQuote(state, shares, supply, TERMS);
    const min = cx.opts['min-quote'] !== undefined ? atoms(cx.opts['min-quote'], '--min-quote') : q.net;
    console.log(`quote: ${shares} shares pay ${q.net} (output ${q.output}, fee ${q.fee})${q.net === 0n && !cx.opts['accept-zero'] ? '; the sale pays nothing and is refused with 911 unless --accept-zero burns the shares on purpose' : ''}`);
    const treasury = treasuryOf(cx.ids);
    return run(cx, 'sell', [build.createAta(w.publicKey, w.publicKey, cx.ids.quoteMint),
      build.sell(cx.ids, w.publicKey, mine, associatedTokenAddress(w.publicKey, cx.ids.quoteMint), c, treasury, shares, min, cx.opts['accept-zero'] ? 1 : 0)], w);
  },

  async reopen(cx, [mint]) {
    const w = signer(cx.opts);
    return run(cx, 'reopen', [build.reopen(cx.ids, curveFor(cx.ids, mint))], w);
  },

  async graduate(cx, [mint]) {
    const w = signer(cx.opts);
    const venues = String(cx.opts.venues ?? '').split(',').map(Number);
    if (venues.length !== 2 || venues.some(v => !Number.isInteger(v) || v < 1)) throw new Error('--venues <a>,<b> names two registered venue ids');
    const c = curveFor(cx.ids, mint);
    const ev = {a: recordFor(cx.ids, mint, venues[0]), b: recordFor(cx.ids, mint, venues[1]), feed: marketFeedFor(cx.ids, mint)};
    const ixs = [build.computeLimit(GRADUATE_CU_LIMIT), build.aggregate(cx.ids, w.publicKey, ev.feed, ev.a, ev.b),
      build.graduate(cx.ids, w.publicKey, c, migrationFor(cx.ids, c), ev)];
    return run(cx, 'aggregate + graduate', ixs, w, [], {tables: await globalTable(cx)});
  },

  async crank(cx, [mint]) {
    const w = signer(cx.opts);
    const {c, state} = await readCurve(cx, mint);
    if (state?.phase !== 'graduated') throw new Error('the curve has not graduated');
    return run(cx, 'splitter crank', [build.splitterCrank(cx.ids, migrationFor(cx.ids, c), treasuryOf(cx.ids), state.splitBump)], w);
  },

  async 'start-wind-down'(cx, [mint]) {
    const w = signer(cx.opts);
    return run(cx, 'start wind-down', [build.startWindDown(cx.ids, migrationFor(cx.ids, curveFor(cx.ids, mint)), w.publicKey)], w);
  },

  async 'clear-dead-leg'(cx, [mint]) {
    const w = signer(cx.opts);
    const m = migrationFor(cx.ids, curveFor(cx.ids, mint));
    return run(cx, 'clear dead leg', [build.clearDeadLeg(cx.ids, m, cx.opts.portfolio ?? m.portfolio)], w);
  },

  async resolve(cx, [mint]) {
    const w = signer(cx.opts);
    return run(cx, 'resolve market', [build.resolveMarket(cx.ids, migrationFor(cx.ids, curveFor(cx.ids, mint)))], w);
  },

  async 'claim-resolved'(cx, [mint]) {
    const w = signer(cx.opts);
    const m = migrationFor(cx.ids, curveFor(cx.ids, mint));
    return run(cx, 'claim resolved', [build.claimResolved(cx.ids, m, cx.opts.portfolio ?? m.portfolio)], w);
  },

  async portfolios(cx, [mint]) {
    const state = await marketState(cx.conn, cx.ids, mint);
    if (!state) { console.log('the curve has no market (it has not graduated)'); return {missing: true}; }
    const list = await marketPortfolios(cx.conn, cx.ids, state.market);
    console.log(JSON.stringify({market: state.market, status: statusName(state.status),
      lastOracleSlot: String(state.lastOracleSlot), windDownPossibleAfterSlot: String(state.staleAfterSlot), portfolios: list}, null, 2));
  },

  async 'resolve-market'(cx, [mint]) {
    const w = signer(cx.opts);
    if (!cx.opts.send) {
      const state = await marketState(cx.conn, cx.ids, mint);
      if (!state) throw new Error('the curve has no market (it has not graduated)');
      const list = await marketPortfolios(cx.conn, cx.ids, state.market);
      const plan = windDownPlan({status: state.status, portfolios: list, now: BigInt(await cx.conn.getSlot()), staleAfterSlot: state.staleAfterSlot});
      console.log(`plan for market ${state.market} (status ${statusName(state.status)}): ${list.length} portfolio(s) with a leg here: ${plan.open.length} open, ${plan.flat.length} flat, ${plan.unsupported.length} not automated`);
      plan.steps.forEach((label, i) => console.log(`  ${i + 1}. ${label}${label.startsWith('ClaimResolved') ? ' (attempted; not sent if the leg is already gone, Core 125)' : ''}`));
      if (plan.blocked) console.log(`stops${plan.steps.length ? ' after these steps' : ''}: ${plan.blocked}`);
      else console.log(`each step depends on the previous one on chain${plan.startWindDown ? ', and the portfolios are read again after StartWindDown' : ''}; each step is simulated first and sent only if the simulation accepts it. Add --send to run them`);
      return {simulated: true};
    }
    const step = async (label, ixs) => {
      const sim = await simulate(cx.conn, ixs, w);
      if (sim.code !== null) { console.log(`${label}: refused ${sim.code}`); return {refused: sim.code}; }
      const r = await sendAndConfirm(cx.conn, ixs, w, []);
      console.log(`${label}: ${r.signature} slot ${r.slot}`);
      return r;
    };
    const waitForSlot = async slot => { while (BigInt(await cx.conn.getSlot()) <= slot) await new Promise(d => setTimeout(d, 400)); };
    const summary = await resolveMarketFlow({conn: cx.conn, ids: cx.ids, mint, caller: w.publicKey, step, waitForSlot, log: m => console.log(m)});
    console.log(JSON.stringify(summary, null, 2));
  },

  async claim(cx, [mint, amount]) {
    const w = signer(cx.opts);
    const {c, state} = await readCurve(cx, mint);
    if (state?.phase !== 'graduated') throw new Error('the curve has not graduated');
    const m = migrationFor(cx.ids, c);
    const holder = {owner: w.publicKey, shares: associatedTokenAddress(w.publicKey, c.shares), quote: associatedTokenAddress(w.publicKey, cx.ids.quoteMint)};
    const shares = amount === 'all' ? await balance(cx.conn, holder.shares) : atoms(amount, 'shares');
    if (cx.opts['min-quote'] === undefined) throw new Error('claim needs --min-quote <atoms>: the least you accept (run once with --min-quote 0 and without --send to see the payout)');
    const min = atoms(cx.opts['min-quote'], '--min-quote');
    // One read of what the decision depends on, so it is taken from a single state of the chain.
    const [portfolio, marketAccount] = (await cx.conn.getMultipleAccounts([m.portfolio, m.market])).value;
    if (!portfolio || portfolio.owner !== cx.ids.core) throw new Error(`the vault portfolio ${m.portfolio} is not an account of Core`);
    const decision = claimDecision({vault: vaultPosition(portfolio.data), status: marketAccount?.owner === cx.ids.core ? marketAccount.data[MKT.status] : null,
      mint, withLegs: Boolean(cx.opts['with-legs']), forfeitPnl: Boolean(cx.opts['forfeit-pnl'])});
    for (const note of decision.notes) console.log(`claim: ${note}`);
    if (decision.refuse) throw new Error(`claim not built: ${decision.refuse}`);
    const feed = cx.opts['with-legs'] ? marketFeedFor(cx.ids, mint) : null;
    const ixs = [build.computeLimit(CLAIM_CU_LIMIT), build.createAta(w.publicKey, w.publicKey, cx.ids.quoteMint),
      build.claim(cx.ids, holder, c, m, treasuryOf(cx.ids), shares, min, feed, cx.opts['accept-zero'] ? 1 : 0)];
    return run(cx, 'claim', ixs, w, [], {tables: cx.ids.globalTable || cx.opts.table ? await globalTable(cx) : null, watch: holder.quote, explain: explainRefusal});
  },
};

/** Exit status: 3 outcome unknown (check the printed signature), 4 expired (verified twice), 1 any other failure. */
export const exitCodeOf = error => (error?.outcomeUnknown ? 3 : error?.expired ? 4 : 1);

export async function main(argv) {
  const {command, args, opts} = parseArgs(argv);
  if (!command || opts.help || !COMMANDS[command]) {
    console.log(readFileSync(new URL(import.meta.url), 'utf8').split('\n */')[0].split('\n').filter(l => l.startsWith(' * ')).map(l => l.slice(3)).join('\n'));
    if (command && !COMMANDS[command]) console.error(`unknown command: ${command}`);
    return opts.help && !command ? 0 : 2;
  }
  const cx = await context(opts);
  const r = await COMMANDS[command](cx, args);
  return r?.refused !== undefined || r?.missing ? 1 : 0;
}

const IS_MAIN = (() => { try { return Boolean(process.argv[1]) && realpathSync(process.argv[1]) === realpathSync(fileURLToPath(import.meta.url)); } catch { return false; } })();
if (IS_MAIN) {
  main(process.argv.slice(2)).then(code => process.exit(code), error => { console.error(error.message); process.exit(exitCodeOf(error)); });
}
