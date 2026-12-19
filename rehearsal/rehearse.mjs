#!/usr/bin/env node
// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
/**
 * Outsider rehearsal of PerpUp v0.2-Alpha on a local validator this script starts itself. It uses no PerpUp key,
 * service or public endpoint; every wallet is generated here. Two profiles:
 *
 *   --profile draft    Fixture rehearsal, all seven journeys, on a draft build (fixture identities that no one holds a
 *                      key for, and the draft FEED publisher, whose secret is public by construction). Build first:
 *                        node rehearsal/draft-manifest.mjs --out draft.json   (prints the build command)
 *                        CURVE_FIRST_GENERATION_JSON=draft.json protocol/generations/curve-first-1/build.sh --profile draft
 *   --profile release  Exit demonstration against the exact release executables at their Devnet program ids: open,
 *                      buy, sell, buy to the target (freeze), Reopen refused before and accepted after 600 s of cluster
 *                      time, every holder sells out. It needs no publisher signature. Graduation, trading, claims and
 *                      wind-down need FEED evidence signed by the release publisher key, so they are shown only in the
 *                      draft profile with fixture identities, never against the release executables.
 *
 * Journeys (each asserts on-chain state, recomputed from the formulas the LiteSVM tests use):
 *   1  open a curve from a wallet unrelated to any PerpUp key
 *   2  buy, sell part, buy up to the target by a second holder (freezes)
 *   3  publisher round (Ed25519 + Observe x2 + Aggregate), then Aggregate + Graduate in one v0 transaction with an
 *      on-chain lookup table                                                               (draft only)
 *   4  one trade, then the fee-splitter Crank: 80/20 on treasury balance and vault capital (draft only)
 *   5  claims by two holders; the last is refused while the vault margins a position, paid after the trader closes
 *                                                                                           (draft only)
 *   6  disappearance: a frozen curve with no publisher ever; Reopen refused before 600 s, accepted after; sell out
 *   7  wind-down without the publisher: restart past the 2,667-slot staleness limit, StartWindDown, ClearDeadLeg,
 *      ResolveMarket, ClaimResolved, splitter Crank, every LP's Claim, the trader's withdrawal (draft only)
 *
 * Usage: node rehearsal/rehearse.mjs --profile draft|release [--build-dir protocol/.build/generations/curve-first-1]
 *          [--elf-dir <dir>] [--rpc-port 18999] [--out <result.json>]
 * Needs an Agave 4.3 release (solana-test-validator, agave-ledger-tool) on PATH or in PERPUP_SOLANA_BIN.
 */
import {createHash} from 'node:crypto';
import {mkdtempSync, readFileSync, realpathSync, writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {fileURLToPath} from 'node:url';
import {fixturePublisherSeed} from '../protocol/generations/curve-first-1/sources/feed/feed-constants.mjs';
import {DEX_SIZE, LAUNCH_ERR, PHASE, accounts, buyQuote, data, decodeCurve, fillGross, genesisAccount, initDexArgs, mintAccountJson, mintSupply,
  rehearsalInitDex, restartArgs, sellQuote, tokenAmount, validatorArgs} from '../protocol/generations/curve-first-1/release/rehearse-lib.mjs';
import {CORE_ERR, DEX, FEED, GRADUATE_CU_LIMIT, MKT, MKT_STATUS, PFL, POS_SCALE, PV, PVR, RECORD, claimPayout, feedSeeds, ix as mx, observationMessage,
  poolOf, recordSeeds, splitFee, tradeFee} from '../protocol/generations/curve-first-1/release/rehearse-market.mjs';
import {Keypair, decodeBase58, decodeLookupTable, encodeBase58, findProgramAddress, sendAndConfirm, simulate} from '../client/lib/solana.mjs';
import {CLOCK_SYSVAR, LOADER, SYSTEM_PROGRAM, TOKEN_PROGRAM, build, curveFor, decodeProgramData, devnetDeployment, generation, migrationFor,
  programDataAddress, tableKeys} from '../client/lib/perpup.mjs';
import {resolveMarketFlow} from '../client/lib/exits.mjs';
import {assertAgave, startOwnedValidator, stopValidator} from './validator.mjs';

const QUOTE = 10n ** BigInt(generation.terms.launch.quoteDecimals);
const TERMS = {feeBps: BigInt(generation.terms.fees.curveFeeBps), target: BigInt(generation.terms.fundingTargetUsdc) * QUOTE};
const REOPEN_DELAY = BigInt(generation.terms.launch.reopenDelaySeconds);
const TRADE_FEE_BPS = BigInt(generation.terms.fees.perpTradeFeeBps);
const STALENESS_SLOTS = BigInt(generation.terms.maxStalenessSlots);
// The Launch tests' evidence prices (launch_tests.rs PRICE_A, PRICE_B, PRICE_MEAN), E6 quote per whole base token.
const PRICE_A = 100_000_000n; const PRICE_B = 100_400_000n; const PRICE_MEAN = 100_200_000n;
const ELF_NAMES = {core: 'percolator.so', vault: 'percolator_vault.so', matcher: 'oracle_amm_matcher.so', adapter: 'oracle_adapter.so',
  splitter: 'perpup_fee_splitter.so', launch: 'perpup_launch.so', feed: 'perpup_feed.so'};
const MANIFEST_ROLE = {core: 'core', vault: 'vault', matcher: 'matcher', adapter: 'adapter', splitter: 'feeSplitter', launch: 'launch', feed: 'feed'};
const RECEIPT_ROLE = {core: 'core', vault: 'vault', matcher: 'matcher', adapter: 'oracleAdapter', splitter: 'feeSplitter', launch: 'launch', feed: 'feed'};

const sha256 = b => createHash('sha256').update(b).digest('hex');
const sleep = ms => new Promise(done => setTimeout(done, ms));
const eq = (name, a, b, what) => { if (a !== b) throw new Error(`${name}: ${what}: ${a} != ${b}`); };
const u64At = (d, o) => d.readBigUInt64LE(o);
const keyAt = (d, o) => encodeBase58(d.subarray(o, o + 32));
const opt = (args, name, dflt) => { const i = args.indexOf(name); return i === -1 ? dflt : args[i + 1]; };
const rentLocal = size => (128 + size) * 6960;

/** Sends, simulates and reads on behalf of the fee payer `w`; every step lands in `result.steps`. */
class Run {
  constructor(conn, w, result) { this.conn = conn; this.w = w; this.result = result; }
  async send(name, ixs, signers = [], assertions = {}, tables = null) {
    const r = await sendAndConfirm(this.conn, ixs, this.w, signers, {tables});
    const step = {step: name, ...r, ...(tables ? {format: 'v0'} : {}), ...assertions};
    this.result.steps.push(step);
    console.log(`ok   ${name} ${r.signature} cu=${r.computeUnits}`);
    return step;
  }
  async refused(name, ixs, code, signers = []) {
    const sim = await simulate(this.conn, ixs, this.w, signers);
    if (sim.code !== code) throw new Error(`${name}: expected Custom(${code}), got ${sim.code}`);
    this.result.steps.push({step: name, refused: `Custom(${code})`, method: 'simulateTransaction (no state change)'});
    console.log(`ok   ${name} refused Custom(${code})`);
  }
  async simulateCode(ixs, signers = []) { return (await simulate(this.conn, ixs, this.w, signers)).code; }
  async refusedAny(name, ixs, signers = []) {
    const code = await this.simulateCode(ixs, signers);
    if (code === null) throw new Error(`${name}: expected a refusal, the simulation succeeded`);
    this.result.steps.push({step: name, refused: String(code), method: 'simulateTransaction (no state change)'});
    console.log(`ok   ${name} refused ${code}`);
    return String(code);
  }
  async simulateAccounts(ixs, addresses) {
    const sim = await simulate(this.conn, ixs, this.w, [], {addresses});
    if (sim.code !== null) {
      const error = new Error(`simulation failed ${JSON.stringify(sim.code)} ${JSON.stringify(sim.logs.slice(-5))}`);
      error.code = sim.code;
      throw error;
    }
    return sim.accounts;
  }
  async maybe(k) { const a = await this.conn.getAccountInfo(k); return a ? a.data : null; }
  async account(k) { const d = await this.maybe(k); if (!d) throw new Error(`missing account ${k}`); return d; }
  async owner(k) { return (await this.conn.getAccountInfo(k))?.owner ?? null; }
  async bal(k) { return tokenAmount(await this.account(k)); }
  async curve(c) { return decodeCurve(await this.account(c.curve)); }
  async clock() { const d = await this.account(CLOCK_SYSVAR); return {slot: d.readBigUInt64LE(0), unix: d.readBigInt64LE(32)}; }
}

async function tokenAccount(run, mint, owner, name) {
  const acct = Keypair.generate();
  const lamports = await run.conn.getMinimumBalanceForRentExemption(165);
  await run.send(name, [build.createAccount(run.w.publicKey, acct.publicKey, lamports, 165, TOKEN_PROGRAM), build.initTokenAccount(acct.publicKey, mint, owner)], [acct]);
  return acct.publicKey;
}

async function buyExact(run, ctx, c, holder, gross, name) {
  const before = await run.curve(c);
  const supply0 = mintSupply(await run.account(c.shares));
  const q = buyQuote(before, gross, TERMS);
  const [wq, ws, esc, tre] = await Promise.all([run.bal(holder.quote), run.bal(holder.shares), run.bal(c.escrow), run.bal(ctx.treasury)]);
  await run.send(name, [{programId: ctx.launch, keys: accounts.trade(holder.owner, holder.shares, holder.quote, c, ctx.quoteMint, ctx.treasury), data: data.buy(gross, q.shares)}],
    [holder.kp], {gross: String(gross), spend: String(q.spend), fee: String(q.fee), shares: String(q.shares)});
  const after = await run.curve(c);
  eq(name, wq - await run.bal(holder.quote), q.paid, 'buyer paid');
  eq(name, await run.bal(holder.shares) - ws, q.shares, 'shares received');
  eq(name, await run.bal(c.escrow) - esc, q.spend, 'escrow received');
  eq(name, await run.bal(ctx.treasury) - tre, q.fee, 'treasury fee');
  eq(name, mintSupply(await run.account(c.shares)) - supply0, q.shares, 'supply');
  eq(name, after.reserve, q.after.reserve, 'reserve'); eq(name, after.vQuote, q.after.vQuote, 'virtual quote'); eq(name, after.vShares, q.after.vShares, 'virtual shares');
  eq(name, after.phase, q.freezes && before.reopened === 0 ? PHASE.frozen : PHASE.open, 'phase');
  return q;
}

async function sellExact(run, ctx, c, holder, shares, name) {
  const before = await run.curve(c);
  const supply = mintSupply(await run.account(c.shares));
  const q = sellQuote(before, shares, supply, TERMS);
  const [wq, esc, tre] = await Promise.all([run.bal(holder.quote), run.bal(c.escrow), run.bal(ctx.treasury)]);
  await run.send(name, [{programId: ctx.launch, keys: accounts.trade(holder.owner, holder.shares, holder.quote, c, ctx.quoteMint, ctx.treasury), data: data.sell(shares, q.net)}],
    [holder.kp], {shares: String(shares), output: String(q.output), fee: String(q.fee), net: String(q.net)});
  eq(name, await run.bal(holder.quote) - wq, q.net, 'seller received');
  eq(name, esc - await run.bal(c.escrow), q.output, 'escrow paid');
  eq(name, await run.bal(ctx.treasury) - tre, q.fee, 'treasury fee');
  eq(name, (await run.curve(c)).reserve, q.after.reserve, 'reserve');
  return q;
}

let mainnetSlot = 300_000_000n;
async function observation(run, ids, mint, index, price) {
  const venue = generation.terms.feed.venues[index];
  const {slot, unix} = await run.clock();
  mainnetSlot += 10n;
  return {genesis: decodeBase58(generation.terms.feed.genesisHash, 32), program: decodeBase58(ids.feed, 32), mint: Buffer.from(mint),
    quote: decodeBase58(generation.terms.feed.quoteMint, 32), venue: venue.id, baseDecimals: 9, quoteDecimals: generation.terms.feed.quoteDecimals,
    dex: decodeBase58(venue.dexProgram, 32), pool: poolOf(mint, venue.id), price, conf: price / 1_000n, obsSlot: mainnetSlot, obsTime: unix, signedSlot: slot};
}

/** The publisher's round transaction with the draft fixture publisher, relayed and paid by the rehearsal wallet. */
async function publisherRound(run, ids, pub, mint, pa, pb, name, {aggregate = true} = {}) {
  const last = run.lastObsTime?.get(Buffer.from(mint).toString('hex')) ?? -1n;
  while ((await run.clock()).unix <= last) await sleep(500);
  const obs = [await observation(run, ids, mint, 0, pa), await observation(run, ids, mint, 1, pb)];
  const records = obs.map(o => findProgramAddress(recordSeeds(mint, o.venue), ids.feed).address);
  const marketFeed = findProgramAddress(feedSeeds(mint), ids.feed).address;
  const ixs = [];
  obs.forEach((o, i) => {
    const message = observationMessage(o);
    ixs.push(mx.ed25519(pub.publicKeyBytes, pub.sign(message), message), mx.observe(ids.feed, run.w.publicKey, records[i]));
  });
  if (aggregate) ixs.push(mx.aggregate(ids.feed, run.w.publicKey, marketFeed, records[0], records[1]));
  const step = await run.send(name, ixs);
  (run.lastObsTime ??= new Map()).set(Buffer.from(mint).toString('hex'), obs[0].obsTime);
  for (const [i, r] of records.entries()) {
    const d = await run.account(r);
    eq(name, await run.owner(r), ids.feed, `record ${i} owner`);
    eq(name, d.subarray(0, 8).toString('latin1'), RECORD.magic, `record ${i} magic`);
    eq(name, u64At(d, RECORD.price), obs[i].price, `record ${i} price`);
  }
  if (aggregate) {
    const f = await run.account(marketFeed);
    eq(name, f.length, FEED.size, 'market feed size');
    eq(name, u64At(f, FEED.price), (pa + pb) / 2n, 'market feed price = mean of the two venues');
    eq(name, keyAt(f, FEED.recordA), records[0], 'feed source A');
    eq(name, keyAt(f, FEED.recordB), records[1], 'feed source B');
  }
  return {a: records[0], b: records[1], feed: marketFeed, step};
}

/** An on-chain address lookup table holding `addresses`, active once its creation slot has passed. */
async function lookupTable(run, addresses, name, {freeze = false} = {}) {
  const recentSlot = await run.conn.getSlot('finalized');
  const {table, instruction} = build.createLookupTable(run.w.publicKey, run.w.publicKey, recentSlot);
  await run.send(`${name}: create lookup table`, [instruction]);
  for (let i = 0; i < addresses.length; i += 20) {
    await run.send(`${name}: extend lookup table`, [build.extendLookupTable(table, run.w.publicKey, run.w.publicKey, addresses.slice(i, i + 20))]);
  }
  if (freeze) await run.send(`${name}: freeze lookup table`, [build.freezeLookupTable(table, run.w.publicKey)]);
  const start = await run.conn.getSlot();
  while ((await run.conn.getSlot()) <= start + 1) await sleep(400);
  const t = {key: table, addresses: decodeLookupTable(await run.account(table))};
  eq(name, t.addresses.length, addresses.length, 'lookup table entries');
  return t;
}

/** The program set: release (manifest hashes, Devnet ids) or draft (a draft build receipt). */
function programSet(profile, argv) {
  const buildDir = opt(argv, '--build-dir', 'protocol/.build/generations/curve-first-1');
  const elfDir = opt(argv, '--elf-dir', join(buildDir, 'elf'));
  if (profile === 'release') {
    const manifest = JSON.parse(readFileSync(new URL('../protocol/devnet/releases/2026-12-17-curve-first-1-devnet.json', import.meta.url), 'utf8'));
    const ids = devnetDeployment(manifest);
    return {ids, programs: Object.keys(ELF_NAMES).map(role => ({role, id: ids[role], path: join(elfDir, ELF_NAMES[role]), sha256: manifest.sha256[MANIFEST_ROLE[role]]}))};
  }
  const how = 'build it first: node rehearsal/draft-manifest.mjs --out draft.json, then run the printed command';
  let receipt;
  try { receipt = JSON.parse(readFileSync(join(buildDir, 'build-receipt.json'), 'utf8')); } catch { throw new Error(`--profile draft: no build receipt in ${buildDir}; ${how}`); }
  if (receipt.identityProfile !== 'draft') throw new Error(`--profile draft: the receipt in ${buildDir} is a ${receipt.identityProfile} build, not a draft build (draft and release builds share this directory); ${how}`);
  const ids = {...receipt.identities, globalTable: null};
  return {ids, receipt, programs: Object.keys(ELF_NAMES).map(role => ({role, id: ids[role], path: join(elfDir, receipt.programs[RECEIPT_ROLE[role]].elf),
    sha256: receipt.programs[RECEIPT_ROLE[role]].sha256}))};
}

export async function rehearse(argv) {
  const profile = opt(argv, '--profile');
  if (!['draft', 'release'].includes(profile)) throw new Error('--profile draft|release is required');
  const validatorVersion = assertAgave();
  const {ids, programs} = programSet(profile, argv);
  for (const p of programs) {
    const bytes = readFileSync(p.path);
    if (sha256(bytes) !== p.sha256) {
      throw new Error(`${p.role}: ${p.path} is not the expected ELF (${sha256(bytes)} != ${p.sha256})` + (profile === 'release'
        ? '; draft and release builds write the same directory: rebuild with build.sh --profile release, or pass --elf-dir' : ''));
    }
    p.bytes = bytes;
  }
  const pub = profile === 'draft' ? new Keypair(fixturePublisherSeed()) : null;
  if (pub && pub.publicKey !== ids.feedPublisher) throw new Error('the draft build does not compile the fixture publisher');
  const rpcPort = Number(opt(argv, '--rpc-port', '18999'));
  const tmp = mkdtempSync(join(tmpdir(), 'perpup-rehearsal-'));
  const W = Keypair.generate();
  const quoteJson = join(tmp, 'quote-mint.json');
  writeFileSync(quoteJson, JSON.stringify(mintAccountJson(ids.quoteMint, {decimals: Number(generation.terms.launch.quoteDecimals), mintAuthority: W.publicKeyBytes,
    freezeAuthority: Keypair.generate().publicKeyBytes, lamports: rentLocal(82)})));
  const dexJson = join(tmp, 'dex.json');
  writeFileSync(dexJson, JSON.stringify(genesisAccount(ids.dex, ids.core, Buffer.alloc(DEX_SIZE), rentLocal(DEX_SIZE))));
  const ledger = join(tmp, 'ledger');
  const vArgs = validatorArgs({ledger, rpcPort, mint: W.publicKey, programs: programs.map(p => ({id: p.id, elf: p.path})),
    accountFiles: [{address: ids.quoteMint, file: quoteJson}, {address: ids.dex, file: dexJson}]});
  const result = {profile, ranAt: new Date().toISOString(), validator: validatorVersion, wallet: W.publicKey, programs: [], journeys: {}, steps: [],
    terms: {feeBps: Number(TERMS.feeBps), targetAtoms: String(TERMS.target), reopenDelaySeconds: Number(REOPEN_DELAY)},
    substitutes: [
      `quote mint ${ids.quoteMint}: a local 6-decimal SPL mint (mint authority: the rehearsal wallet; a throwaway freeze authority that never acts) preloaded at genesis`,
      `DEX account ${ids.dex}: preloaded as a zeroed ${DEX_SIZE}-byte Core-owned account; InitDex then runs for real`,
      'programs: loaded at genesis with --upgradeable-program ... none (the test validator records the authority as the System program id, which no key can sign for)',
      'clock: the 600 s reopen delay is waited in real time; --warp-slot moves slots, not Clock.unix_timestamp',
      ...(pub ? [`FEED observations: signed by the draft fixture publisher ${pub.publicKey} (public secret), with synthetic Mainnet pools and the Launch tests' prices`] : []),
    ]};
  let validator = await startOwnedValidator({args: vArgs, ledger, rpcPort});
  const run = new Run(validator.conn, W, result);
  const out = opt(argv, '--out', join(tmpdir(), `perpup-rehearsal-${profile}.json`));
  try {
    result.validatorGenesis = validator.genesis;
    for (const p of programs) {
      const acc = await run.conn.getAccountInfo(p.id);
      const pdAcc = acc?.owner === LOADER ? await run.conn.getAccountInfo(programDataAddress(acc.data)) : null;
      const pd = pdAcc ? decodeProgramData(pdAcc.data) : null;
      const immutable = pd && (pd.authority === null || pd.authority === SYSTEM_PROGRAM);
      const matches = pd && pd.bytes.subarray(0, p.bytes.length).equals(p.bytes) && pd.bytes.subarray(p.bytes.length).every(b => b === 0);
      if (!acc?.executable || !immutable || !matches) throw new Error(`${p.role}: not loaded as the exact immutable ELF`);
      result.programs.push({role: p.role, id: p.id, sha256: p.sha256, onChainBytesMatch: true, upgradeAuthority: pd.authority});
    }
    const ctx = {launch: ids.launch, quoteMint: ids.quoteMint};
    const P = {...ids, dexVault: initDexArgs(generation, ids).dexVault};
    await run.send('setup: InitDex (allowFreeze 1, as on Devnet)', [rehearsalInitDex(generation, ids, W.publicKey)]);
    const globalTable = await lookupTable(run, tableKeys(ids), 'setup: global', {freeze: true});
    ctx.treasury = await tokenAccount(run, ids.quoteMint, ids.treasuryOwner, 'setup: treasury quote account');
    const person = async (label, amount) => {
      const kp = Keypair.generate();
      const q = await tokenAccount(run, ids.quoteMint, kp.publicKey, `setup: ${label} quote account`);
      await run.send(`setup: mint ${amount / QUOTE} quote to ${label}`, [build.mintTo(ids.quoteMint, q, W.publicKey, amount)]);
      return {kp, owner: kp.publicKey, quote: q};
    };
    const opener = Keypair.generate();
    await run.send('setup: fund the unrelated opener', [build.transfer(W.publicKey, opener.publicKey, 1_000_000_000n)]);
    const freshMints = [];
    const openCurve = async label => {
      const mint = Keypair.generate().publicKey;
      freshMints.push(mint);
      const c = curveFor(ids, mint);
      const step = await run.send(`${label}: Open by the unrelated wallet`, [build.open(ids, opener.publicKey, c)], [opener], {curve: c.curve, mint});
      const state = await run.curve(c);
      eq(label, await run.owner(c.curve), ids.launch, 'curve owner');
      eq(label, state.phase, PHASE.open, 'phase'); eq(label, state.reserve, 0n, 'reserve');
      eq(label, mintSupply(await run.account(c.shares)), 0n, 'share supply');
      return {c, step};
    };
    const shareAccount = async (h, c, label) => ({...h, shares: await tokenAccount(run, c.shares, h.owner, `${label}: share account`)});
    const h1 = await person('holder 1', 1_000n * QUOTE);
    const h2 = await person('holder 2', 1_000n * QUOTE);
    const h3 = await person('holder 3', 1_000n * QUOTE);
    let minted = 3_000n * QUOTE;

    // Journey 1: Open by a wallet unrelated to any PerpUp key.
    const A = await openCurve('curve A');
    result.journeys['1'] = {status: 'ran', curve: A.c.curve, computeUnits: A.step.computeUnits};
    // Journey 6 starts now so its 600 s run alongside the others: curve B, frozen, no publisher ever.
    const B = await openCurve('curve B');
    const b3 = await shareAccount(h3, B.c, 'curve B holder 3');
    await buyExact(run, ctx, B.c, b3, fillGross(await run.curve(B.c), TERMS), 'curve B: holder 3 buys to the target (freezes)');
    const frozenB = {at: (await run.curve(B.c)).frozenAt, slot: (await run.clock()).slot};
    await run.refused('curve B: Reopen before 600 s', [build.reopen(ids, B.c)], LAUNCH_ERR.tooEarly);

    // Journey 2: buy, sell part, second holder buys to the target.
    const a1 = await shareAccount(h1, A.c, 'curve A holder 1');
    const a2 = await shareAccount(h2, A.c, 'curve A holder 2');
    const b1 = await buyExact(run, ctx, A.c, a1, 200n * QUOTE, 'curve A: holder 1 buys 200');
    await sellExact(run, ctx, A.c, a1, b1.shares / 3n, 'curve A: holder 1 sells a third');
    await buyExact(run, ctx, A.c, a2, fillGross(await run.curve(A.c), TERMS), 'curve A: holder 2 buys to the target (freezes)');
    await run.refused('curve A: Buy while frozen', [{programId: ids.launch, keys: accounts.trade(a1.owner, a1.shares, a1.quote, A.c, ids.quoteMint, ctx.treasury), data: data.buy(QUOTE, 1)}],
      LAUNCH_ERR.badState, [h1.kp]);
    eq('journey 2', (await run.curve(A.c)).reserve, TERMS.target, 'reserve at the target');
    result.journeys['2'] = {status: 'ran', reserve: String(TERMS.target), phase: 'frozen'};

    const held = [h1.quote, h2.quote, h3.quote, ctx.treasury, P.dexVault, A.c.escrow, B.c.escrow];
    let extra = null;
    if (pub) {
      extra = await draftJourneys({run, ids, P, ctx, pub, A, a1, a2, globalTable, person, openCurve, shareAccount, vArgs, ledger, rpcPort, result});
      held.push(...extra.held);
      minted += extra.minted;
    }

    // Journey 6: curve B never had a publisher; reopen after 600 s of cluster time; the holder sells out.
    const recordB = findProgramAddress(recordSeeds(B.c.mint, generation.terms.feed.venues[0].id), ids.feed).address;
    eq('journey 6', await run.maybe(recordB), null, 'no FEED record ever written for curve B');
    console.log(`wait until Clock.unix_timestamp >= ${frozenB.at + REOPEN_DELAY} (real time, up to 10 minutes)`);
    while ((await run.clock()).unix < BigInt(frozenB.at) + REOPEN_DELAY) await sleep(5000);
    const escrowB = await run.bal(B.c.escrow);
    const now = await run.clock();
    await run.send('curve B: Reopen after 600 s (any fee payer)', [build.reopen(ids, B.c)], [], {clockUnix: String(now.unix), frozenAt: String(frozenB.at)});
    const reopened = await run.curve(B.c);
    eq('journey 6', reopened.phase, PHASE.open, 'phase'); eq('journey 6', reopened.reopened, 1, 'reopened flag');
    eq('journey 6', await run.bal(B.c.escrow), escrowB, 'reopen moves no funds');
    const sale = await sellExact(run, ctx, B.c, b3, await run.bal(b3.shares), 'curve B: holder 3 sells every share (whole reserve)');
    eq('journey 6', await run.bal(B.c.escrow), 0n, 'escrow empty'); eq('journey 6', mintSupply(await run.account(B.c.shares)), 0n, 'supply 0');
    result.journeys['6'] = {status: 'ran', secondsFrozen: String(now.unix - BigInt(frozenB.at)), net: String(sale.net)};
    if (extra) validator = await extra.finish(validator);

    if (!pub) {
      // Exit demonstration on curve A as well: frozen at the target, reopened, both holders sell out.
      await run.send('curve A: Reopen after 600 s', [build.reopen(ids, A.c)]);
      for (const [label, h] of [['holder 1', a1], ['holder 2', a2]]) await sellExact(run, ctx, A.c, h, await run.bal(h.shares), `curve A: ${label} sells every share`);
      eq('exit demonstration', await run.bal(A.c.escrow), 0n, 'curve A escrow empty');
      eq('exit demonstration', mintSupply(await run.account(A.c.shares)), 0n, 'curve A supply 0');
      result.journeys.exitDemonstration = {status: 'ran', note: 'release executables: open, buy, sell, freeze at target, reopen after 600 s, every holder sold out'};
      result.notRunAgainstRelease = ['3 graduate', '4 trade and splitter crank', '5 claims', '7 wind-down, resolution and claims'].map(j =>
        `${j}: needs FEED evidence signed by the release publisher key; shown with fixture identities in --profile draft`);
    }
    let total = 0n; for (const k of held) total += await run.bal(k);
    eq('conservation', total, minted, 'every minted quote atom is in a holder, the treasury, the DEX vault or an escrow');
    result.final = {quoteMinted: String(minted), quoteAccounted: String(total)};
    result.outcome = 'passed';
  } catch (error) {
    result.outcome = `failed: ${error.message}`;
    throw error;
  } finally {
    validator.child.kill('SIGTERM');
    writeFileSync(out, JSON.stringify(result, (_, v) => (typeof v === 'bigint' ? v.toString() : v), 2) + '\n');
    console.log(`result: ${out} (${result.outcome})`);
  }
  return result;
}

const pflCap = d => u64At(d, PFL.freeCapital) + u64At(d, PFL.lockedMm);

/** Journeys 3, 4, 5 and 7, which need FEED evidence: draft profile only. `finish` runs journey 7's wind-down and returns the restarted validator. */
async function draftJourneys({run, ids, P, ctx, pub, A, a1, a2, globalTable, person, openCurve, shareAccount, vArgs, ledger, rpcPort, result}) {
  const W = run.w;
  const trader = await person('trader', 100n * QUOTE);
  const h4 = await person('holder 4', 1_000n * QUOTE);
  const h5 = await person('holder 5', 1_000n * QUOTE);
  const trader2 = await person('trader 2', 100n * QUOTE);

  // Journey 3: publisher round, then Aggregate + Graduate in one v0 transaction with the lookup table.
  const m = migrationFor(ids, A.c);
  const round = await publisherRound(run, ids, pub, A.c.mint, PRICE_A, PRICE_B, 'curve A: publisher round (Ed25519 + Observe x2 + Aggregate)');
  const ev = {a: round.a, b: round.b, feed: round.feed};
  const feedBefore = await run.account(ev.feed);
  const escrowBefore = await run.bal(A.c.escrow); const dexBefore = await run.bal(P.dexVault);
  const grad = await run.send('curve A: Aggregate + Graduate (v0, global lookup table)', [mx.computeLimit(GRADUATE_CU_LIMIT),
    mx.aggregate(ids.feed, W.publicKey, ev.feed, ev.a, ev.b), mx.graduate(P, W.publicKey, A.c, m, ev)], [], {}, [globalTable]);
  eq('journey 3', grad.lookedUp, 10, 'ten keys from the global table');
  eq('journey 3', (await run.curve(A.c)).phase, PHASE.graduated, 'phase');
  eq('journey 3', escrowBefore, TERMS.target, 'escrow held the target');
  eq('journey 3', await run.bal(A.c.escrow), 0n, 'escrow emptied');
  eq('journey 3', await run.bal(P.dexVault) - dexBefore, TERMS.target, 'target arrived in the DEX vault');
  eq('journey 3', u64At(await run.account(m.vault), PV.totalShares), TERMS.target, 'vault shares = deposit');
  eq('journey 3', u64At(await run.account(m.market), MKT.markPrice), u64At(feedBefore, FEED.price), 'market born at the aggregate price');
  eq('journey 3', keyAt(await run.account(m.market), MKT.rewardRecipient), m.recipient, 'rewardRecipient = splitter PDA');
  result.journeys['3'] = {status: 'ran', graduate: {computeUnits: grad.computeUnits, wireBytes: grad.wireBytes, staticKeys: grad.staticKeys, lookedUp: grad.lookedUp}};

  // Journey 4: one trade, then the splitter Crank.
  const tpfl = Keypair.generate();
  await run.send('trader: create portfolio account', [build.createAccount(W.publicKey, tpfl.publicKey, await run.conn.getMinimumBalanceForRentExemption(PFL.size), PFL.size, ids.core)], [tpfl]);
  await run.send('trader: InitPortfolio', [mx.initPortfolio(P, tpfl.publicKey, trader.owner)], [trader.kp]);
  await run.send('trader: deposit 50 quote', [mx.depositCollateral(P, tpfl.publicKey, trader.owner, trader.quote, 50n * QUOTE)], [trader.kp]);
  const r4 = await publisherRound(run, ids, pub, A.c.mint, PRICE_MEAN, PRICE_MEAN, 'curve A: publisher round at the mean');
  const qty = (POS_SCALE * POS_SCALE / PRICE_MEAN) * 5n;
  const reward0 = u64At(await run.account(m.market), MKT.rewardAccrued);
  await run.send('trader: Adapter crank + trade (long)', [mx.adapterCrank(P, m, r4.feed),
    mx.trade(P, m, tpfl.publicKey, trader.owner, r4.feed, {maxQty: qty, limitPrice: PRICE_MEAN * 102n / 100n})], [trader.kp]);
  const mark = u64At(await run.account(m.market), MKT.markPrice);
  const accrued = u64At(await run.account(m.market), MKT.rewardAccrued) - reward0;
  eq('journey 4', accrued, tradeFee(qty, mark, TRADE_FEE_BPS), 'reward accrued = 30 bps on both opening sides');
  const [t0, c0] = [await run.bal(ctx.treasury), pflCap(await run.account(m.portfolio))];
  await run.send('stranger: fee-splitter Crank', [mx.splitterCrank(P, m, ctx.treasury, (await run.account(A.c.curve))[11])]);
  const split = splitFee(accrued);
  eq('journey 4', await run.bal(ctx.treasury) - t0, split.treasury, 'treasury +20 %');
  eq('journey 4', pflCap(await run.account(m.portfolio)) - c0, split.lp, 'vault portfolio capital +80 %');
  eq('journey 4', u64At(await run.account(m.market), MKT.rewardAccrued), 0n, 'reward settled');
  result.journeys['4'] = {status: 'ran', feeAccrued: String(accrued), toTreasury: String(split.treasury), toLpCapital: String(split.lp)};

  // Journey 5: both holders claim; the last holder is refused while the vault margins the open position.
  const claimTx = async (label, h) => {
    const rr = await publisherRound(run, ids, pub, A.c.mint, PRICE_MEAN, PRICE_MEAN, `curve A: publisher round before the ${label} claim`);
    let align = [mx.adapterCrank(P, m, rr.feed), mx.refreshLeg(P, m, m.portfolio)];
    let state; let flat = false;
    try { state = await run.simulateAccounts(align, [m.portfolio, m.vault, m.receipt, m.market]); } catch (error) {
      if (error.code !== CORE_ERR.legNotFound) throw error;
      flat = true; align = [];
      state = await Promise.all([m.portfolio, m.vault, m.receipt, m.market].map(k => run.account(k)));
    }
    const [pflD, vaultD, rcptD, mktD] = state;
    const shares = await run.bal(h.shares);
    const pending = splitFee(u64At(mktD, MKT.rewardAccrued));
    const {burn, payout} = claimPayout({shares, supply: mintSupply(await run.account(A.c.shares)), held: u64At(rcptD, PVR.shares),
      totalShares: u64At(vaultD, PV.totalShares), capital: pflCap(pflD) + pending.lp});
    return {ixs: [...align, mx.claim(P, h, A.c, m, ctx.treasury, shares, payout, flat ? null : rr.feed)], shares, burn, payout, pending, flat};
  };
  const claims = [];
  const claimExact = async (label, h) => {
    const c5 = await claimTx(label, h);
    const [q0, t0b] = [await run.bal(h.quote), await run.bal(ctx.treasury)];
    await run.send(`curve A: ${label} claims`, c5.ixs, [h.kp], {burn: String(c5.burn), payout: String(c5.payout)});
    eq('journey 5', await run.bal(h.quote) - q0, c5.payout, `${label} paid exactly floor(burn * capital / totalShares)`);
    eq('journey 5', await run.bal(ctx.treasury) - t0b, c5.pending.treasury, `${label}: claim settled 20 % of accrued fees`);
    eq('journey 5', await run.bal(h.shares), 0n, `${label} shares burned`);
    claims.push({holder: label, burn: String(c5.burn), payout: String(c5.payout)});
  };
  await claimExact('holder 1', a1);
  const last = await claimTx('holder 2', a2);
  await run.refused('curve A: last holder claim while the vault holds a position', last.ixs, CORE_ERR.insufficientFunds, [a2.kp]);
  const rc = await publisherRound(run, ids, pub, A.c.mint, PRICE_MEAN, PRICE_MEAN, 'curve A: publisher round before the trader closes');
  await run.send('trader: Adapter crank + leg refreshes + closing trade (short)', [mx.adapterCrank(P, m, rc.feed), mx.refreshLeg(P, m, m.portfolio),
    mx.refreshLeg(P, m, tpfl.publicKey), mx.trade(P, m, tpfl.publicKey, trader.owner, rc.feed, {long: false, maxQty: qty, limitPrice: PRICE_MEAN * 98n / 100n})], [trader.kp]);
  await claimExact('holder 2', a2);
  eq('journey 5', mintSupply(await run.account(A.c.shares)), 0n, 'share supply 0');
  result.journeys['5'] = {status: 'ran', claims, lastHolderWhilePositionOpen: 'refused: Core insufficientFunds (108)'};

  // Journey 7 preparation: curve C graduated with LP shares outstanding and one open trader position.
  const C = await openCurve('curve C');
  const c4 = await shareAccount(h4, C.c, 'curve C holder 4');
  const c5 = await shareAccount(h5, C.c, 'curve C holder 5');
  await buyExact(run, ctx, C.c, c4, 200n * QUOTE, 'curve C: holder 4 buys 200');
  await buyExact(run, ctx, C.c, c5, fillGross(await run.curve(C.c), TERMS), 'curve C: holder 5 buys to the target (freezes)');
  const mC = migrationFor(ids, C.c);
  const rC = await publisherRound(run, ids, pub, C.c.mint, PRICE_A, PRICE_B, 'curve C: publisher round');
  await run.send('curve C: Aggregate + Graduate (v0)', [mx.computeLimit(GRADUATE_CU_LIMIT), mx.aggregate(ids.feed, W.publicKey, rC.feed, rC.a, rC.b),
    mx.graduate(P, W.publicKey, C.c, mC, {a: rC.a, b: rC.b, feed: rC.feed})], [], {}, [globalTable]);
  const t2pfl = Keypair.generate();
  const t2 = t2pfl.publicKey;
  await run.send('trader 2: create portfolio account', [build.createAccount(W.publicKey, t2, await run.conn.getMinimumBalanceForRentExemption(PFL.size), PFL.size, ids.core)], [t2pfl]);
  await run.send('trader 2: InitPortfolio', [mx.initPortfolio(P, t2, trader2.owner)], [trader2.kp]);
  await run.send('trader 2: deposit 50 quote', [mx.depositCollateral(P, t2, trader2.owner, trader2.quote, 50n * QUOTE)], [trader2.kp]);
  const rC2 = await publisherRound(run, ids, pub, C.c.mint, PRICE_MEAN, PRICE_MEAN, 'curve C: last publisher round (the publisher stops after it)');
  await run.send('trader 2: Adapter crank + trade (long), the last trade on curve C', [mx.adapterCrank(P, mC, rC2.feed),
    mx.trade(P, mC, t2, trader2.owner, rC2.feed, {maxQty: qty, limitPrice: PRICE_MEAN * 102n / 100n})], [trader2.kp]);
  const lastOracleC = u64At(await run.account(mC.market), MKT.lastOracleSlot);
  const stranger = Keypair.generate();
  await run.refused('curve C: StartWindDown before the staleness limit', [mx.startWindDown(P, mC, stranger.publicKey)], CORE_ERR.oracleNotStale, [stranger]);

  // Journey 7 continues after journey 6's ten-minute wait, as in the release rehearsal: the validator then restarts on a
  // ledger whose snapshots already hold curve C's market.
  const finish = async validator => {
    // Journey 7: restart the validator on its own ledger past the staleness limit; every account persists.
    const beforeWarp = await run.clock();
    const warpSlot = [beforeWarp.slot + 100n, lastOracleC + STALENESS_SLOTS + 100n].reduce((a, b) => (a > b ? a : b));
    const genesis = validator.genesis;
    await stopValidator(validator.child);
    validator = await startOwnedValidator({args: restartArgs(vArgs, warpSlot), ledger, rpcPort, checkPorts: false});
    eq('journey 7', validator.genesis, genesis, 'the restarted validator serves the same ledger');
    run.conn = validator.conn;
    eq('journey 7', (await run.clock()).slot >= warpSlot, true, 'validator warped past the staleness limit');
    // Exit path B through the client's own code (client/lib/exits.mjs), as an outsider would run it: portfolio
    // discovery by getProgramAccounts, StartWindDown, ClearDeadLeg for each, ResolveMarket, ClaimResolved.
    const step = async (label, ixs) => {
      const code = await run.simulateCode(ixs, [stranger]);
      if (code !== null) { run.result.steps.push({step: `stranger: ${label}`, refused: String(code)}); console.log(`ok   stranger: ${label} refused ${code} (reported)`); return {refused: code}; }
      return run.send(`stranger: ${label}`, ixs, [stranger]);
    };
    const waitForSlot = async slot => { while ((await run.clock()).slot <= slot) await sleep(400); };
    // First run stops after its first ClearDeadLeg, as a crash would; the second run must resume from chain state
    // (the cleared leg is flat now and must not be sent again) and finish the resolution.
    const interrupted = new Error('simulated interruption after the first ClearDeadLeg');
    let firstRun = null;
    await resolveMarketFlow({conn: run.conn, ids, mint: encodeBase58(C.c.mint), caller: stranger.publicKey, step, waitForSlot, hooks: {
      afterWindDown: async () => {
        eq('journey 7', (await run.account(mC.market))[MKT.status], MKT_STATUS.windDown, 'market status WindDown');
        await run.refusedAny('trader 2: trade after wind-down start', [mx.trade(P, mC, t2, trader2.owner, rC2.feed, {maxQty: qty, limitPrice: PRICE_MEAN * 102n / 100n})], [trader2.kp]);
      },
      afterClear: async address => { firstRun = address; throw interrupted; },
    }}).then(() => { throw new Error('the interrupted run did not stop'); }, error => { if (error !== interrupted) throw error; });
    eq('journey 7', (await run.account(mC.market))[MKT.status], MKT_STATUS.windDown, 'still WindDown after the interruption');
    const flow = await resolveMarketFlow({conn: run.conn, ids, mint: encodeBase58(C.c.mint), caller: stranger.publicKey, step, waitForSlot});
    eq('journey 7', flow.cleared.includes(firstRun), false, 'the restart does not clear the already cleared leg again');
    eq('journey 7', JSON.stringify([firstRun, ...flow.cleared].sort()), JSON.stringify([t2, mC.portfolio].sort()), 'both open legs cleared across the two runs, each once');
    eq('journey 7', u64At(await run.account(mC.market), MKT.oiLong), 0n, 'open interest long 0');
    eq('journey 7', (await run.account(mC.market))[MKT.status], MKT_STATUS.resolved, 'market status Resolved');
    for (const [k, v] of Object.entries(flow.claimResolved)) if (v.startsWith('refused')) throw new Error(`ClaimResolved ${k}: ${v}`);
    const pendingC = u64At(await run.account(mC.market), MKT.rewardAccrued);
    const [tc0, cc0] = [await run.bal(ctx.treasury), pflCap(await run.account(mC.portfolio))];
    await run.send('stranger: fee-splitter Crank (curve C)', [mx.splitterCrank(P, mC, ctx.treasury, (await run.account(C.c.curve))[11])]);
    const splitC = splitFee(pendingC);
    eq('journey 7', await run.bal(ctx.treasury) - tc0, splitC.treasury, 'treasury +20 % of the settled reward');
    eq('journey 7', pflCap(await run.account(mC.portfolio)) - cc0, splitC.lp, 'vault capital +80 % of the settled reward');
    const lpClaims = [];
    for (const [label, h] of [['holder 4', c4], ['holder 5', c5]]) {
      const shares = await run.bal(h.shares);
      const {burn, payout} = claimPayout({shares, supply: mintSupply(await run.account(C.c.shares)), held: u64At(await run.account(mC.receipt), PVR.shares),
        totalShares: u64At(await run.account(mC.vault), PV.totalShares), capital: pflCap(await run.account(mC.portfolio))});
      const q0 = await run.bal(h.quote);
      await run.send(`curve C: ${label} claims after resolution`, [mx.claim(P, h, C.c, mC, ctx.treasury, shares, payout, rC2.feed)], [h.kp], {burn: String(burn), payout: String(payout)});
      eq('journey 7', await run.bal(h.quote) - q0, payout, `${label} paid exactly`);
      lpClaims.push({holder: label, burn: String(burn), payout: String(payout)});
    }
    eq('journey 7', mintSupply(await run.account(C.c.shares)), 0n, 'curve C share supply 0');
    const traderFree = u64At(await run.account(t2), PFL.freeCapital);
    const tq0 = await run.bal(trader2.quote);
    await run.send('trader 2: withdraw all collateral after resolution', [mx.withdrawCollateral(P, t2, trader2.owner, trader2.quote, traderFree)], [trader2.kp]);
    eq('journey 7', await run.bal(trader2.quote) - tq0, traderFree, 'trader paid its free capital');
    const mkEnd = await run.account(mC.market);
    const dexEnd = await run.account(ids.dex);
    result.journeys['7'] = {status: 'ran', warpedToSlot: String(warpSlot), interruptedAfterClearing: firstRun, resolveFlow: flow, lpClaims, traderPaid: String(traderFree),
      residual: {marketInsurance: String(u64At(mkEnd, MKT.insurance)), marketBuffer: String(u64At(mkEnd, MKT.buffer)), vaultPortfolioCapital: String(pflCap(await run.account(mC.portfolio))),
        dexTotals: Object.fromEntries(Object.entries(DEX).map(([k, o]) => [k, String(u64At(dexEnd, o))]))}};
    return validator;
  };
  return {finish, minted: 2_200n * QUOTE, held: [trader.quote, h4.quote, h5.quote, trader2.quote, C.c.escrow, m.splitEscrow, mC.splitEscrow]};
}

const IS_MAIN = (() => { try { return Boolean(process.argv[1]) && realpathSync(process.argv[1]) === realpathSync(fileURLToPath(import.meta.url)); } catch { return false; } })();
if (IS_MAIN) {
  if (process.argv.includes('--help')) {
    console.log(readFileSync(new URL(import.meta.url), 'utf8').split('\n').filter(l => l.startsWith(' * ')).map(l => l.slice(3)).join('\n'));
  } else {
    rehearse(process.argv.slice(2)).catch(error => { console.error(error.stack ?? error.message); process.exit(1); });
  }
}
