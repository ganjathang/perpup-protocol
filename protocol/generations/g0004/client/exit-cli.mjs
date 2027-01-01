#!/usr/bin/env node
// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The ways out of one coin with a key file and any public node. Without --send a command is simulated and nothing is
// signed for the chain. With --send the signed packet is journaled (--journal, else beside the configuration); nothing
// new is signed while one there is undecided, nor the same command again after it has landed, unless --again names it.
import {readFileSync, realpathSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
import {parseArgs} from 'node:util';
import {Connection, Keypair, decodeBase58, encodeBase58, simulate} from '../../../../client/lib/solana.mjs';
import {CLOCK_SYSVAR, SYSTEM_PROGRAM, curveAddresses} from './addresses.mjs';
import {isKey, pack} from './bytes.mjs';
import {LAYOUT_LINES} from './deployments.mjs';
import {closePackets} from './close-all.mjs';
import {COMMANDS, OPTIONS, requireNamedMarket, siteForCommand, transaction} from './exits.mjs';
import {holdings} from './holdings.mjs';
import {depthLines, depthsOf} from './price-steps.mjs';
import {marketsOf, selectMarket} from './markets.mjs';
import {TOO_LARGE, UNITS, computeLimit, fits} from './packet.mjs';
import {offerOfSite} from './site.mjs';
import {describe} from './summary.mjs';
import {TERM_NAMES, checkTerm} from './offer.mjs';
import {explainNode, withRole} from './node-errors.mjs';
import {Incomplete, checkListed, present} from './reads.mjs';
import {READ_LIMIT, limitRpc, publicRpcBudget} from './public-rpc.mjs';
import {abandon, follow, sendJournaled, withJournal} from './sending.mjs';

const SITE = ['register', 'curve', 'wrapper', 'core', 'adapterProgram', 'matcherProgram', 'dex', 'vault', 'quoteMint', 'tokenProgram', 'mint'];
const NUMBERS = {net: 'net', 'max-spend': 'maxSpend', 'min-shares': 'minShares',
  shares: 'shares', amount: 'amount', min: 'minOut', limit: 'limit', 'max-forfeit': 'maxForfeit', 'max-loss': 'maxLoss', 'max-rent': 'maxRent'};
const ACCOUNTS = {'quote-account': 'userQuote', 'share-account': 'userShares'};
const EXIT = {landed: 0, abandoned: 0, failed: 1, pending: 3};
/** The most transactions that one `execute --send` sends, those that only bring the price among them. */
const EXECUTE_TRANSACTIONS = 8;
/** The base fee of the one signature; no priority fee is added. */
const FEE_LAMPORTS = 5_000n;
const SMALL = ['nonce', 'lot', 'flags'];
/** What every command takes, `status` only the first four. */
const COMMON = ['rpc', 'config', 'keypair', 'wallet', 'journal', 'check-rpc', 'send', 'again', 'max-rent'];
/** `abandon` takes the first six of these: it writes the journal and signs nothing. */
const ABANDON = 6;
/** The option that a holder who named the other one meant. */
const MEANT = {amount: 'shares', shares: 'amount'};

/** Nothing is prepared while an option is named that the command would not use. */
function refuseUnused(command, values) {
  const own = command === 'close-all' ? ['portfolio', 'also', 'limits'] : OPTIONS[command] ?? [];
  const common = command === 'markets' ? ['rpc', 'config'] : command === 'status' ? [...COMMON.slice(0, 4), 'market']
    : command === 'abandon' ? COMMON.slice(0, ABANDON) : command === 'close-all' ? COMMON : [...COMMON, 'market'];
  const unused = Object.keys(values).find(name => !common.includes(name) && !own.includes(name));
  if (!unused) return;
  const instead = own.includes(MEANT[unused]) ? `use --${MEANT[unused]}`
    : own.length ? `it takes --${own.join(', --')}` : 'it takes no such option';
  throw new Error(`${command} does not take --${unused}: ${instead}`);
}
const USAGE = `Usage: node exit-cli.mjs markets --rpc URL --config FILE
       node exit-cli.mjs status|${COMMANDS.join('|')} --rpc URL --config FILE (--keypair FILE | --wallet ADDRESS)
       node exit-cli.mjs close-all --rpc URL --config FILE --also FILE [--also FILE] --portfolio ADDRESS --limits PRICE,PRICE (--keypair FILE | --wallet ADDRESS) [--send]
       node exit-cli.mjs abandon SIGNATURE --rpc URL --config FILE (--keypair FILE | --wallet ADDRESS)
  [--market CURVE_OR_POOL_OR_CORE_ADDRESS] [--net N] [--max-spend N] [--min-shares N]
  [--send] [--again SIGNATURE] [--journal FILE] [--check-rpc URL] [--portfolio ADDRESS] [--shares N] [--amount N] [--min N] [--max-forfeit N] [--max-loss N] [--slippage PERCENT] [--limit PRICE] [--nonce N] [--lot N]
  [--flags N] [--quote-account ADDRESS] [--share-account ADDRESS] [--max-rent LAMPORTS]
Both requests sign --slippage, a percentage (3 by default): a deposit at most that part of its amount as loss, or
the exact --max-loss, and at least the shares of now less that part, or the exact --min; a redemption from the payment and unpaid gain of now, or the exact --min and --max-forfeit for
all the shares named. A request that cannot be filled within its limits waits, at most 1,500 slots: anyone can fill it
while the pool of the coin shows a price near the mark, its owner at any price within the limits; its owner gets back what went in by executing it, and anyone can return it after those slots or the running market.
execute with --send brings the market to the newest price in transactions of their own first where that is needed, and sends
at most ${EXECUTE_TRANSACTIONS} transactions in all; where the pool cannot be looked at it sends none. It acts on the one request that it began
with, and stops when that is gone. Every other command sends one transaction, close-all at most one for each market.
A redemption takes what is free unless --flags says otherwise: 0 is in full or nothing, 1 accepts a payment of
nothing, 2 takes what is free and returns the other shares, 3 is 1 and 2. A priced redemption leaves an exit fee in
the pool; a redemption in an ended market pays none. In a pool of the released line --flags is 4 (all or nothing, the default),
0 (allows locking), 1 or 5 instead, and only there are --lot, settle-locked and collect-locked used.
close-all closes the whole position in the market of each configuration, the --limits in their order: one transaction for
all that only reduce their pool, one for each that adds to it, sent in the order shown. Where one does not land, send the
command again for the markets that are left.
Amounts are in base units (6 decimals).
To send a g0004 market command, name --market or configure terms and epoch.
A command that has landed is sent again only with --again and the signature of its latest landing. A signature that is not found is ended only by abandon.
--check-rpc is a second node that is asked for a signature the first does not find.
Exit codes: 0 done, 1 refused, failed or not sent, 3 undecided.`;

/** The terms of a market of this line: the numbers as digits, text or number, and the price account's address. */
function parseTerms(terms) {
  const names = TERM_NAMES;
  if (terms === null || typeof terms !== 'object' || Object.keys(terms).some(name => !names.includes(name))) {
    throw new Error(`Expected "terms" with ${names.join(', ')}.`);
  }
  return Object.fromEntries(names.map(name => {
    if (name === 'priceAccount') return [name, checkTerm(name, terms[name])];
    if (!/^(0|[1-9]\d*)$/.test(String(terms[name]))) throw new Error(`Expected the number ${name} in "terms".`);
    return [name, checkTerm(name, BigInt(terms[name]))];
  }));
}

/** The sites of `close-all` and the price limit of each, in the order of the configurations. */
function severalOf(site, values) {
  const sites = [site, ...(values.also ?? []).map(file => parseSite(readFileSync(file, 'utf8')))];
  const limits = (values.limits ?? '').split(',');
  if (sites.length < 2 || limits.length !== sites.length || limits.some(limit => !/^[1-9]\d*$/.test(limit))) {
    throw new Error('close-all takes --also for each further market and --limits with one price for each, in their order.');
  }
  if (values.send) for (const one of sites) requireNamedMarket(one, 'close-all');
  return {sites, limits: limits.map(BigInt)};
}

/** The public addresses of the programs and of one coin, with its epoch and, in this line, the terms of the market. */
export function parseSite(text) {
  const source = JSON.parse(text);
  for (const field of SITE) {
    if (typeof source[field] !== 'string') throw new Error(`Expected a public address for ${field}.`);
    decodeBase58(source[field], 32);
  }
  const {layout} = source;
  if (layout !== undefined && !Object.hasOwn(LAYOUT_LINES, layout)) {
    throw new Error(`Expected "layout" to be "${Object.keys(LAYOUT_LINES).join('" or "')}".`);
  }
  if (layout === 'g0003' && source.terms !== undefined) throw new Error('A market of the released line has no "terms".');
  if (layout === 'g0004' && source.epoch !== undefined && source.terms === undefined) {
    throw new Error('A g0004 configuration with "epoch" also needs "terms" with target, curveFee and tradingFee.');
  }
  if ((layout !== 'g0004' || source.terms !== undefined || source.epoch !== undefined)
      && (!Number.isInteger(source.epoch) || source.epoch < 0 || source.epoch > 65_535)) {
    throw new Error('Expected the epoch of the coin as a number from 0 to 65535.');
  }
  if (source.lookupTable !== undefined) decodeBase58(source.lookupTable, 32);
  return {...Object.fromEntries([...SITE, 'epoch', ...(layout === undefined ? [] : ['layout']),
    ...(source.lookupTable === undefined ? [] : ['lookupTable'])].map(field => [field, source[field]])),
    ...(source.terms !== undefined && {terms: parseTerms(source.terms)})};
}

/** What the command does, by what was named for it: two runs that agree here are the same economic action. */
function actionOf(command, site, values) {
  const same = name => (NUMBERS[name] || SMALL.includes(name) ? String(BigInt(values[name])) : values[name]);
  return Object.fromEntries([['mint', site.mint], ...(site.terms ? [['offer', offerOfSite(site)]] : []), ['epoch', site.epoch],
    ...OPTIONS[command].filter(name => values[name] !== undefined).map(name => [name, same(name)])]);
}

/** The host of an address, which is all of it that is printed: a path or a query can carry a key. */
const hostOf = url => (URL.canParse(url) ? new URL(url).host : 'the address given with --rpc');

/** A node as `exits.mjs` reads it. */
export function nodeOf(connection, {note = console.error, budget = publicRpcBudget()} = {}) {
  limitRpc(connection, budget);
  // Anyone can send SOL to an address. One that holds only SOL holds no account, and is opened as a missing one is.
  const data = account => (account && !(account.owner === SYSTEM_PROGRAM && !account.data.length)
    ? {owner: account.owner, data: account.data} : null);
  return {
    note,
    load: async addresses => {
      const found = [];
      for (let at = 0; at < addresses.length; at += READ_LIMIT) {
        const asked = addresses.slice(at, at + READ_LIMIT);
        const {context, value} = await connection.getMultipleAccounts(asked);
        if (value?.length !== asked.length) throw new Incomplete(`the node answered ${value?.length ?? 0} of ${asked.length} accounts`);
        found.push(...value.map(data));
        // the oldest slot of the answers that the accounts come from
        const slot = BigInt(context?.slot ?? 0);
        if (found.slot === undefined || slot < found.slot) found.slot = slot;
      }
      return found;
    },
    list: async (program, size, offset, key) => {
      const listed = await connection.getProgramAccounts(program, [{dataSize: size}, {memcmp: {offset, bytes: encodeBase58(pack(['key', key]))}}]);
      return checkListed(listed.map(({pubkey, account}) => ({address: pubkey, ...data(account)})), program, size, offset, key);
    },
    rent: async size => BigInt(await connection.getMinimumBalanceForRentExemption(size)),
    clock: async () => {
      const {data: bytes} = present(await connection.getAccountInfo(CLOCK_SYSVAR), 'the clock of the cluster');
      return {slot: bytes.readBigUInt64LE(0), now: bytes.readBigInt64LE(32)};
    },
    simulate: async (instructions, payer, addresses, tables) => (fits(instructions, payer, 0, tables)
      ? simulate(connection, [computeLimit(UNITS), ...instructions], {publicKey: payer}, [], {addresses, tables})
      : {code: TOO_LARGE, logs: [], accounts: []}),
  };
}

export async function run(argv, options) {
  try { return await runCommand(argv, options); } catch (error) { throw explainNode(error); }
}

async function runCommand(argv, {connectionOf = url => new Connection(url), print = console.log, note = console.error, pollMs, polls} = {}) {
  const {values, positionals: [command, subject]} = parseArgs({args: argv, allowPositionals: true, options: Object.fromEntries(
    ['rpc', 'config', 'keypair', 'wallet', 'market', 'portfolio', 'journal', 'check-rpc', ...Object.keys(NUMBERS), ...Object.keys(ACCOUNTS), ...SMALL, 'slippage']
      .map(name => [name, {type: 'string'}]).concat([['send', {type: 'boolean'}], ['again', {type: 'string'}],
      ['also', {type: 'string', multiple: true}], ['limits', {type: 'string'}]]))});
  const known = ['markets', 'status', 'abandon', 'close-all', ...COMMANDS].includes(command) && (command !== 'abandon' || subject);
  if (!values.rpc || !values.config || !(command === 'markets' || values.keypair || values.wallet) || !known) {
    throw new Error(USAGE);
  }
  refuseUnused(command, values);
  if (values.market !== undefined && !isKey(values.market)) throw new Error('Expected an address for --market.');
  let site = parseSite(readFileSync(values.config, 'utf8'));
  if (values.send) requireNamedMarket(site, command, values.market);
  const signer = values.keypair ? Keypair.fromFile(values.keypair) : null;
  if (values.send && !signer) throw new Error('--send needs --keypair.');
  const wallet = signer?.publicKey ?? values.wallet;
  const budget = publicRpcBudget();
  const connect = (url, role) => withRole(connectionOf(url), role);
  const connection = connect(values.rpc, '--rpc');
  const node = nodeOf(connection, {note, budget});
  const text = value => JSON.stringify(value, (_, v) => (typeof v === 'bigint' ? v.toString() : v), 2);
  if (command === 'status' || command === 'markets') {
    const chosen = command === 'markets' || values.market === undefined ? site : await selectMarket(site, node, values.market);
    const rows = command === 'markets' ? await marketsOf(site, node) : await holdings(chosen, node, wallet);
    print(text(rows));
    // the depth of the pools behind the market's price, beside the least that its price account asks
    if (command === 'status' && chosen.terms) depthLines(await depthsOf(node, chosen.terms.priceAccount)).forEach(line => note(line));
    // A node can leave accounts out of a list and say nothing: every answer is only what this node listed.
    note(`as listed by ${hostOf(values.rpc)}; a node can leave accounts out without saying so (--rpc asks another one)`);
    return 0;
  }
  const several = command === 'close-all' && severalOf(site, values);
  const args = {portfolio: values.portfolio};
  for (const [option, name] of Object.entries(NUMBERS)) if (values[option] !== undefined) args[name] = BigInt(values[option]);
  for (const [option, name] of Object.entries(ACCOUNTS)) if (values[option] !== undefined) args[name] = values[option];
  for (const name of SMALL) if (values[name] !== undefined) args[name] = Number(values[name]);
  if (values.slippage !== undefined) args.slippage = values.slippage;
  const prepare = async (more = {}) => {
    const {instructions, summary, funding, closesNothing, accountsFirst, pricesFirst, bound, tables} = await transaction(site, node, wallet, command,
      {...args, ...more});
    const all = [computeLimit(UNITS), ...instructions];
    const {code, logs, unitsConsumed} = await simulate(connection, all, signer ?? {publicKey: wallet}, [], {tables});
    const simulation = {code, unitsConsumed, logs: code === null ? [] : logs.slice(-8)};
    const told = [{does: 'allows compute units', units: UNITS}, ...summary];
    // What only goes ahead of the command is journaled by its own name, so that the command behind it is not held back.
    return {instructions: all, tables, simulation, summary: told, pricesFirst, bound, recorded: closesNothing || pricesFirst ? 'price' : accountsFirst ? 'accounts' : command,
      shown: {command, wallet, ...(closesNothing && {closesNothing}), ...(accountsFirst && {accountsFirst}), ...(pricesFirst && {pricesFirst}), summary: told, funding, feeLamports: FEE_LAMPORTS}};
  };
  // A pool can move between the build and the simulation, and what was built from it before then is refused: what the
  // node refuses is built once more, from a new reading.
  const prepared = async more => {
    const first = await prepare(more);
    if (first.simulation.code === null) return first;
    note('the node refuses what was built, so it is built once more from a new reading');
    return prepare({...more, bound: more?.bound ?? first.bound});
  };
  // Built once: each packet names the positions that the ones before it leave, so it is simulated when its turn has come.
  const packetsOf = async (sites, limits) => {
    const {packets, open} = await closePackets(sites, node, wallet, {portfolio: values.portfolio, limits});
    for (const {market} of open) note(`no position in market ${market}: nothing to close there`);
    return packets.map(({closes, instructions, closesNothing, tables, binds, unlooked}, i) => {
      const all = [computeLimit(UNITS), ...instructions];
      const markets = closes.map(({site, market, limit}) => ({market, coin: site.mint, limit}));
      return {instructions: all, tables, closes, recorded: closesNothing ? 'price' : command, simulate: async () => {
        const {code, logs, unitsConsumed} = await simulate(connection, all, signer ?? {publicKey: wallet}, [], {tables});
        return {code, unitsConsumed, logs: code === null ? [] : logs.slice(-8)};
      }, told: async () => {
        const summary = [{does: 'allows compute units', units: UNITS}, ...(await describe(closes[0].site, node, instructions)).summary,
          ...(unlooked ? [{does: unlooked}] : []),
          ...(binds ? [{does: 'carries no assertion: the trade is bound by these', binds}] : [])];
        return {command, wallet, packet: `${i + 1} of ${packets.length}`, markets, ...(closesNothing && {closesNothing}), summary,
          feeLamports: FEE_LAMPORTS};
      }};
    });
  };
  if (several && !values.send) {
    const [first, ...later] = await packetsOf(several.sites, several.limits);
    const simulation = await first.simulate();
    print(text({...await first.told(), simulated: true, simulation, sent: false}));
    for (const packet of later) {
      print(text({...await packet.told(), simulated: false, note: 'not simulated: it follows the packets before it', sent: false}));
    }
    return simulation.code === null ? 0 : 1;
  }
  if (command !== 'abandon' && !values.send) {
    const coinOnly = !site.terms && values.market === undefined;
    site = await siteForCommand(site, node, command, values.market);
    const {simulation, shown} = await prepared();
    const marketFlag = coinOnly && site.terms ? `--market ${curveAddresses(site.curve, offerOfSite(site), site.epoch).curve}` : null;
    print(text({...shown, ...(marketFlag && {marketFlag}), simulation, sent: false}));
    return simulation.code === null ? 0 : 1;
  }
  const identity = {genesis: await connection.getGenesisHash(), signer: wallet, register: site.register};
  const check = values['check-rpc'] && limitRpc(connect(values['check-rpc'], '--check-rpc'), budget);
  if (check && await check.getGenesisHash() !== identity.genesis) throw new Error('--check-rpc is a node of another cluster');
  const named = [identity.genesis, identity.signer, identity.register].map(part => part.slice(0, 8)).join('-');
  return withJournal(values.journal ?? `${values.config}.${named}.journal`, identity, async journal => {
    if (command === 'abandon') {
      const result = await abandon(connection, check, journal, subject);
      print(text(result));
      return EXIT[result.outcome];
    }
    const waiting = {check, pollMs, polls};
    for (const packet of journal.unresolved()) {
      const result = await follow(connection, journal, packet, waiting);
      print(text({command: packet.command, earlier: true, summary: packet.summary, ...result}));
    }
    if (journal.unresolved().length) return EXIT.pending;
    if (several) {
      // What names a market's close: the same again is not sent without the landing that it repeats.
      const actionFor = (one, limit) => ({portfolio: values.portfolio, mint: one.mint, offer: offerOfSite(one), epoch: one.epoch,
        limit: String(limit)});
      const journaled = journal.allLanded(command);
      // An entry of the older form names a portfolio and its limits and no market: what it closed cannot be told from it.
      const last = journaled.findLast(packet => (packet.args.markets?.[0] ?? packet.args).portfolio === values.portfolio);
      const older = last && !last.args.markets ? last.signature : null;
      if (older && values.again !== older) {
        throw new Error(`the journal holds a landed close of this portfolio that does not name its markets (${older}). `
          + `Nothing was sent. See with status what is still open; to close that, add --again ${older}`);
      }
      const landed = journaled.flatMap(packet => (packet.args.markets ?? []).map(({market, ...action}) =>
        ({market, action: JSON.stringify(action), signature: packet.signature})));
      const found = several.sites.map((one, i) => landed.findLast(row => row.action === JSON.stringify(actionFor(one, several.limits[i]))));
      if (values.again && values.again !== older && !found.some(row => row?.signature === values.again)) {
        throw new Error(`no close of this line has landed as ${values.again}: nothing was sent`);
      }
      const done = found.filter(row => row && row.signature !== values.again).map(({market, signature}) => ({market, signature}));
      const wanted = several.sites.flatMap((_, i) => (found[i] && found[i].signature !== values.again ? [] : [i]));
      if (!wanted.length) {
        throw new Error([`every close of this line has been sent before and landed. Nothing was sent.`,
          ...done.map(({market, signature}) => `market ${market}: ${signature}; to close a position opened again there, add --again ${signature}`)]
          .join('\n'));
      }
      if (done.length) print(text({command, done}));
      const packets = await packetsOf(wanted.map(i => several.sites[i]), wanted.map(i => several.limits[i]));
      for (const packet of packets) {
        const simulation = await packet.simulate();
        const shown = await packet.told();
        if (simulation.code !== null) {
          print(text({...shown, simulation, sent: false}));
          return 1;
        }
        print(text(shown));
        const args = {packet: shown.packet, markets: packet.closes.map(({site: one, market, limit}) => ({market, ...actionFor(one, limit)}))};
        const result = await sendJournaled(connection, journal, packet.instructions, signer,
          {command: packet.recorded, args, tables: packet.tables, summary: JSON.parse(text(shown.summary)), ...waiting});
        print(text({command, sent: true, ...result}));
        if (EXIT[result.outcome]) return EXIT[result.outcome];
      }
      return 0;
    }
    site = await siteForCommand(site, node, command, values.market);
    const action = actionOf(command, site, values);
    // `price` pays nothing and is sent again and again by design.
    const done = command === 'price' ? undefined : journal.landed(command, action);
    // --again names the landing that is repeated, so that the same line run twice does not pay twice.
    if (done && values.again !== done.signature) {
      throw new Error(`this ${command} with these arguments has been sent before: ${done.signature} landed. `
        + `Nothing was sent. If you mean to do it once more, add --again ${done.signature}`);
    }
    if (!done && values.again) throw new Error('nothing of this command has landed yet: nothing was sent, leave --again out');
    let request;
    for (let sent = 1; ; sent += 1) {
      const {instructions, tables, simulation, summary, shown, recorded, pricesFirst, bound} = await prepared({bound: request});
      request = bound;
      if (simulation.code !== null) {
        print(text({...shown, simulation, sent: false}));
        return 1;
      }
      print(text(shown));
      const result = await sendJournaled(connection, journal, instructions, signer,
        {command: recorded, args: action, tables, summary: JSON.parse(text(summary)), ...waiting});
      print(text({command, sent: true, ...result}));
      if (!pricesFirst || EXIT[result.outcome]) return EXIT[result.outcome];
      if (sent === EXECUTE_TRANSACTIONS) {
        note(`the price was brought ${EXECUTE_TRANSACTIONS} times and the market still follows it: send \`execute\` again`);
        return 1;
      }
    }
  });
}

const IS_MAIN = (() => { try { return Boolean(process.argv[1]) && realpathSync(process.argv[1]) === realpathSync(fileURLToPath(import.meta.url)); } catch { return false; } })();
if (IS_MAIN) {
  run(process.argv.slice(2)).then(code => { process.exitCode = code; }, error => {
    console.error(error.message);
    process.exitCode = 1;
  });
}
