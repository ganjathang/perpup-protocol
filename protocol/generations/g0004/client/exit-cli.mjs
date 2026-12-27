#!/usr/bin/env node
// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The ways out of one coin with a key file and any public node. Without --send a command is simulated and nothing is
// signed for the chain. With --send the signed packet is journaled (--journal, else beside the configuration); a run
// that finds an undecided packet there only follows it.
import {readFileSync, realpathSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
import {parseArgs} from 'node:util';
import {Connection, Keypair, decodeBase58, encodeBase58, simulate} from '../../../../client/lib/solana.mjs';
import {CLOCK_SYSVAR} from '../../g0003/client/addresses.mjs';
import {pack} from './bytes.mjs';
import {COMMANDS, OPTIONS, transaction} from './exits.mjs';
import {holdings} from './holdings.mjs';
import {follow, sendJournaled, withJournal} from './sending.mjs';

const SITE = ['register', 'curve', 'wrapper', 'core', 'adapterProgram', 'matcherProgram', 'dex', 'vault', 'quoteMint', 'tokenProgram', 'mint'];
const COMPUTE_BUDGET = 'ComputeBudget111111111111111111111111111111';
const NUMBERS = {shares: 'shares', amount: 'amount', min: 'minOut', limit: 'limit', 'max-forfeit': 'maxForfeit', 'max-rent': 'maxRent'};
const ACCOUNTS = {'quote-account': 'userQuote', 'share-account': 'userShares'};
/** `earlier`: a packet of an earlier run has landed, and the command of this run was not sent. */
const EXIT = {landed: 0, failed: 1, pending: 3, expired: 4, earlier: 5};
/** The base fee of the one signature; no priority fee is added. */
const FEE_LAMPORTS = 5_000n;
const SMALL = ['nonce', 'lot', 'flags'];
/** What every command takes, `status` only the first four. */
const COMMON = ['rpc', 'config', 'keypair', 'wallet', 'journal', 'send', 'max-rent'];
/** The option that a holder who named the other one meant. */
const MEANT = {amount: 'shares', shares: 'amount'};

/** Nothing is prepared while an option is named that the command would not use. */
function refuseUnused(command, values) {
  const common = command === 'status' ? COMMON.slice(0, 4) : COMMON;
  const unused = Object.keys(values).find(name => !common.includes(name) && !OPTIONS[command].includes(name));
  if (!unused) return;
  const instead = OPTIONS[command].includes(MEANT[unused]) ? `use --${MEANT[unused]}`
    : OPTIONS[command].length ? `it takes --${OPTIONS[command].join(', --')}` : 'it takes no such option';
  throw new Error(`${command} does not take --${unused}: ${instead}`);
}
const USAGE = `Usage: node exit-cli.mjs status|${COMMANDS.join('|')} --rpc URL --config FILE (--keypair FILE | --wallet ADDRESS)
  [--send] [--journal FILE] [--portfolio ADDRESS] [--shares N] [--amount N] [--min N] [--max-forfeit N] [--limit PRICE] [--nonce N] [--lot N]
  [--flags N] [--quote-account ADDRESS] [--share-account ADDRESS] [--max-rent LAMPORTS]
A redemption needs --min and --max-forfeit and is all or nothing (--flags 4); --flags 0 allows locking, 1 allows locking
and accepts a payment of nothing, 5 accepts nothing without locking. Amounts are in base units (6 decimals).
Exit codes: 0 done, 1 refused or not sent, 3 undecided, 4 expired, 5 an earlier transaction landed and this command was not sent.`;

/** The public addresses of the programs and of one coin, with its epoch. */
export function parseSite(text) {
  const source = JSON.parse(text);
  for (const field of SITE) {
    if (typeof source[field] !== 'string') throw new Error(`Expected a public address for ${field}.`);
    decodeBase58(source[field], 32);
  }
  if (!Number.isInteger(source.epoch)) throw new Error('Expected the epoch of the coin as a number.');
  return Object.fromEntries([...SITE, 'epoch'].map(field => [field, source[field]]));
}

const computeLimit = units => ({programId: COMPUTE_BUDGET, keys: [], data: pack(['u8', 2], ['u32', units])});
const UNITS = 1_400_000;
/** The most accounts that a node answers in one read. */
const READ_LIMIT = 100;

/** A node as `exits.mjs` reads it. */
export function nodeOf(connection) {
  const data = account => account && {owner: account.owner, data: account.data};
  return {
    load: async addresses => {
      const found = [];
      for (let at = 0; at < addresses.length; at += READ_LIMIT) {
        found.push(...(await connection.getMultipleAccounts(addresses.slice(at, at + READ_LIMIT))).value.map(data));
      }
      return found;
    },
    list: async (program, size, offset, key) => (await connection.getProgramAccounts(program,
      [{dataSize: size}, {memcmp: {offset, bytes: encodeBase58(pack(['key', key]))}}])).map(found => found.pubkey),
    rent: async size => BigInt(await connection.getMinimumBalanceForRentExemption(size)),
    clock: async () => {
      const {data: bytes} = await connection.getAccountInfo(CLOCK_SYSVAR);
      return {slot: bytes.readBigUInt64LE(0), now: bytes.readBigInt64LE(32)};
    },
    simulate: async (instructions, payer, addresses) =>
      simulate(connection, [computeLimit(UNITS), ...instructions], {publicKey: payer}, [], {addresses}),
  };
}

export async function run(argv, {connectionOf = url => new Connection(url), print = console.log, pollMs, polls} = {}) {
  const {values, positionals: [command]} = parseArgs({args: argv, allowPositionals: true, options: Object.fromEntries(
    ['rpc', 'config', 'keypair', 'wallet', 'portfolio', 'journal', ...Object.keys(NUMBERS), ...Object.keys(ACCOUNTS), ...SMALL]
      .map(name => [name, {type: 'string'}]).concat([['send', {type: 'boolean'}]]))});
  if (!values.rpc || !values.config || !(values.keypair || values.wallet) || (command !== 'status' && !COMMANDS.includes(command))) {
    throw new Error(USAGE);
  }
  refuseUnused(command, values);
  const site = parseSite(readFileSync(values.config, 'utf8'));
  const signer = values.keypair ? Keypair.fromFile(values.keypair) : null;
  if (values.send && !signer) throw new Error('--send needs --keypair.');
  const wallet = signer?.publicKey ?? values.wallet;
  const connection = connectionOf(values.rpc);
  const node = nodeOf(connection);
  const text = value => JSON.stringify(value, (_, v) => (typeof v === 'bigint' ? v.toString() : v), 2);
  if (command === 'status') {
    print(text(await holdings(site, node, wallet)));
    return 0;
  }
  const args = {portfolio: values.portfolio};
  for (const [option, name] of Object.entries(NUMBERS)) if (values[option] !== undefined) args[name] = BigInt(values[option]);
  for (const [option, name] of Object.entries(ACCOUNTS)) if (values[option] !== undefined) args[name] = values[option];
  for (const name of SMALL) if (values[name] !== undefined) args[name] = Number(values[name]);
  const prepare = async () => {
    const {instructions, summary, funding} = await transaction(site, node, wallet, command, args);
    const all = [computeLimit(UNITS), ...instructions];
    const {code, logs, unitsConsumed} = await simulate(connection, all, signer ?? {publicKey: wallet});
    const simulation = {code, unitsConsumed, logs: code === null ? [] : logs.slice(-8)};
    return {instructions: all, simulation, summary, shown: {command, wallet, summary, funding, feeLamports: FEE_LAMPORTS}};
  };
  if (!values.send) {
    const {simulation, shown} = await prepare();
    print(text({...shown, simulation, sent: false}));
    return simulation.code === null ? 0 : 1;
  }
  const identity = {genesis: await connection.getGenesisHash(), signer: wallet, register: site.register};
  const named = [identity.genesis, identity.signer, identity.register].map(part => part.slice(0, 8)).join('-');
  return withJournal(values.journal ?? `${values.config}.${named}.journal`, identity, async journal => {
    const waiting = {pollMs, polls};
    // An outcome counts as told once it is printed, and until then nothing new is signed.
    const told = result => {
      print(text(result));
      if (result.outcome !== 'pending') journal.shown(result.signature);
    };
    const unshown = journal.unshown();
    const undecided = journal.unresolved();
    if (unshown.length || undecided.length) {
      let code = EXIT.earlier;
      const earlier = async (packet, result) => {
        told({command: packet.command, earlier: true, summary: packet.summary, ...result});
        if (result.outcome !== 'landed') code = EXIT[result.outcome];
      };
      for (const packet of unshown) await earlier(packet, {signature: packet.signature, outcome: packet.status});
      for (const packet of undecided) await earlier(packet, await follow(connection, journal, packet, waiting));
      return code;
    }
    const {instructions, simulation, summary, shown} = await prepare();
    if (simulation.code !== null) {
      print(text({...shown, simulation, sent: false}));
      return 1;
    }
    print(text(shown));
    const result = await sendJournaled(connection, journal, instructions, signer,
      {command, summary: JSON.parse(text(summary)), ...waiting});
    told({command, sent: true, ...result});
    return EXIT[result.outcome];
  });
}

const IS_MAIN = (() => { try { return Boolean(process.argv[1]) && realpathSync(process.argv[1]) === realpathSync(fileURLToPath(import.meta.url)); } catch { return false; } })();
if (IS_MAIN) {
  run(process.argv.slice(2)).then(code => { process.exitCode = code; }, error => {
    console.error(error.message);
    process.exitCode = 1;
  });
}
