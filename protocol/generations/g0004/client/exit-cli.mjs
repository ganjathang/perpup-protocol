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
import {COMMANDS, createTokenAccount, exitInstructions, readSite} from './exits.mjs';
import {holdings} from './holdings.mjs';
import {follow, sendJournaled, withJournal} from './sending.mjs';

const SITE = ['register', 'curve', 'wrapper', 'core', 'adapterProgram', 'matcherProgram', 'dex', 'vault', 'quoteMint', 'tokenProgram', 'mint'];
const COMPUTE_BUDGET = 'ComputeBudget111111111111111111111111111111';
const NUMBERS = {shares: 'shares', amount: 'amount', min: 'minOut', limit: 'limit', 'max-forfeit': 'maxForfeit'};
const ACCOUNTS = {'quote-account': 'userQuote', 'share-account': 'userShares'};
/** The commands that pay the wallet or take from its two accounts. */
const TOUCHES_TOKENS = ['sell', 'withdraw', 'cancel', 'collect', 'collect-locked', 'redeem', 'request-redeem', 'request-deposit', 'execute'];
const EXIT = {landed: 0, failed: 1, pending: 3, expired: 4};
const SMALL = ['nonce', 'lot', 'flags'];
const USAGE = `Usage: node exit-cli.mjs status|${COMMANDS.join('|')} --rpc URL --config FILE (--keypair FILE | --wallet ADDRESS)
  [--send] [--journal FILE] [--portfolio ADDRESS] [--shares N] [--amount N] [--min N] [--max-forfeit N] [--limit PRICE] [--nonce N] [--lot N]
  [--flags N] [--quote-account ADDRESS] [--share-account ADDRESS]
A redemption needs --min and --max-forfeit and is all or nothing (--flags 4); --flags 0 allows locking, 1 accepts nothing.`;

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

/** A node as `exits.mjs` reads it. */
export function nodeOf(connection) {
  const data = account => account && {owner: account.owner, data: account.data};
  return {
    load: async addresses => (await connection.getMultipleAccounts(addresses)).value.map(data),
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
    const built = await exitInstructions(site, node, wallet, command, args);
    const {curve} = await readSite(site, node);
    // The wallet's own two accounts, so that a payment has somewhere to go.
    const mints = TOUCHES_TOKENS.includes(command) ? [site.quoteMint, ...(curve ? [curve.shareMint] : [])] : [];
    const instructions = [computeLimit(UNITS), ...mints.map(mint => createTokenAccount(wallet, mint)), ...built];
    const {code, logs, unitsConsumed} = await simulate(connection, instructions, signer ?? {publicKey: wallet});
    const simulation = {code, unitsConsumed, logs: code === null ? [] : logs.slice(-8)};
    return {instructions, simulation, ...(built.funding && {funding: built.funding})};
  };
  if (!values.send) {
    const {simulation, funding} = await prepare();
    print(text({command, simulation, ...(funding && {funding}), sent: false}));
    return simulation.code === null ? 0 : 1;
  }
  return withJournal(values.journal ?? `${values.config}.journal`, async journal => {
    const waiting = {pollMs, polls};
    const undecided = journal.unresolved();
    if (undecided.length) {
      let code = 0;
      for (const packet of undecided) {
        const result = await follow(connection, journal, packet, waiting);
        print(text({command: packet.command, earlier: true, ...result}));
        code = Math.max(code, EXIT[result.outcome]);
      }
      return code;
    }
    const {instructions, simulation, funding} = await prepare();
    if (simulation.code !== null) {
      print(text({command, simulation, sent: false}));
      return 1;
    }
    if (funding) print(text({command, funding}));
    const result = await sendJournaled(connection, journal, instructions, signer, {mint: site.mint, command, ...waiting});
    print(text({command, sent: true, ...result}));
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
