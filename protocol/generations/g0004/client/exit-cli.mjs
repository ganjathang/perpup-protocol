#!/usr/bin/env node
// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The ways out of one coin with a key file and any public node. Without --send a command is simulated and nothing is
// signed for the chain.
import {readFileSync, realpathSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
import {parseArgs} from 'node:util';
import {Connection, Keypair, decodeBase58, encodeBase58, sendAndConfirm, simulate} from '../../../../client/lib/solana.mjs';
import {CLOCK_SYSVAR} from '../../g0003/client/addresses.mjs';
import {pack} from './bytes.mjs';
import {COMMANDS, createTokenAccount, exitInstructions, readSite} from './exits.mjs';
import {holdings} from './holdings.mjs';

const SITE = ['curve', 'wrapper', 'core', 'adapterProgram', 'matcherProgram', 'dex', 'vault', 'quoteMint', 'tokenProgram', 'mint'];
const COMPUTE_BUDGET = 'ComputeBudget111111111111111111111111111111';
const NUMBERS = {shares: 'shares', amount: 'amount', min: 'minOut', limit: 'limit', 'max-forfeit': 'maxForfeit'};
const SMALL = ['nonce', 'lot', 'flags'];
const USAGE = `Usage: node exit-cli.mjs status|${COMMANDS.join('|')} --rpc URL --config FILE (--keypair FILE | --wallet ADDRESS)
  [--send] [--portfolio ADDRESS] [--shares N] [--amount N] [--min N] [--limit PRICE] [--nonce N] [--lot N] [--max-forfeit N] [--flags N]`;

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
  };
}

const computeLimit = units => ({programId: COMPUTE_BUDGET, keys: [], data: pack(['u8', 2], ['u32', units])});

export async function run(argv, {connectionOf = url => new Connection(url), print = console.log} = {}) {
  const {values, positionals: [command]} = parseArgs({args: argv, allowPositionals: true, options: Object.fromEntries(
    ['rpc', 'config', 'keypair', 'wallet', 'portfolio', ...Object.keys(NUMBERS), ...SMALL].map(name => [name, {type: 'string'}])
      .concat([['send', {type: 'boolean'}]]))});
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
  for (const name of SMALL) if (values[name] !== undefined) args[name] = Number(values[name]);
  const built = await exitInstructions(site, node, wallet, command, args);
  const {curve} = await readSite(site, node);
  const mints = [site.quoteMint, ...(curve ? [curve.shareMint] : [])];
  // The wallet's own two accounts, so that a payment has somewhere to go.
  const instructions = [computeLimit(1_400_000), ...mints.map(mint => createTokenAccount(wallet, mint)), ...built];
  const payer = signer ?? {publicKey: wallet};
  const {code, logs, unitsConsumed} = await simulate(connection, instructions, payer);
  if (code !== null || !values.send) {
    print(text({command, simulation: {code, unitsConsumed, logs: code === null ? [] : logs.slice(-8)}, sent: false}));
    return code === null ? 0 : 1;
  }
  const {signature, slot} = await sendAndConfirm(connection, instructions, signer, []);
  print(text({command, sent: true, signature, slot}));
  return 0;
}

const IS_MAIN = (() => { try { return Boolean(process.argv[1]) && realpathSync(process.argv[1]) === realpathSync(fileURLToPath(import.meta.url)); } catch { return false; } })();
if (IS_MAIN) {
  run(process.argv.slice(2)).then(code => { process.exitCode = code; }, error => {
    console.error(error.message);
    process.exitCode = error?.outcomeUnknown ? 3 : error?.expired ? 4 : 1;
  });
}
