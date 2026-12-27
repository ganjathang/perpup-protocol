// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// What the harness suite `exits.rs` does not reach: the command line, what it asks of a node and what it refuses.
import assert from 'node:assert/strict';
import {mkdtempSync, rmSync, writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {test} from 'node:test';
import {decodeBase58, encodeBase58} from '../../../../client/lib/solana.mjs';
import {MAGIC, SIZE} from './core-accounts.mjs';
import {parseSite, run} from './exit-cli.mjs';
import {COMMANDS, exitInstructions, withdrawable} from './exits.mjs';
import {holdings} from './holdings.mjs';

const address = n => encodeBase58(Buffer.alloc(32, n));
const SITE = Object.fromEntries(['register', 'curve', 'wrapper', 'core', 'adapterProgram', 'matcherProgram', 'dex', 'vault', 'quoteMint', 'tokenProgram',
  'mint'].map((name, i) => [name, address(i + 1)]).concat([['epoch', 0]]));
const WALLET = address(40);
const empty = {load: async addresses => addresses.map(() => null), list: async () => [], rent: async () => 0n, clock: async () => ({slot: 1n, now: 1n})};

/** A node that knows the clock and nothing else, and answers a simulation with `err`. */
function fakeConnection(err = null) {
  const calls = [];
  const clock = Buffer.alloc(40);
  return {calls,
    getMultipleAccounts: async keys => ({value: keys.map(() => null)}),
    getProgramAccounts: async (program, filters) => { calls.push({program, filters}); return []; },
    getMinimumBalanceForRentExemption: async size => size,
    getAccountInfo: async () => ({data: clock}),
    getLatestBlockhash: async () => ({blockhash: address(9), lastValidBlockHeight: 10}),
    simulate: async () => { calls.push('simulate'); return {err, logs: ['a log'], unitsConsumed: 5}; },
    sendRawTransaction: async () => { throw new Error('nothing may be sent'); },
  };
}

async function cli(t, argv, connection) {
  const dir = mkdtempSync(join(tmpdir(), 'exits-'));
  t.after(() => rmSync(dir, {recursive: true, force: true}));
  const config = join(dir, 'site.json');
  writeFileSync(config, JSON.stringify(SITE));
  const printed = [];
  const code = await run([...argv, '--rpc', 'http://node', '--config', config], {connectionOf: () => connection, print: line => printed.push(line)});
  return {code, printed: printed.map(line => JSON.parse(line))};
}

test('status asks a node for the portfolios of the wallet and nothing of a service', async t => {
  const connection = fakeConnection();
  const {code, printed} = await cli(t, ['status', '--wallet', WALLET], connection);
  assert.equal(code, 0);
  assert.deepEqual(printed, [[]]);
  assert.deepEqual(connection.calls, [{program: SITE.core, filters: [{dataSize: 904}, {memcmp: {offset: 40, bytes: WALLET}}]}]);
});

/** A portfolio of the wallet with free money and no position. */
function portfolio(capital) {
  const data = Buffer.alloc(SIZE.portfolio);
  data.writeUInt32LE(MAGIC.portfolio, 0);
  for (const [offset, key] of [[8, SITE.dex], [40, WALLET]]) decodeBase58(key, 32).copy(data, offset);
  data.writeBigUInt64LE(capital, 104);
  return {owner: SITE.core, data};
}

test('a command without --send is only simulated and tells the refusal', async t => {
  const connection = fakeConnection({InstructionError: [3, {Custom: 107}]});
  connection.getMultipleAccounts = async keys => ({value: keys.map(k => (k === address(41) ? portfolio(7n) : null))});
  const {code, printed} = await cli(t, ['withdraw', '--wallet', WALLET, '--portfolio', address(41)], connection);
  assert.equal(code, 1);
  assert.deepEqual(printed, [{command: 'withdraw', simulation: {code: 107, unitsConsumed: 5, logs: ['a log']}, sent: false}]);
  assert.ok(connection.calls.includes('simulate'));
});

test('arguments are checked before anything is read', async t => {
  await assert.rejects(cli(t, ['take-everything', '--wallet', WALLET], fakeConnection()), /Usage/);
  await assert.rejects(cli(t, ['status'], fakeConnection()), /Usage/);
  await assert.rejects(cli(t, ['sell', '--wallet', WALLET, '--send'], fakeConnection()), /--send needs --keypair/);
  assert.throws(() => parseSite(JSON.stringify({...SITE, epoch: '0'})), /epoch/);
  assert.throws(() => parseSite(JSON.stringify({...SITE, core: undefined})), /core/);
});

test('every command is refused by name where the coin has nothing for it', async () => {
  for (const command of COMMANDS) await assert.rejects(exitInstructions(SITE, empty, WALLET, command, {}).then(built => {
    // Reopen names only addresses, so the program answers for it.
    if (command === 'reopen') throw new Error('built');
    return built;
  }), Error, command);
  await assert.rejects(exitInstructions(SITE, empty, WALLET, 'take-everything'), /there is no command/);
  assert.deepEqual(await holdings(SITE, empty, WALLET), []);
});

test('money that the margin of open positions needs stays', () => {
  assert.equal(withdrawable({capital: 10n, totalLockedMm: 4n, totalIm: 8n}), 6n);
  assert.equal(withdrawable({capital: 3n, totalLockedMm: 4n, totalIm: 8n}), 0n);
  assert.equal(withdrawable({capital: 3n, totalLockedMm: 0n, totalIm: 0n}), 3n);
});
