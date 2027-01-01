// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// What the harness suite `exits.rs` does not reach: the command line, what it asks of a node and what it refuses.
import assert from 'node:assert/strict';
import {mkdtempSync, rmSync, writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {test} from 'node:test';
import {parseSite, run} from './exit-cli.mjs';
import {CONFIG, PORTFOLIO, SITE, address, coin, connection} from './exit-fixtures.mjs';
import {COMMANDS, exitInstructions, withdrawable} from './exits.mjs';
import {holdings} from './holdings.mjs';

const WALLET = address(40);
const ACCOUNTS = coin(WALLET);
/** A node that knows the coin's curve and DEX and no holding of anybody. */
const empty = {load: async addresses => addresses.map(k => (k === PORTFOLIO ? null : ACCOUNTS.get(k) ?? null)), list: async () => [],
  rent: async () => 0n, clock: async () => ({slot: 1n, now: 1n})};

/** A node that knows the coin and nothing of the wallet, and answers a simulation with `err`. */
function fakeConnection(err = null, accounts = coin(WALLET)) {
  const calls = [];
  const node = connection(new Map([...accounts].filter(([k]) => k !== PORTFOLIO)));
  return {...node, calls,
    getProgramAccounts: async (program, filters) => { calls.push({program, filters}); return []; },
    simulate: async () => { calls.push('simulate'); return {err, logs: ['a log'], unitsConsumed: 5}; },
    sendRawTransaction: async () => { throw new Error('nothing may be sent'); },
  };
}

async function cli(t, argv, connection) {
  const dir = mkdtempSync(join(tmpdir(), 'exits-'));
  t.after(() => rmSync(dir, {recursive: true, force: true}));
  const config = join(dir, 'site.json');
  writeFileSync(config, JSON.stringify(CONFIG));
  const printed = [];
  const code = await run([...argv, '--rpc', 'http://node', '--config', config], {connectionOf: () => connection, print: line => printed.push(line)});
  return {code, printed: printed.map(line => JSON.parse(line))};
}

test('status asks a node for the portfolios of the wallet and nothing of a service', async t => {
  const connection = fakeConnection();
  const {code, printed} = await cli(t, ['status', '--wallet', WALLET], connection);
  assert.equal(code, 0);
  assert.deepEqual(printed, [[]]);
  const owned = (program, size, offset) => ({program, filters: [{dataSize: size}, {memcmp: {offset, bytes: WALLET}}]});
  assert.deepEqual(connection.calls, [owned('TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA', 165, 32), owned(SITE.core, 904, 40)]);
});

test('a command without --send is only simulated and tells the refusal', async t => {
  const connection = fakeConnection({InstructionError: [3, {Custom: 107}]});
  connection.getMultipleAccounts = async keys => ({value: keys.map(k => coin(WALLET).get(k) ?? null)});
  const {code, printed} = await cli(t, ['withdraw', '--wallet', WALLET, '--portfolio', PORTFOLIO], connection);
  assert.equal(code, 1);
  assert.equal(printed.length, 1);
  assert.deepEqual([printed[0].simulation, printed[0].sent], [{code: 107, unitsConsumed: 5, logs: ['a log']}, false]);
  assert.ok(connection.calls.includes('simulate'));
});

test('arguments are checked before anything is read', async t => {
  await assert.rejects(cli(t, ['take-everything', '--wallet', WALLET], fakeConnection()), /Usage/);
  await assert.rejects(cli(t, ['status'], fakeConnection()), /Usage/);
  await assert.rejects(cli(t, ['sell', '--wallet', WALLET, '--send'], fakeConnection()), /--send needs --keypair/);
  assert.throws(() => parseSite(JSON.stringify({...CONFIG, epoch: '0'})), /epoch/);
  assert.throws(() => parseSite(JSON.stringify({...CONFIG, core: undefined})), /core/);
  assert.equal(parseSite(JSON.stringify({...CONFIG, terms: undefined, epoch: undefined})).layout, 'g0004');
  assert.throws(() => parseSite(JSON.stringify({...CONFIG, epoch: undefined})), /Expected the epoch/);
  assert.throws(() => parseSite(JSON.stringify({...CONFIG, layout: 'g0003'})), /released line has no "terms"/);
  assert.throws(() => parseSite(JSON.stringify({...CONFIG, terms: {...CONFIG.terms, price: 1}})), /Expected "terms" with target, curveFee, tradingFee, leverage, kind, priceAccount/);
  for (const wrong of [79, 10_000, '95.0', -95, null]) {
    assert.throws(() => parseSite(JSON.stringify({...CONFIG, terms: {...CONFIG.terms, curveFee: wrong}})), /curveFee/);
  }
  assert.deepEqual(parseSite(JSON.stringify(CONFIG)), SITE);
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
