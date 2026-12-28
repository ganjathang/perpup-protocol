// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The command line against the answers of a node that limits requests or does not list accounts. The answers are in the
// form of Agave's JSON-RPC server (-32010 for a key that it does not index) and of its public front ends (HTTP 429, 403).
import assert from 'node:assert/strict';
import {mkdtempSync, rmSync, writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {test} from 'node:test';
import {Connection} from '../../../../client/lib/solana.mjs';
import {run} from './exit-cli.mjs';
import {CONFIG, SITE, address, coin} from './exit-fixtures.mjs';

const WALLET = address(40);

const reply = (status, body) => ({ok: status === 200, status, json: async () => body});
const rpcError = (code, message) => reply(200, {jsonrpc: '2.0', id: 1, error: {code, message}});
const result = value => reply(200, {jsonrpc: '2.0', id: 1, result: value});

const NOT_INDEXED = rpcError(-32010, 'TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA excluded from account secondary indexes; '
  + 'this RPC method unavailable for key');
const LIMIT = reply(429, {jsonrpc: '2.0', id: 1, error: {code: 429, message: 'Too many requests for a specific RPC call'}});

/** A node that answers the reads of the coin and gives `refusal` to the method. */
function node(method, refusal) {
  const accounts = coin(WALLET);
  const encoded = key => accounts.get(key) && {owner: accounts.get(key).owner, data: [accounts.get(key).data.toString('base64'), 'base64']};
  return async (url, {body}) => {
    const {method: asked, params} = JSON.parse(body);
    if (asked === method) return refusal;
    if (asked === 'getMultipleAccounts') return result({context: {slot: 1}, value: params[0].map(key => encoded(key) ?? null)});
    if (asked === 'getAccountInfo') return result({context: {slot: 1}, value: {owner: SITE.core, data: [Buffer.alloc(40).toString('base64'), 'base64']}});
    throw new Error(`unexpected ${asked}`);
  };
}

async function status(t, fetchImpl) {
  const dir = mkdtempSync(join(tmpdir(), 'node-errors-'));
  t.after(() => rmSync(dir, {recursive: true, force: true}));
  const config = join(dir, 'site.json');
  writeFileSync(config, JSON.stringify(CONFIG));
  const printed = [];
  const done = run(['status', '--wallet', WALLET, '--rpc', 'http://node', '--config', config],
    {connectionOf: url => new Connection(url, {fetchImpl}), print: line => printed.push(line)});
  const error = await done.then(() => assert.fail(`status answered ${printed}`), failure => failure);
  assert.deepEqual(printed, []);
  return error.message;
}

const UNKNOWN = /says nothing about what the wallet holds/;

for (const [name, refusal] of [['does not index the key', NOT_INDEXED], ['forbids the call', reply(403, {})],
  ['does not know the method', rpcError(-32601, 'Method not found')]]) {
  test(`a node that ${name} is told, and nothing is reported as held or not held`, async t => {
    const message = await status(t, node('getProgramAccounts', refusal));
    assert.match(message, /^getProgramAccounts at --rpc: (error -\d+|HTTP 403)\n/);
    assert.match(message, /did not list accounts/);
    assert.match(message, UNKNOWN);
    assert.match(message, /[Gg]ive --rpc a node that answers getProgramAccounts/);
  });
}

for (const method of ['getMultipleAccounts', 'getProgramAccounts']) {
  test(`a limit at ${method} says to wait`, async t => {
    const message = await status(t, node(method, LIMIT));
    assert.match(message, /HTTP 429/);
    assert.match(message, /limits requests.*Wait a minute/);
    assert.match(message, UNKNOWN);
  });
}

test('any other refusal of the node says that nothing is known', async t => {
  const message = await status(t, node('getAccountInfo', reply(503, {})));
  assert.match(message, /^getAccountInfo at --rpc: HTTP 503\nCheck the address given with --rpc/);
  assert.match(message, UNKNOWN);
});

const SECRET_URL = 'https://node.example/v2/KEY123?api-key=KEY123';

async function failure(t, {url = SECRET_URL, extra = [], fetchImpl, connectionOf = at => new Connection(at, {fetchImpl}), command = ['status']}) {
  const dir = mkdtempSync(join(tmpdir(), 'node-errors-'));
  t.after(() => rmSync(dir, {recursive: true, force: true}));
  writeFileSync(join(dir, 'site.json'), JSON.stringify(CONFIG));
  const printed = [];
  const error = await run([...command, '--wallet', WALLET, '--rpc', url, '--config', join(dir, 'site.json'), ...extra],
    {connectionOf, print: line => printed.push(line)}).then(() => assert.fail(`answered ${printed}`), found => found);
  assert.deepEqual(printed, []);
  assert.equal(error.cause, undefined);
  return error.message;
}

test('neither the words of the node nor its address are repeated', async t => {
  const refusals = [async () => rpcError(-32005, `invalid api key for ${SECRET_URL}`), async url => { throw new TypeError(`failed: ${url}`); },
    async () => ({ok: true, status: 200, json: async () => { throw new SyntaxError(`Unexpected token in "${SECRET_URL}"`); }})];
  for (const fetchImpl of refusals) {
    const message = await failure(t, {fetchImpl});
    assert.match(message, /^getMultipleAccounts at --rpc: (error -32005|no readable answer)\n/);
    assert.doesNotMatch(message, /KEY123|node\.example/);
  }
  assert.doesNotMatch(await failure(t, {url: 'http//KEY123', fetchImpl: undefined}), /KEY123/);
});

test('a refused access is told as such', async t => {
  assert.match(await failure(t, {fetchImpl: async () => reply(401, {})}), /^getMultipleAccounts at --rpc: HTTP 401\nThe node refuses access/);
});

test('a failure of the second node names the option that named it', async t => {
  const main = node('none', null);
  const connectionOf = at => new Connection(at, {fetchImpl: at === 'http://second' ? async () => LIMIT
    : async (url, options) => (JSON.parse(options.body).method === 'getGenesisHash' ? result(address(70)) : main(url, options))});
  const message = await failure(t, {url: 'http://node', connectionOf, command: ['abandon', 'x'], extra: ['--check-rpc', 'http://second']});
  assert.match(message, /^getGenesisHash at --check-rpc: HTTP 429\n.*name another node with --check-rpc/);
});

test('a simulation without an explicit result is not an accepted dry run', async t => {
  const answers = node('simulateTransaction', result({context: {slot: 1}, value: {logs: []}}));
  const fetchImpl = async (url, options) => {
    const {method} = JSON.parse(options.body);
    if (method === 'getLatestBlockhash') return result({context: {slot: 1}, value: {blockhash: address(80), lastValidBlockHeight: 9}});
    if (method === 'getMinimumBalanceForRentExemption') return result(890880);
    if (method === 'getProgramAccounts') return result([]);
    return answers(url, options);
  };
  const message = await failure(t, {url: 'http://node', fetchImpl, command: ['reopen']});
  assert.match(message, /^simulateTransaction at --rpc: no readable answer\n/);
});

test('a 403 on the listing names both causes and both ways out', async t => {
  const message = await failure(t, {url: 'http://node', fetchImpl: node('getProgramAccounts', reply(403, {}))});
  assert.match(message, /may not offer the listing, or not allow this access/);
  assert.match(message, /Check the access in the address given with --rpc, or give --rpc a node that answers getProgramAccounts/);
});
