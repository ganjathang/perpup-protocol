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
import {SITE, address, coin} from './exit-fixtures.mjs';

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
  writeFileSync(config, JSON.stringify(SITE));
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
    assert.match(message, /^getProgramAccounts: /);
    assert.match(message, /did not list accounts/);
    assert.match(message, UNKNOWN);
    assert.match(message, /--rpc and a node that answers getProgramAccounts/);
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
  assert.match(message, /^getAccountInfo: HTTP 503\nThe node did not answer/);
  assert.match(message, UNKNOWN);
});
