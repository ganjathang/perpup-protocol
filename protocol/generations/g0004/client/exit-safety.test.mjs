// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Sending and rent: a signed packet is on disk before it leaves, is followed by its signature after a crash and never
// signed again while it is undecided; the rent a node names has a bound.
import assert from 'node:assert/strict';
import {existsSync, mkdtempSync, readFileSync, rmSync, writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {test} from 'node:test';
import {Keypair, decodeBase58, encodeBase58} from '../../../../client/lib/solana.mjs';
import {MAGIC, SIZE} from './core-accounts.mjs';
import {run} from './exit-cli.mjs';
import {mostRent, rentOf} from './rent.mjs';

const address = n => encodeBase58(Buffer.alloc(32, n));
const SITE = Object.fromEntries(['register', 'curve', 'wrapper', 'core', 'adapterProgram', 'matcherProgram', 'dex', 'vault', 'quoteMint',
  'tokenProgram', 'mint'].map((name, i) => [name, address(i + 1)]).concat([['epoch', 0]]));

function workspace(t) {
  const dir = mkdtempSync(join(tmpdir(), 'exit-send-'));
  t.after(() => rmSync(dir, {recursive: true, force: true}));
  const signer = Keypair.generate();
  writeFileSync(join(dir, 'key.json'), JSON.stringify([...signer.secretKey]), {mode: 0o600});
  writeFileSync(join(dir, 'site.json'), JSON.stringify(SITE));
  const data = Buffer.alloc(SIZE.portfolio);
  data.writeUInt32LE(MAGIC.portfolio, 0);
  for (const [offset, key] of [[8, SITE.dex], [40, signer.publicKey]]) decodeBase58(key, 32).copy(data, offset);
  data.writeBigUInt64LE(7n, 104);
  return {dir, signer, portfolio: {owner: SITE.core, data}, journal: join(dir, 'site.json.journal')};
}

/** A node with the portfolio; `status` answers a signature, `submit` takes a sent transaction. */
function node({portfolio}, {status = () => null, submit = () => {}, height = 1} = {}) {
  const calls = {blockhash: 0, sent: []};
  return {calls,
    getMultipleAccounts: async keys => ({value: keys.map(k => (k === address(41) ? portfolio : null))}),
    getProgramAccounts: async () => [],
    getMinimumBalanceForRentExemption: async size => size,
    getAccountInfo: async () => ({data: Buffer.alloc(40)}),
    getLatestBlockhash: async () => { calls.blockhash += 1; return {blockhash: address(9), lastValidBlockHeight: 10}; },
    getBlockHeight: async () => height,
    getSignatureStatuses: async signatures => [status(signatures[0])],
    simulate: async () => ({err: null, logs: [], unitsConsumed: 1}),
    sendRawTransaction: async wire => { calls.sent.push(wire); await submit(wire); },
  };
}

async function send(work, connection) {
  const printed = [];
  const argv = ['withdraw', '--send', '--keypair', join(work.dir, 'key.json'), '--portfolio', address(41), '--rpc', 'http://node',
    '--config', join(work.dir, 'site.json')];
  const code = await run(argv, {connectionOf: () => connection, print: line => printed.push(JSON.parse(line)), pollMs: 0, polls: 3});
  return {code, printed};
}

const packets = work => readFileSync(work.journal, 'utf8').trim().split('\n').map(line => JSON.parse(line));

test('the packet is on disk before it is sent', async t => {
  const work = workspace(t);
  let onDisk = null;
  const connection = node(work, {submit: () => { onDisk = existsSync(work.journal) ? packets(work) : []; },
    status: () => ({confirmationStatus: 'finalized', err: null})});
  const {code} = await send(work, connection);
  assert.equal(code, 0);
  assert.equal(onDisk.length, 1);
  assert.equal(onDisk[0].wire, connection.calls.sent[0].toString('base64'));
  assert.deepEqual(packets(work).map(line => line.status).filter(Boolean), ['landed']);
});

test('after a lost answer the next start follows the same signature and signs nothing', async t => {
  const work = workspace(t);
  const first = node(work, {submit: () => { throw new Error('socket hang up'); }});
  assert.equal((await send(work, first)).code, 3);
  const [{signature}] = packets(work);

  const undecided = node(work);
  assert.equal((await send(work, undecided)).code, 3);
  assert.equal(undecided.calls.blockhash, 0);
  assert.ok(undecided.calls.sent.every(wire => wire.equals(first.calls.sent[0])), 'only the same bytes again');

  const found = node(work, {status: asked => (asked === signature ? {confirmationStatus: 'finalized', err: null} : null)});
  const {code, printed} = await send(work, found);
  assert.deepEqual([code, printed.at(-1).signature, printed.at(-1).outcome], [0, signature, 'landed']);
  assert.equal(found.calls.blockhash, 0);
});

test('a packet that expired unseen is closed, and only the run after that signs again', async t => {
  const work = workspace(t);
  await send(work, node(work, {submit: () => { throw new Error('timeout'); }}));
  const gone = node(work, {height: 11});
  const {code, printed} = await send(work, gone);
  assert.deepEqual([code, printed.at(-1).outcome, gone.calls.blockhash], [4, 'expired', 0]);
});

test('a running sender holds the journal', async t => {
  const work = workspace(t);
  writeFileSync(`${work.journal}.lock`, String(process.pid));
  await assert.rejects(send(work, node(work)), /another/);
});

test('the rent a node names is taken up to the rate of the cluster', async () => {
  const asks = lamports => ({rent: async () => lamports});
  assert.equal(await rentOf(asks(mostRent(208)), 208), mostRent(208));
  await assert.rejects(rentOf(asks(mostRent(208) + 1n), 208), /rent/);
});
