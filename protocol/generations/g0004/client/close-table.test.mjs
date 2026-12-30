// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import test from 'node:test';
import {compileV0, encodeBase58} from '../../../../client/lib/solana.mjs';
import {ALT_PROGRAM, createTable, readTable, tableAddresses} from './close-table.mjs';
import {pack} from './bytes.mjs';

const k = name => encodeBase58(createHash('sha256').update(name).digest());
const account = (addresses, {type = 1, deactivated = (1n << 64n) - 1n} = {}) => {
  const head = Buffer.alloc(56);
  head.writeUInt32LE(type, 0);
  head.writeBigUInt64LE(deactivated, 4);
  return Buffer.concat([head, ...addresses.map(address => pack(['key', address]))]);
};
const nodeWith = found => ({load: async () => [found]});

test('only a table of the lookup program that is not being closed is read', async () => {
  const listed = [k('a'), k('b')];
  assert.deepEqual(await readTable(nodeWith({owner: ALT_PROGRAM, data: account(listed)}), k('t')), {key: k('t'), addresses: listed});
  for (const found of [null, {owner: k('other'), data: account(listed)}, {owner: ALT_PROGRAM, data: account(listed, {type: 0})},
    {owner: ALT_PROGRAM, data: account(listed, {deactivated: 7n})}]) {
    await assert.rejects(readTable(nodeWith(found), k('t')), /no lookup table in use/);
  }
});

test('a table only shortens: every address of the message is the one that the instructions name', () => {
  const ix = {programId: k('program'), keys: [{pubkey: k('market'), isSigner: false, isWritable: true},
    {pubkey: k('pool'), isSigner: false, isWritable: false}], data: Buffer.from([1])};
  const table = {key: k('table'), addresses: [k('somebody else'), k('pool'), k('program'), k('wallet')]};
  const compiled = compileV0([ix], k('wallet'), '1'.repeat(32), [table]);
  // the wallet, the market and the program stand in the message; only the pool comes from the table, by its place there
  assert.equal(compiled.staticKeys, 3);
  assert.equal(compiled.lookedUp, 1);
  assert.deepEqual([...compiled.message.subarray(-3)], [0, 1, 1]);
  assert.deepEqual(tableAddresses([ix], [k('market')]), [k('pool')]);
});

test('a table is made and filled in one transaction, twenty addresses at a time', () => {
  const addresses = Array.from({length: 25}, (_, i) => k(`address ${i}`));
  const {instructions} = createTable(k('wallet'), 1000n, addresses);
  assert.deepEqual(instructions.map(ix => [ix.programId === ALT_PROGRAM, ix.data.readUInt32LE(0), ix.data.length]),
    [[true, 0, 13], [true, 2, 12 + 20 * 32], [true, 2, 12 + 5 * 32]]);
});
