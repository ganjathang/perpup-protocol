// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
// Run with: node --test
// Offsets, sizes, magics, tags and codes of the LP lifecycle, copied from INTERFACE.md sections 4,
// 5.4 and 15.5, against Layout.lean and LpLayout.lean.
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { test } from 'node:test';

const read = (name) => readFileSync(new URL(`PerpUpG0003/Wrapper/${name}.lean`, import.meta.url), 'utf8');
const source = `${read('Layout')}\n${read('LpLayout')}`;

/** Constants by namespace; the outer namespace is ''. */
function constants() {
  const found = { '': {} };
  const stack = [''];
  for (const line of source.split('\n')) {
    const open = line.match(/^namespace (\S+)/);
    const close = line.match(/^end (\S+)/);
    const value = line.match(/^\s*abbrev (\w+)\s*: UInt(?:32|64) := (0x[0-9a-f]+|\d+)/);
    if (open) stack.push(open[1].startsWith('PerpUp') ? '' : open[1]);
    else if (close) stack.pop();
    else if (value) {
      const space = (found[stack.at(-1)] ??= {});
      assert.ok(!(value[1] in space), `${value[1]} is defined twice`);
      space[value[1]] = BigInt(value[2]);
    }
  }
  return found;
}
const all = constants();
const numbers = (fields) => Object.fromEntries(Object.entries(fields).map(([k, v]) => [k, Number(v)]));
const text = (value) => Buffer.from(value.toString(16).padStart(value > 0xffffffffn ? 16 : 8, '0'), 'hex').reverse().toString();

// [offset, width] of every field, reserved bytes included.
const POOL = {
  magic: [0, 8], bump: [8, 1], rewardBump: [9, 1], unit: [10, 1], bufferRecorded: [11, 1], epoch: [12, 2], reserved14: [14, 2], mint: [16, 32], curve: [48, 32],
  shareMint: [80, 32], market: [112, 32], portfolio: [144, 32], matcherCtx: [176, 32], adapter: [208, 32], feed: [240, 32], mintRef: [272, 32],
  feeEscrow: [304, 32], releaseEscrow: [336, 32], depositEscrow: [368, 32], shareEscrow: [400, 32], release: [432, 32], marketId: [464, 8],
  migrationPrice: [472, 8], migrationDepth: [480, 8], bufferSeed: [488, 8], feeCarry: [496, 8], lockedShares: [504, 8], lockEpoch: [512, 8],
  matcherVersion: [520, 4], reserved524: [524, 4], lastRiskBase: [528, 8], treasuryAccrued: [536, 8], treasuryPaid: [544, 8], ownerlessAccrued: [552, 8],
  pendingDepositQuote: [560, 8], pendingRedeemShares: [568, 8], owedQuote: [576, 8], owedShares: [584, 8], bufferReturned: [592, 8], graduatedSlot: [600, 8],
  settledUnpaid: [608, 8], bufferInconsistent: [616, 1], reserved617: [617, 7], treasuryHeld: [624, 8], reserved632: [632, 8],
};
const REQUEST = {
  magic: [0, 8], bump: [8, 1], kind: [9, 1], flags: [10, 1], state: [11, 1], nonce: [12, 4], pool: [16, 32], user: [48, 32], quoteAcc: [80, 32], shareAcc: [112, 32],
  amount: [144, 8], minOut: [152, 8], requestSlot: [160, 8], requestTime: [168, 8], lockLot: [176, 4], reserved: [180, 4], owedQuote: [184, 8],
  owedShares: [192, 8], maxForfeit: [200, 8],
};
const LOT = {
  magic: [0, 8], bump: [8, 1], used: [9, 1], reserved10: [10, 2], number: [12, 4], epoch: [16, 8], pool: [24, 32], holder: [56, 32], start: [88, 8], lock: [96, 8],
};
const EPOCH_END = { magic: [0, 8], epoch: [8, 8], shares: [16, 8], payment: [24, 8] };

function covers(fields, size) {
  let at = 0;
  for (const [name, [offset, width]] of Object.entries(fields)) {
    assert.equal(offset, at, name);
    at += width;
  }
  assert.equal(at, size);
}

for (const [space, fields, size, unnamed] of [
  ['Pool', POOL, 640, ['magic', 'reserved14', 'reserved524', 'reserved617', 'reserved632']],
  ['Req', REQUEST, 208, ['magic']],
  ['Lot', LOT, 104, ['magic', 'reserved10']],
  ['End', EPOCH_END, 32, ['magic']],
]) {
  test(`${space}: the fields cover ${size} bytes and the source names each at its offset`, () => {
    covers(fields, size);
    const named = Object.fromEntries(Object.entries(fields).filter(([name]) => !unnamed.includes(name)).map(([name, [offset]]) => [name, offset]));
    assert.deepEqual(numbers(all[space]), named);
  });
}

test('sizes, magics, tags, kinds, states and flags', () => {
  const top = all[''];
  assert.deepEqual([top.poolSize, top.requestSize, top.lotSize, top.epochEndSize].map(Number), [640, 208, 104, 32]);
  assert.deepEqual([top.poolMagic, top.requestMagic, top.lotMagic, top.epochEndMagic].map(text), ['PUPOOL02', 'PULPRQ02', 'PULOT001', 'PULEND01']);
  assert.deepEqual([top.requestTag, top.lotTag, top.epochEndTag].map(text), ['lprq', 'lot_', 'lend']);
  assert.deepEqual([top.kindDeposit, top.kindRedemption, top.statePending, top.stateCollectible, top.flagAcceptZero, top.flagNoLock].map(Number), [0, 1, 0, 3, 1, 4]);
});

test('every Wrapper code has one name and no retired or unassigned code is named', () => {
  const codes = Object.entries(all['']).filter(([name]) => name.startsWith('err')).map(([, value]) => Number(value));
  assert.equal(new Set(codes).size, codes.length);
  for (const code of codes) assert.ok(code >= 1400 && code < 1500 && ![1414, 1429, 1451].includes(code), String(code));
});
