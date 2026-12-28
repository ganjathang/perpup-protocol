// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// A curve is found by its terms, and a coin's curves by listing records.
import assert from 'node:assert/strict';
import {test} from 'node:test';
import {sizeOf} from './bytes.mjs';
import {CURVE_LAYOUT, CURVE_SIZE, curvesOf, decodeConfig, decodeCurve, offerOf} from './curve-accounts.mjs';
import {SITE, address, coin} from './exit-fixtures.mjs';
import {offerKey} from './offer.mjs';
import {readCurve} from './site.mjs';

const OTHER = {...SITE, terms: {...SITE.terms, tradingFee: 24n}};
const curveOf = site => [...coin(address(40), site)][0];

test('the fields of the record cover it from the mark to the end, but for the reserved bytes', () => {
  const taken = Object.values(CURVE_LAYOUT).map(([type, at]) => [at, at + sizeOf(type)]).concat([[0, 8], [14, 16], [536, 544]]).sort((a, b) => a[0] - b[0]);
  taken.forEach(([from], i) => assert.equal(from, i ? taken[i - 1][1] : 0));
  assert.equal(taken.at(-1)[1], CURVE_SIZE);
});

test('a record whose offer is not that of its terms is refused', () => {
  const [, {data}] = curveOf(SITE);
  assert.deepEqual(offerOf(decodeCurve(data)), {coin: SITE.mint, ...SITE.terms});
  for (const at of [16, 176, 208, 216, 576]) {
    const other = Buffer.from(data);
    other[at] ^= 1;
    assert.throws(() => decodeCurve(other), /not that of the recorded terms|out of range/);
  }
  for (const at of [14, 15, 540]) {
    const reserved = Buffer.from(data);
    reserved[at] = 1;
    assert.throws(() => decodeCurve(reserved), /reserved/);
  }
  assert.throws(() => decodeCurve(data.subarray(1)), /bytes instead of/);
});

test('two offers of a coin are two curves, each found by its terms and both by listing', async () => {
  const accounts = new Map([SITE, OTHER].map(curveOf));
  assert.equal(accounts.size, 2);
  const node = {load: async keys => keys.map(k => accounts.get(k) ?? null), list: async (program, size, at, key) => {
    assert.deepEqual([program, size, at, key], [SITE.curve, CURVE_SIZE, 16, SITE.mint]);
    return [...accounts].map(([k, account]) => ({address: k, ...account}));
  }};
  for (const site of [SITE, OTHER]) assert.equal((await readCurve(site, node)).offer, offerKey({coin: SITE.mint, ...site.terms}));
  await assert.rejects(readCurve({...SITE, terms: {...SITE.terms, curveFee: 96n}}, node), /these terms/);
  assert.deepEqual((await curvesOf(node, SITE.curve, SITE.mint)).map(curve => curve.tradingFeeBps), [25n, 24n]);
  const moved = {list: async () => [{address: address(77), ...curveOf(SITE)[1]}]};
  await assert.rejects(curvesOf(moved, SITE.curve, SITE.mint), /not the address of its terms/);
});

test('the config names no terms in its reserved bytes', () => {
  const data = Buffer.alloc(256);
  data.write('PUREGCF3');
  assert.equal('curveTarget' in decodeConfig(data), false);
  for (const at of [168, 176, 184]) {
    const other = Buffer.from(data);
    other[at] = 1;
    assert.throws(() => decodeConfig(other), /reserved bytes/);
  }
});
