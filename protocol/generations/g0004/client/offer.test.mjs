// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import test from 'node:test';
import {decodeBase58, findProgramAddress} from '../../../../client/lib/solana.mjs';
import {USDC, curveSeeds, marketSeeds, offerId, poolSeeds, slotSeeds} from './offer.mjs';

const coin = 'So11111111111111111111111111111111111111112';
const program = 'TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA';
const terms = {coin, target: 10_000n * USDC, curveFee: 100n, tradingFee: 10n, leverage: 3n, priceAccount: coin, kind: 0n};

test('the identity is the hash of the domain, the coin and the six terms, little-endian', () => {
  const bytes = Buffer.concat([Buffer.from('PUOFFER2'), decodeBase58(coin, 32),
    Buffer.from('00e40b5402000000', 'hex'), Buffer.from('64000a0003', 'hex'), decodeBase58(coin, 32), Buffer.from('00', 'hex')]);
  assert.equal(bytes.length, 86);
  assert.deepEqual(offerId(terms), createHash('sha256').update(bytes).digest());
});

test('every term and the coin change the identity and each address', () => {
  const others = [{target: 10_001n * USDC}, {curveFee: 101n}, {tradingFee: 1_000n}, {leverage: 2n}, {priceAccount: program}, {kind: 1n}, {coin: program}];
  const ids = [terms, ...others.map(other => ({...terms, ...other}))].map(t => offerId(t).toString('hex'));
  assert.equal(new Set(ids).size, ids.length);
  const offer = offerId(terms);
  const curve = findProgramAddress(curveSeeds(offer, 0n), program).address;
  const all = [curve, ...[curveSeeds(offer, 1n), slotSeeds(offer), marketSeeds(offer, 0n), poolSeeds(curve, 0n)]
    .map(seeds => findProgramAddress(seeds, program).address)];
  assert.equal(new Set(all).size, all.length);
  assert.ok([curveSeeds(offer, 0n), poolSeeds(curve, 0n)].every(seeds => seeds.every(seed => seed.length <= 32)));
});

test('a term outside its range has no identity', () => {
  const inside = [{target: 2n * USDC}, {target: 1_000_000n * USDC}, {curveFee: 80n}, {curveFee: 9_999n}, {tradingFee: 10n}, {tradingFee: 1_000n}, {leverage: 2n}, {leverage: 3n}, {kind: 0n}, {kind: 1n}];
  for (const one of inside) assert.equal(offerId({...terms, ...one}).length, 32);
  const outside = [{target: 0n}, {target: USDC}, {target: 2n * USDC - 1n}, {target: 2n * USDC + 1n}, {target: 1_000_001n * USDC}, {curveFee: 79n}, {curveFee: 10_000n},
    {tradingFee: 9n}, {tradingFee: 1_001n}, {curveFee: 100},
    {leverage: 1n}, {leverage: 4n}, {leverage: undefined}, {priceAccount: undefined}, {priceAccount: 'not an address'}, {kind: 2n}, {kind: 255n}, {kind: undefined}, {kind: 0}];
  for (const one of outside) assert.throws(() => offerId({...terms, ...one}), RangeError);
});
