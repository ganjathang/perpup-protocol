// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

import assert from 'node:assert/strict';
import test from 'node:test';
import {encodeBase58, findProgramAddress} from '../../../../client/lib/solana.mjs';
import {releaseAddress} from './addresses.mjs';
import {pack} from './bytes.mjs';
import {decodeAccount} from './accounts.mjs';
import {setComputeUnitLimit, setComputeUnitPrice} from './compute.mjs';
import {loadSuite, manifestParts} from './fixtures/load.mjs';
import * as curve from './instructions/curve.mjs';
import * as feed from './instructions/feed.mjs';
import {finalizeHandover, graduate, graduationAddresses} from './instructions/graduation.mjs';
import * as register from './instructions/register.mjs';

/** The builder of every recorded instruction; the key is the start of the vector's name. */
const suites = {
  register: ids => ({
    'Initialize': i => [register.initialize(ids.register, i)],
    'SetParams': i => [register.setParams(ids.register, i)],
    'ProposeRelease': i => [setComputeUnitLimit(400_000), register.proposeRelease({
      platform: {register: ids.register, quoteMint: i.quoteMint, tokenProgram: i.tokenProgram}, release: i}, i)],
    'CancelRelease': i => [register.cancelRelease(ids.register, i)],
    'ActivateRelease': i => [register.activateRelease(ids.register, i)],
    'ProposeOperator': i => [register.proposeOperator(ids.register, i)],
    'CancelOperator': i => [register.cancelOperator(ids.register, i)],
    'AcceptOperator': i => [register.acceptOperator(ids.register, i)],
    'RecommendMarket': i => [register.recommendMarket(ids.register, i)],
    'ClearRecommendation': i => [register.clearRecommendation(ids.register, i)],
    'MarkResolved': i => [register.markResolved(ids.register, i)],
  }),
  curve: ids => ({
    'Open': i => [curve.open(ids, i)],
    'BuyV1': i => [curve.buy(ids, i, i)],
    'SellV1': i => [curve.sell(ids, i, i)],
    'Reopen': i => [curve.reopen(ids, i)],
    'SweepV1': i => [curve.sweep(ids, i, i)],
    'RecoveryResetV1': i => [curve.recoveryReset(ids, i)],
  }),
  feed: ids => ({
    'InitMintRef': i => [feed.initMintRef(i.feed, i)],
    'InitPrice': i => [feed.initPrice(i.feed, i)],
    'Publish': i => [feed.publish(i.feed, i)],
    'Aggregate': i => [feed.aggregate(i.feed, i)],
    'Observe': i => {
      const message = feed.observationMessage({feed: i.feed, genesisHash: Buffer.from(ids.genesisHash, 'hex')}, i, i.leg);
      return [feed.verifyObservation({publisher: i.publisher, signature: Buffer.from(i.signature, 'hex'), message}),
        feed.observe(i.feed, {...i, ...i.legs[i.leg], signerMask: 1})];
    },
  }),
};

const matching = (builders, name) => Object.entries(builders).find(([start]) => name === start || name.startsWith(`${start} `) || name.startsWith(`${start},`) || name.startsWith(`${start}:`))?.[1];

for (const [name, buildersOf] of Object.entries(suites)) {
  const {identities, vectors} = loadSuite(name);
  const builders = buildersOf(identities);
  for (const vector of vectors) {
    test(`${name}: ${vector.name} is byte for byte the instruction the real programs executed`, () => {
      assert.deepEqual(matching(builders, vector.name)(vector.inputs), vector.instructions);
    });
  }
  test(`${name}: every builder has a vector`, () => {
    for (const start of Object.keys(builders)) assert.ok(vectors.some(v => v.name.startsWith(start) && !v.error), start);
  });
}

const graduation = loadSuite('graduation');
for (const vector of graduation.vectors.filter(v => 'triedBumps' in v.inputs && !v.name.startsWith('broken:'))) {
  test(`graduation: the five instructions of "${vector.name}"`, () => {
    const {identities, find} = graduation;
    const record = decodeAccount('release', find('graduation').before.get(releaseAddress(identities.register, 1)).data);
    const manifest = manifestParts(identities, record);
    const {inputs: i, before} = vector;
    const [curveKey] = [...before].find(([, a]) => a?.owner === identities.curve && a.length === 576);
    const {shareMint} = decodeAccount('curve', before.get(curveKey).data);
    const a = graduationAddresses(manifest, {...i, shareMint});
    assert.deepEqual([a.pool.bumps, a.pool.triedBumps], [i.bumps, i.triedBumps]);
    assert.deepEqual([setComputeUnitLimit(i.computeUnitLimit), setComputeUnitPrice(i.computeUnitPrice), feed.publish(identities.feed, i),
      graduate(manifest, a, {...i, expectedHeadVersion: 1}), finalizeHandover(manifest, a, i)], vector.instructions);
  });
}

test('graduation: the second curve of a mint names the record of the first', () => {
  const {identities, find} = graduation;
  const {inputs, instructions} = find('Open: the last market is resolved');
  assert.deepEqual([curve.open(identities, inputs)], instructions);
});

test('a reset has no builder except the recovery reset', () => {
  for (const name of ['reset', 'sweepReset', 'refundResetHolder']) assert.equal(curve[name], undefined, name);
});

test('RecommendMarket names the accounts of a market the real Wrapper created', () => {
  const vector = graduation.find('RecommendMarket of the real market');
  assert.deepEqual([register.recommendMarket(graduation.identities.register, vector.inputs)], vector.instructions);
});

test('the two rounds of section 8.8 have the digests printed there', () => {
  // The direct round is the one of `feed_examples.py`, next to the contract.
  const leg = venue => ({venue, pool: encodeBase58(Buffer.alloc(32, venue)), price: 29_990_000, conf: 29_990, depth: 1_000_000_000});
  const direct = {unit: -2, flags: 0, observedSlot: 2_495, observedTime: 998, wsolPrice: 0, wsolConf: 0, legs: [leg(1), leg(2)]};
  const {find} = loadSuite('feed');
  const small = (venue, price, conf, depth) => ({venue, pool: encodeBase58(Buffer.alloc(32, venue)), price, conf, depth});
  const twoHop = {unit: -4, flags: 1, observedSlot: 2_495, observedTime: 998, wsolPrice: 150_123_450, wsolConf: 150_120,
    legs: [small(1, 200_000, 200, 5_000_000_000), small(2, 200_400, 250, 3_000_000_000)]};
  assert.equal(feed.pairDigest(twoHop).toString('hex'), '0a1d9802dccc6e06e3c4c647504cfefe81f8f77ec419999a');
  assert.equal(feed.pairDigest(direct).toString('hex'), '005ce6224706e3c727979d6de05554efca4ec3ec64882adb');
  const {inputs} = find('Aggregate two-hop');
  assert.equal(feed.pairDigest(inputs).toString('hex'), inputs.digest);
  assert.deepEqual(feed.pairDigest({...inputs, legs: inputs.legs.toReversed()}), feed.pairDigest(inputs));
});

test('observes each signer at its own address and appends the second pair in leg order', () => {
  const {inputs: round} = loadSuite('feed').find('Aggregate two-hop');
  const {feed: program, mint, legs} = round;
  const {inputs: seen} = loadSuite('feed').find('Observe two-hop, leg 1');
  const expected = (leg, mask) => findProgramAddress([
    pack(['u16', 0x7665], ['u16', leg.venue]), pack(['key', mint]), pack(['key', leg.pool]), Buffer.from([mask]),
  ], program).address;
  const leg = legs[1];
  for (const mask of [1, 2, 4]) {
    assert.equal(feed.observe(program, {...seen, ...leg, signerMask: mask}).keys[1].pubkey, expected(leg, mask));
  }
  assert.equal(new Set([1, 2, 4].map(mask => expected(leg, mask))).size, 3);
  const old = feed.aggregate(program, {...round, signerMasks: [null]});
  const one = feed.aggregate(program, round);
  const two = feed.aggregate(program, {...round, signerMasks: [4, 1]});
  assert.deepEqual(one.keys.map(({pubkey}) => pubkey), [
    old.keys[0].pubkey, ...legs.map(leg => expected(leg, 1)), ...old.keys.slice(3).map(({pubkey}) => pubkey),
  ]);
  assert.deepEqual(two.keys.map(({pubkey}) => pubkey), [
    old.keys[0].pubkey, ...legs.map(leg => expected(leg, 4)), ...old.keys.slice(3).map(({pubkey}) => pubkey),
    ...legs.map(leg => expected(leg, 1)),
  ]);
  assert.deepEqual(two.keys.slice(5).map(({isSigner, isWritable}) => [isSigner, isWritable]), [[false, false], [false, false]]);
  for (const signerMasks of [[], [0], [3], [256], [1, 1], [1, null], [1, 2, 4]]) {
    assert.throws(() => feed.aggregate(program, {...round, signerMasks}), /signer mask/);
  }
});
