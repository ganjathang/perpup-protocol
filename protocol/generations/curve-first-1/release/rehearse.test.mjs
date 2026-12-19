// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
// Offline tests of the rehearsal's arithmetic and fixtures (rehearse-lib.mjs). The arithmetic is checked against
// the literal values the Launch LiteSVM tests pin (rehearsal/launch/launch_tests.rs), so the local-validator
// rehearsal asserts the same numbers the certified program produced there.
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { buyQuote, sellQuote, fillGross, decodeCurve, data, accounts, mintAccountJson, validatorArgs, programsFromReceipt, rehearsalOutcome, restartArgs, CURVE } from './rehearse-lib.mjs';

const gen = JSON.parse(readFileSync(new URL('../generation.json', import.meta.url), 'utf8'));
const SCALE = 10n ** BigInt(gen.terms.launch.quoteDecimals);
const TERMS = { feeBps: BigInt(gen.terms.fees.curveFeeBps), target: BigInt(gen.terms.fundingTargetUsdc) * SCALE };
const fresh = { vQuote: BigInt(gen.terms.launch.virtualQuote), vShares: BigInt(gen.terms.launch.virtualShares), reserve: 0n };

test('first purchase and half sale equal the literals of launch_buy_sell_round_trip_fee_arithmetic', () => {
  const b = buyQuote(fresh, 100n * SCALE, TERMS);
  assert.deepEqual([b.spend, b.fee, b.shares], [99_058_940n, 941_060n, 20_639_302_377n]);
  const s = sellQuote(b.after, b.shares / 2n, b.shares, TERMS);
  assert.deepEqual([s.output, s.fee, s.net], [49_786_358n, 472_971n, 49_313_387n]);
});

test('fillGross reaches the target exactly and freezes; the last share takes the whole reserve', () => {
  const b1 = buyQuote(fresh, 300n * SCALE, TERMS);
  const b2 = buyQuote(b1.after, fillGross(b1.after, TERMS), TERMS);
  assert.equal(b2.after.reserve, TERMS.target);
  assert.equal(b2.freezes, true);
  const s = sellQuote(b2.after, b1.shares + b2.shares, b1.shares + b2.shares, TERMS);
  assert.equal(s.output, TERMS.target);
  assert.equal(s.after.reserve, 0n);
  assert.equal(s.fee, (TERMS.target * TERMS.feeBps + 9_999n) / 10_000n);
});

test('a buy that reaches the target freezes the curve, except the 9-account buy after a reopen', () => {
  // launch_tests.rs launch_reopen_then_refill: after a Reopen the plain Buy leaves the curve Open at the target;
  // only the 12-account Buy with valid evidence freezes it again (Launch.lean freezeUnlessReopened).
  const b1 = buyQuote(fresh, 300n * SCALE, TERMS);
  const below = buyQuote(fresh, 100n * SCALE, TERMS);
  assert.deepEqual([below.reachesTarget, below.freezes], [false, false]);
  const first = buyQuote({ ...b1.after, reopened: 0 }, fillGross(b1.after, TERMS), TERMS);
  assert.deepEqual([first.reachesTarget, first.freezes], [true, true]);
  for (const reopened of [1, true]) {
    const refill = buyQuote({ ...b1.after, reopened }, fillGross(b1.after, TERMS), TERMS);
    assert.deepEqual([refill.reachesTarget, refill.freezes], [true, false]);
    const withEvidence = buyQuote({ ...b1.after, reopened }, fillGross(b1.after, TERMS), TERMS, { evidence: true });
    assert.deepEqual([withEvidence.reachesTarget, withEvidence.freezes], [true, true]);
  }
});

test('chained quotes keep the reopened flag: reopen, sell, refill does not freeze', () => {
  const b1 = buyQuote({ ...fresh, reopened: 0 }, 300n * SCALE, TERMS);
  const full = buyQuote(b1.after, fillGross(b1.after, TERMS), TERMS);
  assert.equal(full.freezes, true);
  assert.equal(full.after.reopened, 0);
  const sold = sellQuote({ ...full.after, reopened: 1 }, 1_000_000_000n, b1.shares + full.shares, TERMS);
  assert.equal(sold.after.reopened, 1);
  const refill = buyQuote(sold.after, fillGross(sold.after, TERMS), TERMS);
  assert.deepEqual([refill.reachesTarget, refill.freezes, refill.after.reopened], [true, false, 1]);
  assert.ok(!('reopened' in buyQuote(fresh, SCALE, TERMS).after), 'a state without the flag stays without it');
});

test('the sale fee never takes the whole output', () => {
  const s = sellQuote({ vQuote: 1n, vShares: 1n, reserve: 1n }, 1n, 1n, TERMS);
  assert.deepEqual([s.output, s.fee, s.net], [1n, 0n, 1n]);
});

test('a sale whose output is zero has no fee and no payout (launch_dust_sale_opt_in)', () => {
  // Launch.lean handleSell: fee = if output > 0 then min nominalFee (output - 1) else 0.
  const b = buyQuote(fresh, 10n * SCALE, TERMS);
  const s = sellQuote(b.after, 1n, b.shares, TERMS);
  assert.deepEqual([s.output, s.fee, s.net], [0n, 0n, 0n]);
  assert.deepEqual(s.after, { vQuote: b.after.vQuote, vShares: b.after.vShares + 1n, reserve: b.after.reserve });
});

test('curve decoding and instruction layouts', () => {
  const d = Buffer.alloc(CURVE.size);
  d.write('PUCURVE1', 0, 'latin1'); d[CURVE.phase] = 1; d[CURVE.reopened] = 1;
  d.writeBigUInt64LE(7n, CURVE.reserve); d.writeBigUInt64LE(99n, CURVE.frozenAt);
  assert.deepEqual(decodeCurve(d), { phase: 1, reopened: 1, vQuote: 0n, vShares: 0n, reserve: 7n, frozenAt: 99n });
  assert.throws(() => decodeCurve(Buffer.alloc(CURVE.size)), /not a curve/);
  assert.deepEqual([...data.sell(1n, 2n, 1)], [3, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1]);
  assert.equal(data.buy(5n, 6n).length, 17);
  assert.equal(data.open(Buffer.alloc(32, 9)).length, 33);
  const c = { curve: 'C', shares: 'S', escrow: 'E' };
  assert.deepEqual(accounts.open('P', c, 'Q').map(m => m.pubkey).slice(0, 5), ['P', 'C', 'S', 'E', 'Q']);
  const t = accounts.trade('H', 'HS', 'HQ', c, 'Q', 'T');
  assert.deepEqual(t.map(m => m.pubkey), ['H', 'C', 'S', 'HS', 'Q', 'E', 'HQ', 'T', 'TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA']);
  assert.deepEqual(t.map(m => m.isWritable), [true, true, true, true, false, true, true, true, false]);
});

test('genesis fixtures: an initialized 6-decimal mint without freeze authority; programs immutable at receipt IDs', () => {
  const j = mintAccountJson('M', { decimals: 6, mintAuthority: Buffer.alloc(32, 4), lamports: 1 });
  const d = Buffer.from(j.account.data[0], 'base64');
  assert.equal(d.length, 82); assert.equal(d.readUInt32LE(0), 1); assert.equal(d[44], 6); assert.equal(d[45], 1); assert.equal(d.readUInt32LE(46), 0);
  const args = validatorArgs({ ledger: 'L', rpcPort: 18999, mint: 'W', programs: [{ id: 'P', elf: 'p.so' }], accountFiles: [{ address: 'M', file: 'm.json' }] });
  assert.deepEqual(args.slice(args.indexOf('--upgradeable-program'), args.indexOf('--upgradeable-program') + 4), ['--upgradeable-program', 'P', 'p.so', 'none']);
  assert.ok(args.includes('--reset'));
  const progs = programsFromReceipt({ identities: { core: 'X', splitter: 'Y' }, programs: { core: { elf: 'c.so', sha256: 'h' }, feeSplitter: { elf: 's.so', sha256: 'i' } } });
  assert.deepEqual(progs.map(p => [p.key, p.id]), [['core', 'X'], ['feeSplitter', 'Y']]);
});

test('a run with journeys not run is partial, never passed', () => {
  assert.equal(rehearsalOutcome([]), 'passed');
  assert.equal(rehearsalOutcome([{ step: 'Graduate' }, { step: 'Claim' }]), 'partial: 2 journeys not run');
});

test('a warp restart keeps the ledger: no --reset, no genesis-only programs or accounts, a warp slot', () => {
  const args = validatorArgs({ ledger: 'L', rpcPort: 18999, mint: 'W', programs: [{ id: 'P', elf: 'p.so' }], accountFiles: [{ address: 'M', file: 'm.json' }] });
  const r = restartArgs(args, 5000n);
  assert.ok(!r.includes('--reset') && !r.includes('--upgradeable-program') && !r.includes('--account') && !r.includes('p.so'));
  assert.deepEqual(r.slice(-2), ['--warp-slot', '5000']);
  assert.equal(r[r.indexOf('--ledger') + 1], 'L');
});
