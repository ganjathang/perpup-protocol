// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//
// What the client builds for given inputs, for the harness to compare with what the programs accept.
// Usage: node graduation-vectors.mjs <inputs as JSON>
import {finalizeHandover, graduate, graduationAddresses, reserveMarket} from './instructions/graduation.mjs';
import {marketCeiling, matcherQuantities, readPool} from './graduation.mjs';

const input = JSON.parse(process.argv[2]);
const {manifest, curve, terms} = input;
const a = graduationAddresses(manifest, {...curve, number: BigInt(curve.number),
  terms: Object.fromEntries(Object.entries(curve.terms).map(([name, value]) => [name, name === 'priceAccount' ? value : BigInt(value)]))});
const [rentBase, rentPerByte] = [BigInt(terms.rentBase), BigInt(terms.rentPerByte)];
const meta = keys => keys.map(k => [k.pubkey, k.isSigner, k.isWritable]);
const built = ix => ({program: ix.programId, keys: meta(ix.keys), data: Buffer.from(ix.data).toString('hex')});
const pool = input.pool && readPool({owner: manifest.release.wrapper, data: Buffer.from(input.pool, 'hex')}, manifest.release.wrapper);
const numbers = object => Object.fromEntries(Object.entries(object).map(([k, v]) => [k, String(v)]));

process.stdout.write(JSON.stringify({
  reserve: built(reserveMarket(manifest, a, {payer: terms.payer, rentBase, rentPerByte})),
  graduate: built(graduate(manifest, a, {payer: terms.payer, expectedHeadVersion: BigInt(terms.version), rentBase, rentPerByte})),
  finalize: built(finalizeHandover(manifest, a, {payer: terms.payer, unit: curve.unit, instanceFund: BigInt(terms.instanceFund)})),
  pool: pool ? numbers(pool) : null,
  ceiling: String(marketCeiling(BigInt(terms.price), BigInt(terms.depth))),
  matcher: numbers(matcherQuantities(BigInt(terms.price), BigInt(terms.depth), BigInt(terms.cash))),
}));
