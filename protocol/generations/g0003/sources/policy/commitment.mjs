// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//
// The commitment stored in ReleaseV1.policy: sha256("PUPOLV03" || for every constant of Policy.lean
// before the formulas, in order: name length u8, name, value u64).
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';

export const SOURCE = new URL('PerpUpG0003/Policy.lean', import.meta.url);

/** Name and value of every policy constant, in source order. */
export function values(source = readFileSync(SOURCE, 'utf8')) {
  const text = source.slice(0, source.indexOf('### Formulas'));
  const found = [...text.matchAll(/^abbrev (\w+) : UInt(?:8|16|64) := (\d+)$/gm)].map(([, name, value]) => [name, BigInt(value)]);
  if (found.length === 0 || found.length !== text.match(/\babbrev\b/g).length) throw new Error('Policy.lean holds a constant in another form');
  return found;
}

export function policyCommitment(entries = values()) {
  const hash = createHash('sha256').update('PUPOLV03');
  for (const [name, value] of entries) {
    const word = Buffer.alloc(8);
    word.writeBigUInt64LE(value);
    hash.update(Buffer.from([name.length])).update(name).update(word);
  }
  return hash.digest();
}
