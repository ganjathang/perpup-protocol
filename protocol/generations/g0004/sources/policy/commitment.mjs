// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//
// The commitment of the policy: sha256 over "PUPOLV04" and, for every constant of the matcher's policy
// and of this release's policy before the formulas, in that order, the length of its name, the name and
// the value as a little-endian u64.
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';

export const POLICY = new URL('./PerpUpG0004/Policy.lean', import.meta.url);
export const MATCHER_POLICY = new URL('../matcher/PerpUpG0004/Matcher/Policy.lean', import.meta.url);

export function constants(source) {
  const before = source.split('/-! ### Formulas')[0];
  return [...before.matchAll(/^abbrev (\w+) : UInt\d+ := (\d+)$/gm)].map((m) => [m[1], BigInt(m[2])]);
}

export function policyConstants() {
  return [MATCHER_POLICY, POLICY].flatMap((file) => constants(readFileSync(file, 'utf8')));
}

export function policyCommitment(list = policyConstants()) {
  const hash = createHash('sha256').update('PUPOLV04');
  for (const [name, value] of list) {
    const word = Buffer.alloc(8);
    word.writeBigUInt64LE(value);
    hash.update(Buffer.from([name.length])).update(name).update(word);
  }
  return hash.digest();
}
