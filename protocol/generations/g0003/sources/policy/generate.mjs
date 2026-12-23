// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//
// The policy source of one build. The generators of Wrapper and Verifier call it, write its text
// into their stage and take the commitment from that same text.
//
// A draft uses Policy.lean as it is, with the test key of the Curve's drafts as treasury owner. A
// release writes the four words of its own key, and refuses a key other than the one compiled into
// the Curve it is built for (INTERFACE.md section 12.4).
import { readFileSync } from 'node:fs';
import { join } from 'node:path';
import { draft } from '../curve/generate.mjs';
import { decodeKey } from '../register/generate.mjs';
import { SOURCE, policyCommitment, values } from './commitment.mjs';

const WORDS = [0, 1, 2, 3];

/** The treasury owner compiled into a Curve, read from its generated Ids.lean. */
export function curveTreasury(ids) {
  const key = Buffer.alloc(32);
  for (const i of WORDS) {
    const found = [...ids.matchAll(new RegExp(`^abbrev TREASURY_OWNER_${i} : UInt64 := 0x([0-9a-f]+)$`, 'gm'))];
    if (found.length !== 1) throw new Error('the Curve source names no treasury owner');
    key.writeBigUInt64LE(BigInt(`0x${found[0][1]}`), 8 * i);
  }
  return key;
}

/** The generated identities of a Curve built by its build.sh for the same profile. */
export function readCurveIds(folder) {
  if (readFileSync(join(folder, 'profile'), 'utf8').trim() !== 'release') throw new Error('the Curve is no release build');
  return readFileSync(join(folder, 'stage/PerpUpG0003/Curve/Ids.lean'), 'utf8');
}

export function withTreasury(key, source = readFileSync(SOURCE, 'utf8')) {
  return WORDS.reduce((text, i) => {
    const line = new RegExp(`^(abbrev LP_TREASURY_OWNER_${i} : UInt64 := )\\d+$`, 'gm');
    if (text.match(line)?.length !== 1) throw new Error('Policy.lean has no place for the treasury owner');
    return text.replace(line, `$1${key.readBigUInt64LE(8 * i)}`);
  }, source);
}

/** `treasuryOwner` in base58 and the Curve's Ids.lean belong to a release only. */
export function policy(profile, treasuryOwner, curveIds) {
  const test = draft().TREASURY_OWNER;
  let key = test;
  if (profile === 'release') {
    key = decodeKey(treasuryOwner);
    if (key.every((b) => b === 0) || Object.values(draft()).some((k) => k.equals(key))) throw new Error('the treasury owner is zero or a test identity');
    if (curveIds === undefined) throw new Error('a release needs the Curve it is built for');
    if (!curveTreasury(curveIds).equals(key)) throw new Error('the Curve is compiled with another treasury owner');
  } else if (profile !== 'draft') {
    throw new Error('profile must be draft or release');
  } else if (treasuryOwner !== undefined || curveIds !== undefined) {
    throw new Error('a draft takes no treasury owner');
  }
  const source = withTreasury(key);
  return { source, commitment: policyCommitment(values(source)) };
}
