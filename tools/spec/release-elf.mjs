// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

import {verifyCurrentPin} from './g1-pins.mjs';
import {createHash} from 'node:crypto';
import {encodeBase58} from '../../client/lib/solana.mjs';
import {PLACEHOLDER_KEYS} from '../../protocol/generations/validate.mjs';

export const roles = ['core','adapter','matcher','feed','launch'];
export const fixturePublisher = '8P3e13dZ4jF1hcjgreqH8FJQtqfKkFPkWQKndvkyCMsx';
export const placeholder = key => PLACEHOLDER_KEYS.has(key) || key === fixturePublisher || /^1{30}/.test(key);

export function releaseIdentityErrors(input, isKey32) {
  const issues = [];
  if (input.profile !== 'release' || input.feedProfile !== 'release')
    issues.push('explicit release profiles required for Launch and FEED');
  const seen = new Set();
  for (const id of [...roles.map(role => role.toUpperCase() + '_PROGRAM'), 'DEX','TREASURY_OWNER','QUOTE_MINT','PUBLISHER_0']) {
    const key = id === 'QUOTE_MINT' ? input.quoteMint : id === 'PUBLISHER_0' ? input.publisher : input.identities?.[id];
    if (!isKey32(key) || placeholder(key) || seen.has(key))
      issues.push(id + ' needs a distinct non-placeholder release key');
    if (input.identities?.[id] !== undefined && input.identities[id] !== key) issues.push('conflicting ' + id);
    seen.add(key);
  }
  return issues;
}

// The qualified lean-svm output uses one executable PT_LOAD. Inspect instruction
// operands in that segment only. Neither JSON keys nor ELF strings count.
function textSegment(elf) {
  if (elf.length < 120 || elf.subarray(0,7).toString('hex') !== '7f454c46020101' ||
      elf.readUInt16LE(18) !== 247 || elf.readBigUInt64LE(32) !== 64n ||
      elf.readUInt16LE(54) !== 56 || elf.readUInt16LE(56) !== 1 ||
      elf.readUInt32LE(64) !== 1 || elf.readUInt32LE(68) !== 1)
    throw Error('unexpected G1 sBPF ELF layout');
  const start = Number(elf.readBigUInt64LE(72)), length = Number(elf.readBigUInt64LE(96));
  if (start < 120 || start % 8 || !length || length % 8 || start + length > elf.length)
    throw Error('invalid G1 text segment');
  return elf.subarray(start, start + length);
}

// Each public key is four little-endian u64 arguments. A compact MOV64
// sign-extends imm32. Graduate.requireProgram spills the last word to stack.
export function readKeyCalls(elf) {
  const code = textSegment(elf), calls = [];
  for (let start = 0; start + 40 <= code.length; start += 8) {
    const key = Buffer.alloc(32);
    let at = start;
    function word(reg, dest) {
      if (at + 8 > code.length) return false;
      const ins = code.readUInt32LE(at);
      if (ins === (reg << 8 | 0xb7)) {
        key.writeBigInt64LE(BigInt(code.readInt32LE(at + 4)), dest);
        at += 8;
      } else if (ins === (reg << 8 | 0x18) && at + 16 <= code.length && !code.readUInt32LE(at + 8)) {
        key.writeUInt32LE(code.readUInt32LE(at + 4), dest);
        key.writeUInt32LE(code.readUInt32LE(at + 12), dest + 4);
        at += 16;
      } else return false;
      return true;
    }
    const spill = code[start + 1] === 0;
    if (spill) {
      if (!word(0,24) || at + 8 > code.length || code.readUInt16LE(at) !== 0x0a7b) continue;
      at += 8;
    }
    if (!word(2,0) || !word(3,8) || !word(4,16) || (!spill && !word(5,24)) || code[at] !== 0x85) continue;
    calls.push(encodeBase58(key));
  }
  return calls;
}

// Argument order in the qualified G1 compiler output. A change to call order
// requires rechecking this mapping, including every repeated use of each key.
export function expectedCalls(terms, build, role) {
  const keys = Object.fromEntries(terms.identities.map(({id,value}) => [id, value]));
  const {CORE_PROGRAM:C, FEED_PROGRAM:F, MATCHER_PROGRAM:M, ADAPTER_PROGRAM:A,
    DEX:D, TREASURY_OWNER:R} = build.identities ?? {};
  const {TOKEN_PROGRAM:T, SYSTEM_PROGRAM:S, FEED_QUOTE_MINT:U} = keys;
  const Q = build.quoteMint;
  if (role === 'feed') return [S, keys.INSTRUCTIONS_SYSVAR, keys.ED25519_PROGRAM,
    build.publisher, build.genesisHash, S, U, S, S, S];
  if (role === 'launch') return [
    C,T,C,D,Q,T,Q,R,C,C, F,C,D,Q,S,S,C,T,S,S,
    T,T,Q,R,Q,Q,S,Q,T,D, C,Q,C,S,S,T,C,A,M,Q,
    D,C,Q,T,Q,F,S,Q,T,S, S,U,
  ];
  throw Error('unsupported role');
}

export function executableErrors(terms, build, manifest, observed) {
  const qualified = verifyCurrentPin();
  const issues = [];
  if (![1,2].includes(observed?.rentExemptionThreshold))
    issues.push('expected Rent exemption threshold of exactly 1.0 or 2.0');
  if (manifest.dex !== build.identities?.DEX || manifest.treasuryOwner !== build.identities?.TREASURY_OWNER ||
      manifest.feedPublisher !== build.publisher) issues.push('manifest identity mismatch');
  for (const pin of ['percolatorLean','leanSvm']) {
    if (!terms.upstream?.[pin] || manifest.upstream?.[pin] !== terms.upstream[pin] ||
        build.upstream?.[pin] !== terms.upstream[pin]) issues.push('upstream mismatch for ' + pin);
  }
  for (const role of roles) {
    const id = build.identities?.[role.toUpperCase() + '_PROGRAM'];
    const observedProgram = observed?.executables?.[role];
    if (!id || id !== manifest.programs?.[role] || id !== observedProgram?.programId)
      issues.push(role + ' program address mismatch');
    try {
      const encoded = observedProgram?.elfBase64;
      if (typeof encoded !== 'string') throw Error('missing executable');
      const elf = Buffer.from(encoded,'base64');
      if (elf.toString('base64') !== encoded || elf.length < 64 || elf.readUInt32LE(0) !== 0x464c457f ||
          elf.readUInt16LE(18) !== 247) throw Error('invalid executable');
      const hash = createHash('sha256').update(elf).digest('hex');
      if (Object.hasOwn(qualified,role) && hash !== qualified[role])
        issues.push(role + ' executable differs from the qualified G1 candidate');
      if (hash !== build.sha256?.[role] || hash !== manifest.sha256?.[role])
        issues.push(role + ' executable hash mismatch');
      if (role === 'launch' || role === 'feed') {
        const actual = readKeyCalls(elf), expected = expectedCalls(terms,build,role);
        if (actual.length !== expected.length || actual.some((key,i) => key !== expected[i]))
          issues.push(role + ' compiled key arguments mismatch');
      }
    } catch (error) {
      issues.push(role + ' ' + error.message);
    }
  }
  return issues;
}
