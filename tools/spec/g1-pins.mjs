// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
import {readFileSync, realpathSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
import {readPins} from '../../protocol/read-pin.mjs';

export function checkGenerationPin(line, terms, record) {
  const match = line.generation === 'g0001' && terms.generation === line.generation &&
    record.verdict?.qualified === true && record.candidate?.commit === line.percolatorLean &&
    record.candidate?.leanSvm === line.leanSvm &&
    ['percolatorLean','leanSvm'].every(k => /^[a-f0-9]{40}$/.test(line[k]) && terms.upstream?.[k] === line[k]);
  if (!match) throw Error('G1 qualification, upstream pins and compiled terms must agree');
}

// Once next advances, the build must use the archived G1 line.
export function generationOne(pins = readPins()) {
  const line = pins.released?.g0001 ?? pins.next;
  if (line?.generation !== 'g0001') throw Error('Missing G1 pin');
  return line;
}

export function verifyCurrentPin() {
  const line = generationOne();
  const read = path => JSON.parse(readFileSync(new URL('../../' + path, import.meta.url), 'utf8'));
  const record = read(line.qualification);
  checkGenerationPin(line, read('protocol/generations/g0001/spec/terms.json'), record);
  return candidateHashes(record);
}

export function candidateHashes(record) {
  const names = {core:'core', adapter:'oracleAdapter', matcher:'matcher'};
  return Object.fromEntries(Object.entries(names).map(([role, name]) => {
    const matches = record.executables?.upstream?.filter(row => row.name === name) ?? [];
    const digest = matches[0]?.candidateSha256;
    if (matches.length !== 1 || typeof digest !== 'string' || !/^[a-f0-9]{64}$/.test(digest))
      throw Error('Missing or ambiguous G1 qualification digest for ' + role);
    return [role,digest];
  }));
}
const IS_MAIN = (() => { try { return Boolean(process.argv[1]) && realpathSync(process.argv[1]) === realpathSync(fileURLToPath(import.meta.url)); } catch { return false; } })();
if (IS_MAIN) {
  const hashes = verifyCurrentPin();
  if (process.argv.length > 2) {
    const role = process.argv[2].toLowerCase();
    if (process.argv.length !== 3 || !Object.hasOwn(hashes, role)) throw Error('Expected core, adapter or matcher');
    console.log(hashes[role]);
  }
}
