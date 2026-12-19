// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
import {createHash} from 'node:crypto';
import {mkdirSync, readFileSync, writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {loadSuite} from '../../tools/conformance/format.mjs';
export function writeDraftSuite(elf, dir, role, description, build) {
  const binary = readFileSync(elf);
  if (binary.length < 64 || binary.readUInt32BE() !== 0x7f454c46 || binary.readUInt16LE(18) !== 247) {
    throw new Error('Expected a Solana BPF ELF');
  }
  const hash = createHash('sha256').update(binary).digest('hex');
  const vectors = build(hash);
  mkdirSync(dir);
  const write = (name, value) => writeFileSync(join(dir, name + '.json'), JSON.stringify(value, null, 2) + '\n');
  write('suite', {$spdx: vectors[0].$spdx, format: 'perpup-conformance-suite/1', name: 'g0001-' + role,
    description, roles: {[role]: 'perpup_' + role + '.so'},
    identitySet: 'draft', referenceSha256: {[role]: hash}});
  for (const vector of vectors) write(vector.name, vector);
  const {problems} = loadSuite(dir);
  if (problems.length) throw new Error(problems.join('\n'));
}
