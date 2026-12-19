// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
import {test} from 'node:test';
import assert from 'node:assert/strict';
import {readPins} from '../../protocol/read-pin.mjs';
import {generationOne, verifyCurrentPin, checkGenerationPin} from './g1-pins.mjs';

test('G1 builders consume a single qualified compiler and upstream pair', () => {
  verifyCurrentPin();
  const {released} = readPins();
  const next = generationOne();
  assert.equal(generationOne({next:{generation:'g0002'},released:{g0001:next}}),next);
  assert.throws(() => generationOne({next:{generation:'g0002'}}));
  const terms = {generation:'g0001', upstream:next};
  const candidate = {commit:next.percolatorLean, leanSvm:next.leanSvm};
  const record = {candidate, verdict:{qualified:true}};
  for (const k of ['percolatorLean','leanSvm']) {
    assert.throws(() => checkGenerationPin(next,{...terms,upstream:{...next,[k]:released.curveFirst1[k]}},record));
  }
  assert.throws(() => checkGenerationPin(next,terms,{candidate,verdict:{qualified:false}}));
  assert.throws(() => checkGenerationPin(next,terms,{...record,candidate:{...candidate,commit:'a'.repeat(40)}}));
});

import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {candidateHashes} from './g1-pins.mjs';
import {executableErrors} from './release-elf.mjs';

test('qualified G1 upstream bytes come from the candidate rows only', () => {
  const record = JSON.parse(readFileSync(new URL('../../'+generationOne().qualification, import.meta.url)));
  const hashes = verifyCurrentPin();
  for (const [role,name] of Object.entries({core:'core', adapter:'oracleAdapter', matcher:'matcher'})) {
    const row = record.executables.upstream.find(r => r.name === name);
    assert.equal(hashes[role],row.candidateSha256);
    for (const rows of [[row,row],[],[{...row,candidateSha256:null}]]) {
      const other = record.executables.upstream.filter(r => r.name !== name);
      assert.throws(() => candidateHashes({executables:{upstream:[...other,...rows]}}),new RegExp(role));
    }
  }
});

test('matching manifest and build digests cannot replace upstream qualification', () => {
  const terms = JSON.parse(readFileSync(new URL('../../protocol/generations/g0001/spec/terms.json',import.meta.url)));
  const elf = Buffer.alloc(64);
  elf.write('7f454c46','hex');
  elf.writeUInt16LE(247,18);
  const digest = createHash('sha256').update(elf).digest('hex');
  for (const role of ['core','adapter','matcher']) {
    const sha256 = {[role]:digest};
    const observed = {executables:{[role]:{programId:'test',elfBase64:elf.toString('base64')}}};
    const errors = executableErrors(terms,{sha256,identities:{[role.toUpperCase()+'_PROGRAM']:'test'}},
      {sha256,programs:{[role]:'test'}},observed);
    assert.deepEqual(errors.filter(e => e.startsWith(role+' ')),[role+' executable differs from the qualified G1 candidate']);
  }
});
