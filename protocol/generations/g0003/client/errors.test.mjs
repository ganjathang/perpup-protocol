// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

import assert from 'node:assert/strict';
import test from 'node:test';
import {graduationComputeLimit, MAX_TRIED_BUMPS} from './compute.mjs';
import {ERRORS, describeCode, explainFailure} from './errors.mjs';
import {isTransactionError} from './solana-errors.mjs';
import {errorCodes, loadSuite, solanaErrors} from './fixtures/load.mjs';

// These codes stay unassigned.
const RETIRED = [1183, 1184, 1185, 1186, 1187, 1188, 1195, 1196];

test('the table holds exactly the codes of the program sources', () => {
  for (const [program, codes] of Object.entries(errorCodes().codes)) assert.deepEqual(Object.keys(ERRORS[program]).map(Number), codes, program);
});

test('a code belongs to one program', () => {
  const all = Object.values(ERRORS).flatMap(Object.keys);
  assert.equal(new Set(all).size, all.length);
  assert.equal(describeCode(1361).program, 'Verifier');
  assert.equal(describeCode(17), null);
  for (const code of RETIRED) assert.equal(describeCode(code), null, code);
  assert.match(describeCode(1128).text, /accepted/);
  for (const code of [1365, 1383]) assert.match(describeCode(code).text, /[Ss]igned/);
});

test('recorded refusals of the real programs are explained with program and code', () => {
  const refused = loadSuite('graduation').vectors.filter(v => v.error);
  assert.ok(refused.length >= 70);
  for (const {name, error} of refused) {
    const [, program, instruction, code] = /^(\w+) InstructionError\((\d), Custom\((\d+)\)\)$/.exec(error);
    const explained = explainFailure({err: {InstructionError: [Number(instruction), {Custom: Number(code)}]}, logs: ['Program Abc failed: custom program error']}, {Abc: program});
    assert.deepEqual([explained.program, explained.code, explained.instruction], [program, Number(code), Number(instruction)], name);
  }
});

test('runtime errors and an exhausted compute limit are told apart', () => {
  assert.equal(explainFailure({err: null}), null);
  assert.match(explainFailure({err: {InstructionError: [0, 'MissingRequiredSignature']}}).text, /MissingRequiredSignature/);
  assert.match(explainFailure({err: {InstructionError: [3, 'ProgramFailedToComplete']}, logs: ['Program X failed: exceeded CUs meter at BPF instruction']}).text, /compute limit/);
  assert.match(explainFailure({err: 'BlockhashNotFound'}).text, /BlockhashNotFound/);
});

test('the graduation limit is that of section 10.5 and stops at 858 tries', () => {
  const {inputs, computeUnits} = loadSuite('graduation').find('graduation');
  assert.equal(inputs.triedBumps, 22);
  assert.equal(computeUnits, 133_907); // measured; the limit does not depend on it
  assert.equal(graduationComputeLimit(22), 144_574);
  assert.equal(graduationComputeLimit(MAX_TRIED_BUMPS), 1_398_574);
  assert.throws(() => graduationComputeLimit(MAX_TRIED_BUMPS + 1), /859 tried bumps/);
});

test('the transaction errors are those of the pinned Solana crates, by name and by what they carry', () => {
  const {TransactionError, InstructionError} = solanaErrors();
  assert.deepEqual([TransactionError.crate, TransactionError.version, InstructionError.crate, InstructionError.version], ['solana-transaction-error', '3.4.0', 'solana-instruction-error', '2.5.0']);
  const example = {'(u8)': 3, '(u32)': 6000, '(u8, InstructionError)': [1, 'MissingAccount'], '{ account_index: u8, }': {account_index: 2}};
  const inInstruction = err => ({InstructionError: [0, err]});
  for (const [{variants}, place] of [[TransactionError, err => err], [InstructionError, inInstruction]]) {
    for (const [name, data] of Object.entries(variants)) {
      const [right, wrong] = data === null ? [name, {[name]: 1}] : [{[name]: example[data]}, name];
      assert.equal(isTransactionError(place(right)), true, name);
      assert.equal(isTransactionError(place(wrong)), false, name);
      assert.equal(isTransactionError(place(`${name}X`)), false, name);
    }
  }
  for (const name of Object.keys(InstructionError.variants)) assert.equal(isTransactionError(name), Object.hasOwn(TransactionError.variants, name) && TransactionError.variants[name] === null, name);
});
