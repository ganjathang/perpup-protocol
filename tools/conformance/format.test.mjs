// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
// Validates every conformance fixture of the repository against the format, and proves that the validator rejects the
// mistakes that would make a fixture assert nothing. No Rust, no network.
import assert from 'node:assert/strict';
import {existsSync, readFileSync, readdirSync} from 'node:fs';
import {dirname, join} from 'node:path';
import {describe, it} from 'node:test';
import {fileURLToPath} from 'node:url';
import {FIXTURE_KEYS, RUNTIME_RESOURCE_ERRORS, RUNTIME_SYSVARS, base58Length, base64Length, loadSuite, validateFixture} from './format.mjs';

const ROOT = join(dirname(fileURLToPath(import.meta.url)), '..', '..');
const FIXTURES = join(ROOT, 'conformance', 'fixtures');
const suites = readdirSync(FIXTURES, {withFileTypes: true}).filter(e => e.isDirectory()).map(e => e.name);
const clone = o => JSON.parse(JSON.stringify(o));

describe('conformance fixtures of the repository', () => {
  it('there is at least one suite', () => assert.ok(suites.length > 0));
  for (const name of suites) {
    const {suite, fixtures, problems} = loadSuite(join(FIXTURES, name));
    it(`${name}: suite.json and every fixture are valid`, () => assert.deepEqual(problems, []));
    if (name === 'curve-first-1') it(`${name}: the suite has recorded and specification-derived fixtures and covers the refusals`, () => {
      const kinds = new Set(fixtures.map(f => f.fixture.kind));
      assert.deepEqual([...kinds].sort(), ['recorded', 'specification']);
      assert.ok(fixtures.filter(f => f.fixture.expect.status === 'failure').length >= fixtures.length / 3, 'unhappy paths are at least a third of the suite');
      assert.ok(fixtures.every(f => f.fixture.kind !== 'specification' || f.fixture.source?.specification), 'a specification fixture names its section');
    });
    it(`${name}: every role of suite.json has an executable file name and is used`, () => {
      const used = new Set(fixtures.flatMap(f => f.fixture.programs.map(p => p.role)));
      for (const role of Object.keys(suite.roles)) assert.ok(used.has(role), `role ${role} is used by no fixture`);
    });
  }
});

describe('validator rejects vacuous or malformed fixtures', () => {
  const {fixtures} = loadSuite(join(FIXTURES, 'curve-first-1'));
  const success = clone(fixtures.find(f => f.fixture.expect.status === 'success' && f.fixture.expect.unchanged.length > 0).fixture);
  const failure = clone(fixtures.find(f => f.fixture.expect.status === 'failure').fixture);
  const lookup = clone(fixtures.find(f => f.fixture.transaction.lookupTables?.length > 0).fixture);
  const spec = clone(fixtures.find(f => f.fixture.kind === 'specification' && f.fixture.expect.accounts.some(a => a.ignore)).fixture);

  const rejects = (label, mutate, needle, base = success) => it(label, () => {
    const f = clone(base);
    mutate(f);
    const problems = validateFixture(f);
    assert.ok(problems.some(p => p.includes(needle)), `expected a problem containing ${JSON.stringify(needle)}, got ${JSON.stringify(problems)}`);
  });

  it('accepts the unmodified examples', () => {
    for (const f of [success, failure, spec, lookup]) assert.deepEqual(validateFixture(f), []);
  });
  rejects('an account the transaction uses that is neither asserted nor unchanged', f => { f.expect.unchanged.pop(); }, 'neither in expect.accounts nor in expect.unchanged');
  rejects('a success that asserts no account', f => { f.expect.accounts = []; }, 'at least the fee payer');
  rejects('a failure without its error', f => { delete f.expect.error; }, 'needs expect.error', failure);
  rejects('a success with an error', f => { f.expect.error = {scope: 'transaction', type: 'X'}; }, 'must not have expect.error');
  rejects('a custom error without code', f => { f.expect.error = {scope: 'instruction', instructionIndex: 0, type: 'Custom'}; }, 'needs its code', failure);
  rejects('an unknown top-level field', f => { f.extra = 1; }, 'unknown field extra');
  rejects('an unknown expectation field', f => { f.expect.accounts[0].extra = 1; }, 'unknown field extra');
  rejects('a lamport count that is a JSON number', f => { f.expect.accounts[0].lamports = 5; }, 'lamports must be a decimal string');
  rejects('a lamport count above 2^64', f => { f.expect.accounts[0].lamports = '18446744073709551616'; }, 'lamports must be a decimal string');
  rejects('non-canonical base64', f => { f.accounts[0].data = f.accounts[0].data.replace(/=*$/, '') + 'A'; }, 'canonical base64');
  rejects('an address that is not 32 bytes', f => { f.transaction.feePayer = '1111'; }, 'not a base58 32-byte address');
  rejects('signers that differ from the metas', f => { f.transaction.signers.pop(); }, 'transaction.signers');
  rejects('an asserted account listed twice', f => { f.expect.accounts.push(clone(f.expect.accounts[0])); }, 'listed twice');
  rejects('an account that is both asserted and unchanged', f => { f.expect.unchanged.push(f.expect.accounts[0].address); }, 'asserted or listed twice');
  rejects('a program asserted as state', f => { f.expect.unchanged.push(f.programs[0].address); }, 'cannot be asserted as state');
  rejects('an existing expected account without data', f => { delete f.expect.accounts[0].data; }, 'needs lamports, owner, executable and data');
  rejects('a closed account with fields', f => { f.expect.accounts[0] = {...f.expect.accounts[0], exists: false}; }, 'exists is false but fields are present');
  rejects('an ignore range in a recorded fixture', f => { f.kind = 'recorded'; }, 'only a specification fixture', spec);
  rejects('an ignore range without a reason', f => { f.expect.accounts.find(a => a.ignore).ignore[0].reason = ' '; }, 'without a reason', spec);
  rejects('an ignore range outside the data', f => { f.expect.accounts.find(a => a.ignore).ignore[0].offset = 100000; }, 'outside the data', spec);
  rejects('a lookup table that lists other addresses than its account data', f => { const l = f.transaction.lookupTables[0]; l.addresses[0] = l.addresses[1]; }, 'does not list the addresses', lookup);
  rejects('a transaction that invokes no program under test', f => { f.transaction.instructions = f.transaction.instructions.filter(ix => !f.programs.some(p => p.address === ix.programId)); f.transaction.instructions.push({programId: f.runtime.assumedPrograms[0].address, accounts: [], data: ''}); }, 'invokes a program under test');
  rejects('a failure inside the runtime and not inside a program', f => { f.expect.error = {scope: 'transaction', type: 'AccountNotFound'}; }, 'invokes a program under test', failure);
  rejects('a failure at a precompile instruction', f => { f.transaction.instructions.unshift({programId: f.runtime.assumedPrograms[0].address, accounts: [], data: ''}); f.expect.error = {scope: 'instruction', instructionIndex: 0, type: 'Custom', code: 2}; }, 'invokes a program under test', failure);
  rejects('a failure the runtime raises from its resource limits', f => { f.expect.error = {...f.expect.error, type: 'ProgramFailedToComplete'}; delete f.expect.error.code; }, 'resource or set-up failure', failure);
  rejects('a code on an error that is not Custom', f => { f.expect.error = {...f.expect.error, type: 'InvalidAccountData', code: 5}; }, 'belongs to, and only to, a Custom error', failure);
  rejects('a feature set the runner does not provide', f => { f.runtime.featureSet = 'something-else'; }, 'featureSet');
  rejects('a wrong format tag', f => { f.format = 'perpup-conformance/2'; }, 'format must be');
  rejects('a recorded fixture without its reference hash', f => { delete f.programs[0].referenceSha256; }, 'referenceSha256');
  rejects('a transaction without instructions', f => { f.transaction.instructions = []; }, 'non-empty array');
  rejects('a legacy transaction with lookup tables', f => { f.transaction.version = 'legacy'; f.transaction.lookupTables = [{address: f.transaction.feePayer, addresses: []}]; }, 'cannot use lookup tables');
});

describe('upstream fixture provenance', () => {
  const suite = () => loadSuite(join(FIXTURES, 'upstream-core'));

  it('accepts provenance without executable hashes', () => {
    const {fixtures, problems} = suite();
    assert.deepEqual(problems, []);
    assert.equal(fixtures.length, 4);
    for (const {fixture} of fixtures) {
      assert.equal(fixture.kind, 'upstream');
      assert.ok(fixture.programs.every(p => !('referenceSha256' in p)));
    }
  });

  for (const [label, change, error] of [
    ['needs provenance', f => { delete f.source; }, 'source'],
    ['needs a full commit', f => { f.source.commit = '0123456'; }, 'source.commit'],
    ['needs a repository-relative generator', f => { f.source.generator = '../tool.py'; }, 'source.generator'],
    ['rejects unknown provenance properties', f => { f.source.extra = true; }, 'unknown field extra'],
    ['rejects an executable hash', f => { f.programs[0].referenceSha256 = 'a'.repeat(64); }, 'referenceSha256'],
  ]) {
    it(label, () => {
      const fixture = clone(suite().fixtures[0].fixture);
      change(fixture);
      assert.ok(validateFixture(fixture).some(p => p.includes(error)));
    });
  }
});

describe('encodings', () => {
  it('base58 lengths', () => {
    assert.equal(base58Length('11111111111111111111111111111111'), 32);
    assert.equal(base58Length('TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA'), 32);
    assert.equal(base58Length('0OIl'), null);
  });
  it('base64 canonical form', () => {
    assert.equal(base64Length(''), 0);
    assert.equal(base64Length('AQID'), 3);
    assert.equal(base64Length('AQI='), 2);
    assert.equal(base64Length('AQI'), null);
    assert.equal(base64Length('AQJ='), null);
  });
});

describe('the Rust runner and the Node validator agree on the runtime-provided accounts', () => {
  it('lists the same runtime resource errors', () => {
    const rust = readFileSync(join(ROOT, 'conformance', 'runner', 'src', 'fixture.rs'), 'utf8');
    const listed = [...rust.match(/RUNTIME_RESOURCE_ERRORS: &\[&str\] = &\[([\s\S]*?)\];/)[1].matchAll(/"([^"]+)"/g)].map(m => m[1]);
    assert.deepEqual(listed, RUNTIME_RESOURCE_ERRORS);
  });
  it('lists the same sysvars', () => {
    const rust = readFileSync(join(ROOT, 'conformance', 'runner', 'src', 'fixture.rs'), 'utf8');
    const listed = [...rust.match(/RUNTIME_SYSVARS: &\[&str\] = &\[([\s\S]*?)\];/)[1].matchAll(/"([^"]+)"/g)].map(m => m[1]);
    assert.deepEqual(listed, RUNTIME_SYSVARS);
  });
  it('the schema file documents exactly the fixture fields', () => {
    const path = join(ROOT, 'conformance', 'format', 'fixture.schema.json');
    assert.ok(existsSync(path));
    const schema = JSON.parse(readFileSync(path, 'utf8'));
    assert.deepEqual(Object.keys(schema.properties).sort(), [...FIXTURE_KEYS].sort());
  });
});
