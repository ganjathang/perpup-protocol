// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
/**
 * Reference validator of the conformance fixture format (conformance/FORMAT.md). Plain Node.js, no dependencies, no
 * Rust needed. It checks the structure strictly (unknown fields are errors), the encodings, and the rules that make
 * an assertion impossible to satisfy vacuously: every account the transaction can touch is either asserted or
 * declared unchanged, a failure names its error, a success asserts at least the fee payer, and bytes left unasserted
 * are explicit, reasoned and allowed only in specification-derived fixtures.
 */
import {readdirSync, readFileSync} from 'node:fs';
import {join} from 'node:path';

export const FORMAT = 'perpup-conformance/1';
export const SUITE_FORMAT = 'perpup-conformance-suite/1';
/** Failures the runtime raises from resources and set-up, not from a rule of a program; mirrored in the Rust runner. */
export const RUNTIME_RESOURCE_ERRORS = [
  'ComputationalBudgetExceeded', 'ProgramFailedToComplete', 'ProgramFailedToCompile', 'ProgramEnvironmentSetupFailure', 'CallDepth',
  'MaxInstructionTraceLengthExceeded', 'MaxAccountsDataAllocationsExceeded', 'BuiltinProgramsMustConsumeComputeUnits', 'ReentrancyNotAllowed',
];
/** The runtime feature set the runner provides (LiteSVM's default); any other name is refused rather than ignored. */
export const SUPPORTED_FEATURE_SET = 'litesvm-0.18.2-mainnet';

/** Accounts the runner provides itself; they are neither state nor assertions. */
export const RUNTIME_SYSVARS = [
  'SysvarC1ock11111111111111111111111111111111',
  'SysvarRent111111111111111111111111111111111',
  'Sysvar1nstructions1111111111111111111111111',
  'SysvarEpochSchedu1e111111111111111111111111',
  'SysvarS1otHashes111111111111111111111111111',
  'SysvarStakeHistory1111111111111111111111111',
  'SysvarRecentB1ockHashes11111111111111111111',
  'SysvarEpochRewards1111111111111111111111111',
  'SysvarLastRestartS1ot1111111111111111111111',
  'SysvarS1otHistory11111111111111111111111111',
  'SysvarFees111111111111111111111111111111111',
];

const KEYS = {
  fixture: ['$spdx', 'format', 'name', 'description', 'kind', 'rule', 'tags', 'source', 'runtime', 'programs', 'accounts', 'transaction', 'expect'],
  upstreamSource: ['commit', 'generator', 'vector'],
  runtime: ['clock', 'rent', 'featureSet', 'assumedPrograms'],
  clock: ['slot', 'epochStartTimestamp', 'epoch', 'leaderScheduleEpoch', 'unixTimestamp'],
  rent: ['lamportsPerByte'],
  assumedProgram: ['address', 'name'],
  program: ['role', 'address', 'referenceSha256'],
  account: ['address', 'lamports', 'owner', 'executable', 'data'],
  transaction: ['version', 'feePayer', 'signers', 'instructions', 'lookupTables'],
  instruction: ['programId', 'accounts', 'data'],
  meta: ['pubkey', 'isSigner', 'isWritable'],
  lookupTable: ['address', 'addresses'],
  expect: ['status', 'error', 'accounts', 'unchanged', 'logMarkers'],
  error: ['scope', 'instructionIndex', 'type', 'code'],
  expected: ['address', 'exists', 'lamports', 'owner', 'executable', 'data', 'ignore'],
  ignore: ['offset', 'length', 'reason'],
  suite: ['$spdx', 'format', 'name', 'description', 'identitySet', 'roles', 'referenceSha256'],
};
export const FIXTURE_KEYS = KEYS.fixture;

const B58 = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz';
const U64_MAX = (1n << 64n) - 1n;

/** Length in bytes of a base58 string, or null when it contains a character outside the alphabet. */
export function base58Length(s) {
  let bytes = [0];
  for (const ch of s) {
    const v = B58.indexOf(ch);
    if (v < 0) return null;
    let carry = v;
    for (let i = 0; i < bytes.length; i++) {
      carry += bytes[i] * 58;
      bytes[i] = carry & 0xff;
      carry >>= 8;
    }
    while (carry > 0) { bytes.push(carry & 0xff); carry >>= 8; }
  }
  let leadingZeros = 0;
  for (const ch of s) { if (ch === '1') leadingZeros++; else break; }
  return leadingZeros + (bytes.length === 1 && bytes[0] === 0 ? 0 : bytes.length);
}

/** Base58 of a byte buffer. */
export function base58Encode(bytes) {
  const digits = [0];
  for (const byte of bytes) {
    let carry = byte;
    for (let i = 0; i < digits.length; i++) {
      carry += digits[i] << 8;
      digits[i] = carry % 58;
      carry = (carry / 58) | 0;
    }
    while (carry > 0) { digits.push(carry % 58); carry = (carry / 58) | 0; }
  }
  let out = '';
  for (const byte of bytes) { if (byte === 0) out += '1'; else break; }
  for (let i = digits.length - 1; i >= 0; i--) out += B58[digits[i]];
  return out.length > 0 && bytes.length > 0 && digits.length === 1 && digits[0] === 0 ? '1'.repeat(bytes.length) : out;
}

const isAddress = s => typeof s === 'string' && base58Length(s) === 32;
const isU64 = s => typeof s === 'string' && /^(0|[1-9][0-9]*)$/.test(s) && BigInt(s) <= U64_MAX;
const isI64 = s => typeof s === 'string' && /^-?(0|[1-9][0-9]*)$/.test(s) && BigInt(s) >= -(1n << 63n) && BigInt(s) < (1n << 63n);
const isHex32 = s => typeof s === 'string' && /^[0-9a-f]{64}$/.test(s);
const isObject = v => v !== null && typeof v === 'object' && !Array.isArray(v);
const isSourcePath = s => typeof s === 'string' && s.split('/').every(part => /^[a-zA-Z0-9_-][a-zA-Z0-9_.-]*$/.test(part));

/** Decoded length of canonical standard base64 (with padding), or null if it is not canonical. */
export function base64Length(s) {
  if (typeof s !== 'string' || s.length % 4 !== 0 || !/^[A-Za-z0-9+/]*={0,2}$/.test(s)) return null;
  const bytes = Buffer.from(s, 'base64');
  return bytes.toString('base64') === s ? bytes.length : null;
}

/** Every problem found in one parsed fixture; an empty array means valid. */
export function validateFixture(f) {
  const p = [];
  const fail = msg => p.push(msg);
  const exact = (obj, keys, where) => {
    if (!isObject(obj)) { fail(`${where} must be an object`); return false; }
    for (const k of Object.keys(obj)) if (!keys.includes(k)) fail(`${where}: unknown field ${k}`);
    return true;
  };
  const str = (v, where) => { if (typeof v !== 'string' || v === '') fail(`${where} must be a non-empty string`); };
  const addr = (v, where) => { if (!isAddress(v)) fail(`${where} is not a base58 32-byte address`); };
  const u64 = (v, where) => { if (!isU64(v)) fail(`${where} must be a decimal string below 2^64`); };

  if (!exact(f, KEYS.fixture, 'fixture')) return p;
  if (f.format !== FORMAT) fail(`format must be ${FORMAT}`);
  for (const k of ['name', 'description', 'rule']) str(f[k], k);
  if (!['recorded', 'specification', 'upstream'].includes(f.kind)) fail('kind must be recorded, specification or upstream');
  if (f.tags !== undefined && !(Array.isArray(f.tags) && f.tags.every(t => typeof t === 'string'))) fail('tags must be an array of strings');
  if (f.source !== undefined && !isObject(f.source)) fail('source must be an object');
  if (f.kind === 'upstream' && exact(f.source, KEYS.upstreamSource, 'source')) {
    if (typeof f.source.commit !== 'string' || !/^[0-9a-f]{40}$/.test(f.source.commit)) fail('source.commit must be a full lowercase Git commit hash');
    for (const key of ['generator', 'vector']) {
      if (!isSourcePath(f.source[key])) fail(`source.${key} must be a repository-relative path`);
    }
  }
  if (f.$spdx !== undefined && !(Array.isArray(f.$spdx) && f.$spdx.every(t => typeof t === 'string'))) fail('$spdx must be an array of strings');

  const rt = f.runtime;
  if (exact(rt, KEYS.runtime, 'runtime')) {
    if (exact(rt.clock, KEYS.clock, 'runtime.clock')) {
      for (const k of ['slot', 'epoch', 'leaderScheduleEpoch']) u64(rt.clock[k], `runtime.clock.${k}`);
      for (const k of ['epochStartTimestamp', 'unixTimestamp']) if (!isI64(rt.clock[k])) fail(`runtime.clock.${k} must be a decimal string of an i64`);
    }
    if (exact(rt.rent, KEYS.rent, 'runtime.rent')) u64(rt.rent.lamportsPerByte, 'runtime.rent.lamportsPerByte');
    if (rt.featureSet !== SUPPORTED_FEATURE_SET) fail(`runtime.featureSet must be ${SUPPORTED_FEATURE_SET}, the only feature set the runner provides`);
    if (!Array.isArray(rt.assumedPrograms)) fail('runtime.assumedPrograms must be an array');
    else rt.assumedPrograms.forEach((a, i) => { if (exact(a, KEYS.assumedProgram, `runtime.assumedPrograms[${i}]`)) { addr(a.address, `runtime.assumedPrograms[${i}].address`); str(a.name, `runtime.assumedPrograms[${i}].name`); } });
  }

  const exempt = new Set(RUNTIME_SYSVARS);
  if (!Array.isArray(f.programs) || f.programs.length === 0) fail('programs must be a non-empty array');
  else {
    f.programs.forEach((pr, i) => {
      if (!exact(pr, KEYS.program, `programs[${i}]`)) return;
      str(pr.role, `programs[${i}].role`);
      addr(pr.address, `programs[${i}].address`);
      if (f.kind === 'upstream' ? pr.referenceSha256 !== undefined : !isHex32(pr.referenceSha256)) {
        fail(`programs[${i}].referenceSha256 must be absent for upstream fixtures and 64 lowercase hex digits otherwise`);
      }
      exempt.add(pr.address);
    });
  }
  for (const a of rt?.assumedPrograms ?? []) if (isObject(a)) exempt.add(a.address);

  const pre = new Map();
  if (!Array.isArray(f.accounts)) fail('accounts must be an array');
  else {
    f.accounts.forEach((a, i) => {
      const w = `accounts[${i}]`;
      if (!exact(a, KEYS.account, w)) return;
      addr(a.address, `${w}.address`); u64(a.lamports, `${w}.lamports`); addr(a.owner, `${w}.owner`);
      if (typeof a.executable !== 'boolean') fail(`${w}.executable must be a boolean`);
      if (base64Length(a.data) === null) fail(`${w}.data must be canonical base64`);
      if (pre.has(a.address)) fail(`${w}: ${a.address} is listed twice`);
      if (exempt.has(a.address)) fail(`${w}: ${a.address} is provided by the runtime or is a program and cannot be state`);
      pre.set(a.address, a);
    });
  }

  const t = f.transaction;
  const touched = new Set();
  if (exact(t, KEYS.transaction, 'transaction')) {
    if (t.version !== 'legacy' && t.version !== 'v0') fail('transaction.version must be legacy or v0');
    addr(t.feePayer, 'transaction.feePayer');
    touched.add(t.feePayer);
    const signers = new Set([t.feePayer]);
    if (!Array.isArray(t.instructions) || t.instructions.length === 0) fail('transaction.instructions must be a non-empty array');
    else t.instructions.forEach((ix, i) => {
      const w = `transaction.instructions[${i}]`;
      if (!exact(ix, KEYS.instruction, w)) return;
      addr(ix.programId, `${w}.programId`);
      touched.add(ix.programId);
      if (base64Length(ix.data) === null) fail(`${w}.data must be canonical base64`);
      if (!Array.isArray(ix.accounts)) { fail(`${w}.accounts must be an array`); return; }
      ix.accounts.forEach((m, j) => {
        if (!exact(m, KEYS.meta, `${w}.accounts[${j}]`)) return;
        addr(m.pubkey, `${w}.accounts[${j}].pubkey`);
        if (typeof m.isSigner !== 'boolean' || typeof m.isWritable !== 'boolean') fail(`${w}.accounts[${j}] flags must be booleans`);
        touched.add(m.pubkey);
        if (m.isSigner) signers.add(m.pubkey);
      });
    });
    const declared = Array.isArray(t.signers) ? new Set(t.signers) : new Set();
    if (!Array.isArray(t.signers) || declared.size !== t.signers.length || declared.size !== signers.size || [...signers].some(s => !declared.has(s))) {
      fail('transaction.signers must be exactly the fee payer plus every account marked isSigner, without duplicates');
    }
    const tables = t.lookupTables ?? [];
    if (!Array.isArray(tables)) fail('transaction.lookupTables must be an array');
    else {
      if (t.version === 'legacy' && tables.length > 0) fail('a legacy transaction cannot use lookup tables');
      tables.forEach((l, i) => {
        if (!exact(l, KEYS.lookupTable, `transaction.lookupTables[${i}]`)) return;
        addr(l.address, `transaction.lookupTables[${i}].address`);
        touched.add(l.address);
        if (!Array.isArray(l.addresses) || !l.addresses.every(isAddress)) fail(`transaction.lookupTables[${i}].addresses must be an array of addresses`);
        else if (pre.has(l.address)) {
          const data = Buffer.from(pre.get(l.address).data, 'base64');
          const listed = [];
          for (let off = 56; off + 32 <= data.length; off += 32) listed.push(base58Encode(data.subarray(off, off + 32)));
          if (listed.length !== l.addresses.length || listed.some((a, k) => a !== l.addresses[k])) fail(`transaction.lookupTables[${i}] does not list the addresses its account data holds`);
        } else fail(`transaction.lookupTables[${i}]: the table account must be in accounts`);
      });
    }
  }

  const roleAddresses = new Set(Array.isArray(f.programs) ? f.programs.filter(isObject).map(pr => pr.address) : []);
  const instructionsList = Array.isArray(t?.instructions) ? t.instructions : [];
  if (!instructionsList.some(ix => isObject(ix) && roleAddresses.has(ix.programId))) fail('no instruction of the transaction invokes a program under test (a role)');
  const e = f.expect;
  const covered = new Set();
  if (exact(e, KEYS.expect, 'expect')) {
    if (e.status !== 'success' && e.status !== 'failure') fail('expect.status must be success or failure');
    if (e.status === 'failure') {
      if (!exact(e.error, KEYS.error, 'expect.error')) fail('a failure fixture needs expect.error');
      else {
        if (e.error.scope !== 'instruction' && e.error.scope !== 'transaction') fail('expect.error.scope must be instruction or transaction');
        str(e.error.type, 'expect.error.type');
        if (e.error.scope === 'instruction' && !Number.isInteger(e.error.instructionIndex)) fail('an instruction error needs instructionIndex');
        if (e.error.scope === 'instruction' && Number.isInteger(e.error.instructionIndex) && Array.isArray(t?.instructions) && e.error.instructionIndex >= t.instructions.length) fail('expect.error.instructionIndex is outside the transaction');
        if (e.error.code !== undefined && !Number.isInteger(e.error.code)) fail('expect.error.code must be an integer');
        if (e.error.type === 'Custom' && e.error.code === undefined) fail('a Custom error needs its code');
        if (RUNTIME_RESOURCE_ERRORS.includes(e.error.type)) fail(`${e.error.type} is a resource or set-up failure of the runtime, not a refusal by a program`);
        if (e.error.type !== 'Custom' && e.error.code !== undefined) fail('expect.error.code belongs to, and only to, a Custom error');
        const failing = e.error.scope === 'instruction' ? instructionsList[e.error.instructionIndex] : undefined;
        if (!failing || !roleAddresses.has(failing.programId)) fail('a failure must be an instruction error of an instruction that invokes a program under test: a refusal of the runtime itself (a transaction error, a precompile) passes for any candidate');
      }
    } else if (e.error !== undefined) fail('a success fixture must not have expect.error');
    if (!Array.isArray(e.accounts)) fail('expect.accounts must be an array');
    else {
      if (e.status === 'success' && e.accounts.length === 0) fail('a success fixture must assert at least the fee payer in expect.accounts');
      e.accounts.forEach((a, i) => {
        const w = `expect.accounts[${i}]`;
        if (!exact(a, KEYS.expected, w)) return;
        addr(a.address, `${w}.address`);
        if (covered.has(a.address)) fail(`${w}: ${a.address} is listed twice`);
        covered.add(a.address);
        if (typeof a.exists !== 'boolean') { fail(`${w}.exists must be a boolean`); return; }
        const fields = ['lamports', 'owner', 'executable', 'data'].filter(k => a[k] !== undefined);
        if (!a.exists) {
          if (fields.length > 0 || a.ignore !== undefined) fail(`${w}: exists is false but fields are present`);
          return;
        }
        if (fields.length !== 4) fail(`${w}: an existing account needs lamports, owner, executable and data`);
        if (a.lamports !== undefined) u64(a.lamports, `${w}.lamports`);
        if (a.owner !== undefined) addr(a.owner, `${w}.owner`);
        const len = base64Length(a.data);
        if (a.data !== undefined && len === null) fail(`${w}.data must be canonical base64`);
        if (a.ignore !== undefined) {
          if (f.kind !== 'specification') fail(`${w}: only a specification fixture may leave bytes unasserted`);
          if (!Array.isArray(a.ignore) || a.ignore.length === 0) fail(`${w}.ignore must be a non-empty array`);
          else {
            let end = 0;
            [...a.ignore].sort((x, y) => x.offset - y.offset).forEach(r => {
              if (!exact(r, KEYS.ignore, `${w}.ignore`)) return;
              if (!Number.isInteger(r.offset) || !Number.isInteger(r.length) || r.length <= 0 || r.offset < end || (len !== null && r.offset + r.length > len) || typeof r.reason !== 'string' || r.reason.trim() === '') {
                fail(`${w}.ignore at ${r.offset}: empty, overlapping, outside the data, or without a reason`);
              }
              end = r.offset + r.length;
            });
          }
        }
      });
    }
    if (!Array.isArray(e.unchanged)) fail('expect.unchanged must be an array');
    else e.unchanged.forEach((u, i) => {
      addr(u, `expect.unchanged[${i}]`);
      if (covered.has(u)) fail(`expect.unchanged[${i}]: ${u} is asserted or listed twice`);
      covered.add(u);
    });
    if (e.logMarkers !== undefined && !(Array.isArray(e.logMarkers) && e.logMarkers.every(m => typeof m === 'string' && m !== ''))) fail('expect.logMarkers must be an array of non-empty strings');
  }
  for (const a of touched) if (!exempt.has(a) && !covered.has(a)) fail(`account ${a} is used by the transaction but is neither in expect.accounts nor in expect.unchanged`);
  for (const c of covered) if (exempt.has(c)) fail(`${c} is provided by the runtime or is a program and cannot be asserted as state`);
  return p;
}

/** Reads `suite.json` and every fixture of a suite directory; returns `{suite, fixtures: [{file, fixture}], problems}`. */
export function loadSuite(dir) {
  const problems = [];
  let suite = null;
  try { suite = JSON.parse(readFileSync(join(dir, 'suite.json'), 'utf8')); } catch (e) { problems.push(`suite.json: ${e.message}`); }
  if (suite) {
    if (!isObject(suite)) problems.push('suite.json must be an object');
    else {
      for (const k of Object.keys(suite)) if (!KEYS.suite.includes(k)) problems.push(`suite.json: unknown field ${k}`);
      if (suite.format !== SUITE_FORMAT) problems.push(`suite.json: format must be ${SUITE_FORMAT}`);
      if (!isObject(suite.roles) || Object.keys(suite.roles).length === 0) problems.push('suite.json: roles must be a non-empty object role -> file');
      if (!isObject(suite.referenceSha256) || !Object.values(suite.referenceSha256).every(isHex32)) problems.push('suite.json: referenceSha256 must map each role to a sha-256');
      else if (isObject(suite.roles) && Object.keys(suite.referenceSha256).some(r => !Object.hasOwn(suite.roles, r))) problems.push('suite.json: referenceSha256 refers to an unknown role');
    }
  }
  const files = readdirSync(dir).filter(n => n.endsWith('.json') && n !== 'suite.json').sort();
  const fixtures = [];
  const names = new Set();
  for (const file of files) {
    let fixture;
    try { fixture = JSON.parse(readFileSync(join(dir, file), 'utf8')); } catch (e) { problems.push(`${file}: ${e.message}`); continue; }
    for (const m of validateFixture(fixture)) problems.push(`${file}: ${m}`);
    if (fixture.name !== file.slice(0, -'.json'.length)) problems.push(`${file}: name ${JSON.stringify(fixture.name)} does not match the file name`);
    if (names.has(fixture.name)) problems.push(`${file}: duplicate name`);
    names.add(fixture.name);
    for (const pr of Array.isArray(fixture.programs) ? fixture.programs : []) {
      if (suite?.roles && !Object.hasOwn(suite.roles, pr.role)) problems.push(`${file}: role ${pr.role} is not a role of the suite`);
      else if (suite?.referenceSha256 && suite.referenceSha256[pr.role] !== pr.referenceSha256) problems.push(`${file}: role ${pr.role} has another reference hash than suite.json`);
    }
    fixtures.push({file, fixture});
  }
  if (fixtures.length === 0) problems.push('the suite has no fixtures');
  return {suite, fixtures, problems};
}
