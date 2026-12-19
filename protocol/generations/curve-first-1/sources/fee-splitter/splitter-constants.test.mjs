// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
// node --test protocol/generations/curve-first-1/sources/fee-splitter/splitter-constants.test.mjs
import {test} from 'node:test';
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {mkdtempSync, readFileSync, readdirSync, rmSync, writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {configModule, decodeBase58} from './splitter-constants.mjs';

const here = new URL('.', import.meta.url).pathname;
const buildScript = new URL('../../build.sh', import.meta.url).pathname;
const manifestPath = new URL('../../generation.json', import.meta.url).pathname;
const leanSource = readFileSync(join(here, 'FeeSplitter.lean'), 'utf8');
const manifest = () => JSON.parse(readFileSync(manifestPath, 'utf8'));
const withSplit = mutate => { const m = manifest(); mutate(m.terms.fees.tradeFeeSplit, m); return m; };

for (const [key, name] of [['treasuryOwner', 'TREASURY_OWNER'], ['vaultProgram', 'VAULT_PROGRAM']]) {
  test(`the manifest's ${key} becomes four little-endian words`, () => {
    const bytes = decodeBase58(manifest().terms.fees.tradeFeeSplit[key]);
    assert.equal(bytes.length, 32);
    const module = configModule(manifest(), leanSource);
    const words = [...module.matchAll(new RegExp(`${name}_W(\\d) : UInt64 := 0x([0-9a-f]{16})`, 'g'))];
    assert.equal(words.length, 4);
    for (const [, index, hex] of words) {
      assert.equal(BigInt(`0x${hex}`), Buffer.from(bytes.slice(Number(index) * 8, Number(index) * 8 + 8)).readBigUInt64LE(0));
    }
  });
}

test('the system program address decodes to 32 zero bytes', () => {
  assert.deepEqual(decodeBase58('11111111111111111111111111111111'), new Uint8Array(32));
});

for (const [name, mutate, message] of [
  ['a missing split', (_, m) => { delete m.terms.fees.tradeFeeSplit; }, /tradeFeeSplit is missing/],
  ['a missing treasury owner', s => { delete s.treasuryOwner; }, /treasuryOwner is missing/],
  ['an empty treasury owner', s => { s.treasuryOwner = ''; }, /treasuryOwner is missing/],
  ['a non-base58 treasury owner', s => { s.treasuryOwner = 'PLACEHOLDER-0'; }, /invalid base58 character/],
  ['a short treasury owner', s => { s.treasuryOwner = '1111'; }, /decodes to 4 bytes/],
  ['the zero key as treasury owner', s => { s.treasuryOwner = '11111111111111111111111111111111'; }, /treasuryOwner is the zero key/],
  ['a missing Vault program', s => { delete s.vaultProgram; }, /vaultProgram is missing/],
  ['the zero key as Vault program', s => { s.vaultProgram = '11111111111111111111111111111111'; }, /vaultProgram is the zero key/],
  ['a treasury share that differs from the program', s => { s.treasuryBps = 1000; }, /treasuryBps is 1000/],
  ['an LP share that differs from the program', s => { s.lpBps = 9000; }, /lpBps is 9000/],
]) {
  test(`the constants refuse ${name}`, () => {
    assert.throws(() => configModule(withSplit(mutate), leanSource), message);
  });
}

for (const [key, mutate] of [['treasuryOwner', s => { delete s.treasuryOwner; }], ['vaultProgram', s => { delete s.vaultProgram; }]]) {
  test(`build.sh stops before fetching anything when ${key} is missing`, () => {
    const dir = mkdtempSync(join(tmpdir(), 'fee-splitter-'));
    try {
      const broken = join(dir, 'generation.json');
      writeFileSync(broken, JSON.stringify(withSplit(mutate)));
      const run = spawnSync('bash', [buildScript], {
        env: {...process.env, CURVE_FIRST_GENERATION_JSON: broken, CURVE_FIRST_WORK_DIR: join(dir, 'work')},
        encoding: 'utf8',
      });
      assert.notEqual(run.status, 0);
      assert.match(run.stderr, new RegExp(`Fee splitter constants: \\$\\.terms\\.fees\\.tradeFeeSplit\\.${key} is missing`));
      assert.deepEqual(readdirSync(dir), ['generation.json'], 'build.sh created the work directory');
    } finally {
      rmSync(dir, {recursive: true, force: true});
    }
  });
}
