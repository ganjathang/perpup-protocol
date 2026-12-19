// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import test from 'node:test';
import { fileURLToPath } from 'node:url';

const generator = fileURLToPath(new URL('generate.mjs', import.meta.url));
const build = {
  cluster: 'devnet',
  genesisHash: 'EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG',
  quoteMint: '4zMMC9srt5Ri5X14GAgXhaHii3GnPAEERYPJgZJDncDU',
  identities: {
    CORE_PROGRAM: '11111111111111111111111111111112',
    FEED_PROGRAM: '11111111111111111111111111111113',
    MATCHER_PROGRAM: '11111111111111111111111111111114',
    ADAPTER_PROGRAM: '11111111111111111111111111111115',
    DEX: '11111111111111111111111111111116',
    TREASURY_OWNER: '11111111111111111111111111111117',
  },
};

function run(input, check) {
  const temp = mkdtempSync(join(tmpdir(), 'g0001-launch-test-'));
  try {
    const file = join(temp, 'input.json');
    writeFileSync(file, JSON.stringify(input));
    const result = spawnSync(process.execPath, [generator, temp, file], { encoding: 'utf8' });
    check(result, (name) => readFileSync(join(temp, name), 'utf8'));
  } finally {
    rmSync(temp, { recursive: true, force: true });
  }
}

test('Launch identity words preserve the public key byte order', () => {
  run(build, (result, generated) => {
    assert.equal(result.status, 0, result.stderr);
    const terms = generated('Terms.lean');
    assert.match(terms, /CORE_PROGRAM_0 : UInt64 := 0x0\n/);
    assert.match(terms, /CORE_PROGRAM_3 : UInt64 := 0x100000000000000\n/);
    assert.match(generated('Accounts.lean'), /def collect17 /);
  });
});

test('rejects Mainnet profile and real collateral', () => {
  run({
    ...build,
    cluster: 'mainnet-beta',
    genesisHash: '5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d',
    quoteMint: 'EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v',
  }, (result) => {
    assert.notEqual(result.status, 0);
    assert.match(result.stderr, /real collateral is not permitted/);
  });
});

test('all frozen Launch forms reach the matching exact-size collector', () => {
  const definition = JSON.parse(readFileSync(new URL('../../spec/instructions.json', import.meta.url), 'utf8'));
  const launch = readFileSync(new URL('Launch.lean', import.meta.url), 'utf8');
  for (const instruction of definition.instructions.filter((ix) => ix.id.startsWith('launch.'))) {
    const name = instruction.id.split('.')[1];
    const run = 'run' + name[0].toUpperCase() + name.slice(1);
    assert.equal(instruction.forms.length, 1, instruction.id);
    const { accounts, dataLength } = instruction.forms[0];
    const wrapper = launch.match(new RegExp('private def ' + run + ' [\\s\\S]*?(?=\\n\\n)'));
    assert.ok(wrapper, instruction.id);
    assert.ok(wrapper[0].includes('n == ' + accounts + ' && len == ' + dataLength), instruction.id);
    assert.ok(wrapper[0].includes('collect' + accounts + ' a0 arr'), instruction.id);
    assert.ok(launch.includes('op == ' + instruction.opcode + ' then ' + run + ' '), instruction.id);
  }
});

test('explicit release mode refuses rehearsal addresses and draft FEED before generation', () => {
  const {upstream} = JSON.parse(readFileSync(new URL('../../spec/terms.json', import.meta.url)));
  run({...build, upstream, feedProfile:'release'}, result => {
    assert.notEqual(result.status, 0);
    assert.match(result.stderr, /explicit release profiles/);
  });
  run({...build, upstream, profile:'release', feedProfile:'draft'}, result => {
    assert.notEqual(result.status, 0);
    assert.match(result.stderr, /explicit release profiles/);
    assert.match(result.stderr, /CORE_PROGRAM needs a distinct non-placeholder release key/);
  });
});
