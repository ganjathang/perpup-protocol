// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
// Run with: node --test
import assert from 'node:assert/strict';
import { readdirSync, readFileSync } from 'node:fs';
import { test } from 'node:test';
import { FIXED, MEASURED, renderRust, SLOT_MS, slotsOf, TIMES } from './slots.mjs';

const read = (file) => readFileSync(new URL(file, import.meta.url), 'utf8');
const constant = ({ file, name }) => Number(read(file).match(new RegExp(`^abbrev ${name} : UInt\\d+ := (\\d+)$`, 'm'))?.[1]);

test('every program carries the slot counts of the table', () => {
  for (const [name, { seconds, in: places }] of Object.entries(TIMES)) for (const place of places) assert.equal(constant(place), slotsOf(seconds), `${name} in ${place.file}`);
  for (const [name, { slots, in: places }] of Object.entries(FIXED)) for (const place of places) assert.equal(constant(place), slots, `${name} in ${place.file}`);
});

test('no program has a slot count outside the table', () => {
  const known = [...Object.values(TIMES), ...Object.values(FIXED)].flatMap((t) => t.in).map(({ file, name }) => `${file} ${name}`).sort();
  const found = ['feed', 'curve', 'register', 'verifier', 'wrapper', 'policy'].flatMap((program) => {
    const dir = `${program}/PerpUpG0003/`;
    return readdirSync(new URL(dir, import.meta.url), { recursive: true }).filter((file) => file.endsWith('.lean'))
      .flatMap((file) => [...read(dir + file).matchAll(/^abbrev (\w*(?:SLOTS|SLOT_DISTANCE)) : UInt\d+ := \d+$/gm)].map(([, name]) => `${dir}${file} ${name}`));
  });
  assert.deepEqual(found.sort(), known);
});

test('the slot time is the fast end of Mainnet', () => {
  assert.ok(SLOT_MS >= MEASURED.mainnet.from && SLOT_MS < MEASURED.mainnet.mean && SLOT_MS < MEASURED.devnet.from);
});

test('the counts of the harness are current', () => {
  assert.equal(read('../harness/fixtures/slots.rs'), renderRust());
});
