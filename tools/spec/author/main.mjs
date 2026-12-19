#!/usr/bin/env node
// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
// Writes the spec/*.json files of g0001. Usage: node tools/spec/author/main.mjs [repository root]
import {writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {fileURLToPath} from 'node:url';
import {termsJson} from './terms.mjs';
import {accountsJson, pdasJson} from './accounts.mjs';
import {instructionsJson, errorsJson} from './instructions.mjs';
import {cpiJson} from './cpi.mjs';
import {guaranteesJson} from './guarantees.mjs';

const flat = v => v === null || typeof v !== 'object' || (Array.isArray(v) ? v.every(x => x === null || typeof x !== 'object') : Object.values(v).every(x => x === null || typeof x !== 'object'));
/** JSON with objects and arrays of primitives on one line when they fit. */
function fmt(v, indent = '') {
  if (v === null || typeof v !== 'object') return JSON.stringify(v);
  const inner = indent + '  ';
  if (Array.isArray(v)) {
    if (v.length === 0) return '[]';
    if (flat(v)) { const one = `[${v.map(x => JSON.stringify(x)).join(', ')}]`; if (one.length + indent.length <= 160) return one; }
    return `[\n${v.map(x => inner + fmt(x, inner)).join(',\n')}\n${indent}]`;
  }
  const keys = Object.keys(v);
  if (keys.length === 0) return '{}';
  if (flat(v)) { const one = `{${keys.map(k => `${JSON.stringify(k)}: ${JSON.stringify(v[k])}`).join(', ')}}`; if (one.length + indent.length <= 400) return one; }
  return `{\n${keys.map(k => `${inner}${JSON.stringify(k)}: ${fmt(v[k], inner)}`).join(',\n')}\n${indent}}`;
}

/** One invocation as a string: contract, the accounts passed in contract order, and its condition. */
const invocationKey = (x, k) => `${x.contract}(${Object.values(x.accounts).join(', ')})${x.bind ? ` with ${Object.entries(x.bind).map(([f, v]) => `${f} = ${v}`).join(', ')}` : ''}${[k.when, x.when].filter(Boolean).map(w => ` when ${w}`).join('')}`;
// usedBy of every CPI contract: the instructions whose checks name it, in instruction order.
for (const c of cpiJson.contracts) {
  c.usedBy = instructionsJson.instructions.filter(i => i.checks.some(k => (k.cpi ?? []).some(x => x.contract === c.id))).map(i => i.id);
  if (c.usedBy.length === 0) throw new Error(`CPI contract ${c.id} is used by no instruction`);
}
// The invocation sequence of every instruction, kept a second time in cpi.json with the accounts passed and the condition,
// so that a change of either record is detected.
cpiJson.invocationOrder = Object.fromEntries(instructionsJson.instructions
  .map(i => [i.id, i.checks.flatMap(k => (k.cpi ?? []).map(x => invocationKey(x, k)))])
  .filter(([, list]) => list.length));
const root = process.argv[2] ?? fileURLToPath(new URL('../../..', import.meta.url));
const out = join(root, 'protocol/generations/g0001/spec');
const files = {
  'terms.json': termsJson,
  'accounts.json': accountsJson,
  'pdas.json': pdasJson,
  'instructions.json': instructionsJson,
  'errors.json': errorsJson(instructionsJson.instructions),
  'cpi.json': cpiJson,
  'guarantees.json': guaranteesJson,
};
for (const [name, value] of Object.entries(files)) {
  const text = fmt(value) + '\n';
  JSON.parse(text);
  writeFileSync(join(out, name), text);
  console.log(name, text.length);
}
