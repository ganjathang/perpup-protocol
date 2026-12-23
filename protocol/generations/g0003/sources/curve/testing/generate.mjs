// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//
// Writes the test identities of the Curve's harness suite: those of the Register suite, because the
// real Register runs in both, and the Curve's own.
// Usage: node testing/generate.mjs <rust out file>
import { writeFileSync } from 'node:fs';
import { pathToFileURL } from 'node:url';
import { renderRust } from '../../register/testing/generate.mjs';
import { draft } from '../generate.mjs';

export function render() {
  const { SOURCE_QUOTE_MINT, TREASURY_OWNER } = draft();
  const own = Object.entries({ SOURCE_QUOTE_MINT, TREASURY_OWNER }).map(([name, key]) => `pub const ${name}: [u8; 32] = [${Array.from(key).join(', ')}];`);
  return renderRust().replace('sources/register/testing/generate.mjs', 'sources/curve/testing/generate.mjs') + [...own, ''].join('\n');
}

if (import.meta.url === pathToFileURL(process.argv[1] ?? '').href) {
  const [out] = process.argv.slice(2);
  if (!out) throw new Error('usage: testing/generate.mjs <rust out file>');
  writeFileSync(out, render());
}
