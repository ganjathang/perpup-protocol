// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//
// Faulty Curves for the harness: each differs from the production source in the lines named here.
// Usage: node faults.mjs <name> <module dir>   patches a staged copy of the Curve's modules
import { readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { pathToFileURL } from 'node:url';

export const FAULTS = {
  // The last sale does not restore the opening price path.
  lastsale: [['Trade', '  if shares == outstanding then startCurve c\n', '']],
};

export function patch(name, read) {
  const changed = {};
  for (const [module, from, to] of FAULTS[name]) {
    const text = changed[module] ?? read(module);
    if (text.split(from).length !== 2) throw new Error(`fault ${name}: the line occurs ${text.split(from).length - 1} times in ${module}`);
    changed[module] = text.replace(from, () => to);
  }
  return changed;
}

if (import.meta.url === pathToFileURL(process.argv[1] ?? '').href) {
  const [name, folder] = process.argv.slice(2);
  for (const [module, text] of Object.entries(patch(name, (m) => readFileSync(join(folder, `${m}.lean`), 'utf8')))) writeFileSync(join(folder, `${module}.lean`), text);
}
