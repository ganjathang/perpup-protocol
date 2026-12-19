// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
// Prints one value from protocol/upstream-pins.json, addressed by a dotted path.
// Usage: node protocol/read-pin.mjs released.lines.localTestBaseline.percolatorLean
import { readFileSync, realpathSync } from 'node:fs';
import { fileURLToPath } from 'node:url';

const PINS_FILE = new URL('./upstream-pins.json', import.meta.url);

export function readPins() {
  return JSON.parse(readFileSync(PINS_FILE, 'utf8'));
}

export function pinAt(path, pins = readPins()) {
  let value = pins;
  for (const key of path.split('.')) {
    if (value === null || typeof value !== 'object' || !Object.hasOwn(value, key)) {
      throw new Error(`Unknown pin: ${path}`);
    }
    value = value[key];
  }
  if (typeof value !== 'string') throw new Error(`Pin is not a string: ${path}`);
  return value;
}

const IS_MAIN = (() => { try { return Boolean(process.argv[1]) && realpathSync(process.argv[1]) === realpathSync(fileURLToPath(import.meta.url)); } catch { return false; } })();
if (IS_MAIN) {
  try {
    const [path] = process.argv.slice(2);
    if (!path) throw new Error('Usage: read-pin.mjs <dotted.path>');
    process.stdout.write(`${pinAt(path)}\n`);
  } catch (error) {
    process.stderr.write(`${error.message}\n`);
    process.exit(1);
  }
}
