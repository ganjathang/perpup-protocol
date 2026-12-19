#!/usr/bin/env node
// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
/**
 * Writes the draft-profile manifest of curve-first-1: the frozen release input with every identity-bearing field
 * replaced by its draft placeholder (draftFrom in draft-manifest.fixture.mjs). build.sh compiles the draft profile
 * from it with labelled fixture addresses that have no private key, so the fixture rehearsal needs no PerpUp key.
 *
 * Usage: node rehearsal/draft-manifest.mjs --out <file>
 *   writes the manifest and prints the build command for it. A relative path works: build.sh makes
 *   CURVE_FIRST_GENERATION_JSON absolute before it changes directory.
 * Without --out the manifest is printed to standard output.
 */
import {readFileSync, realpathSync, writeFileSync} from 'node:fs';
import {resolve} from 'node:path';
import {fileURLToPath} from 'node:url';
import {draftFrom} from '../protocol/generations/curve-first-1/draft-manifest.fixture.mjs';

/** The draft manifest text. */
export function draftManifestText() {
  const live = JSON.parse(readFileSync(new URL('../protocol/generations/curve-first-1/generation.json', import.meta.url), 'utf8'));
  return `${JSON.stringify(draftFrom(live), null, 2)}\n`;
}

/** Where `file` is written (against `cwd`) and the shell command that builds the draft profile from it, with the path as given. */
export function draftBuild(file, cwd = process.cwd()) {
  const absolute = resolve(cwd, file);
  const quoted = `'${file.replace(/'/g, `'\\''`)}'`;
  return {absolute, env: {CURVE_FIRST_GENERATION_JSON: file},
    command: `CURVE_FIRST_GENERATION_JSON=${quoted} protocol/generations/curve-first-1/build.sh --profile draft`};
}

const IS_MAIN = (() => { try { return Boolean(process.argv[1]) && realpathSync(process.argv[1]) === realpathSync(fileURLToPath(import.meta.url)); } catch { return false; } })();
if (IS_MAIN) {
  const at = process.argv.indexOf('--out');
  if (at === -1) process.stdout.write(draftManifestText());
  else {
    const {absolute, command} = draftBuild(process.argv[at + 1]);
    writeFileSync(absolute, draftManifestText());
    console.log(`wrote ${absolute}\nbuild with:\n  ${command}`);
  }
}
