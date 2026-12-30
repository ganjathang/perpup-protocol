// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//
// The client of one build: the client's modules and what they import, under the paths that they have in the repository,
// with `price-cluster.mjs` written for the build's cluster.
// Usage: node deliver.mjs <cluster> <out directory>     the directory is replaced as a whole
//        node deliver.mjs --check <cluster>            judges the cluster and the imports and writes nothing
import {copyFileSync, existsSync, mkdirSync, readFileSync, readdirSync, rmSync, writeFileSync} from 'node:fs';
import {dirname, join, relative, resolve} from 'node:path';
import {fileURLToPath, pathToFileURL} from 'node:url';
import {clientConstants} from './cluster.mjs';

const ROOT = fileURLToPath(new URL('../../../../', import.meta.url));
const CLIENT = 'protocol/generations/g0004/client';
/** Where the client's own entry module lies under a delivered directory. */
export const DELIVERED_CLIENT = CLIENT;
const CONSTANTS = `${CLIENT}/instructions/price-cluster.mjs`;
const NOT_DELIVERED = /(\.test|-vectors|-cases|-fixtures)\.mjs$/;
/** Every literal by which a module names another file. */
const NAMED = [/\bfrom\s+'(\.{1,2}\/[^']+)'/g, /\bimport\(\s*'(\.{1,2}\/[^']+)'\s*\)/g,
  /\bnew URL\(\s*'([^':]+)',\s*import\.meta\.url\)/g];

/** The files of the client, relative to the repository's root. */
export function clientFiles() {
  const entries = ['', 'instructions'].flatMap(folder => readdirSync(join(ROOT, CLIENT, folder))
    .filter(name => name.endsWith('.mjs') && !NOT_DELIVERED.test(name)).map(name => join(CLIENT, folder, name)));
  const found = new Set();
  const see = file => {
    if (found.has(file)) return;
    found.add(file);
    if (!file.endsWith('.mjs')) return;
    const text = readFileSync(join(ROOT, file), 'utf8');
    for (const pattern of NAMED) {
      for (const [, named] of text.matchAll(pattern)) {
        const at = relative(ROOT, resolve(ROOT, dirname(file), named));
        if (at.startsWith('..') || !existsSync(join(ROOT, at))) throw new Error(`${file} names ${named}, which is no file of the repository`);
        see(at);
      }
    }
  };
  entries.forEach(see);
  return [...found].sort();
}

export function deliver(cluster, out) {
  // judged before anything is written
  const constants = clientConstants(cluster);
  const files = clientFiles();
  rmSync(out, {recursive: true, force: true});
  for (const file of files) {
    mkdirSync(dirname(join(out, file)), {recursive: true});
    if (file === CONSTANTS) writeFileSync(join(out, file), constants);
    else copyFileSync(join(ROOT, file), join(out, file));
  }
  return files;
}

if (import.meta.url === pathToFileURL(process.argv[1] ?? '').href) {
  const [first, second] = process.argv.slice(2);
  if (!first || !second) throw new Error('usage: deliver.mjs <cluster> <out directory> | deliver.mjs --check <cluster>');
  if (first === '--check') {
    clientConstants(second);
    clientFiles();
  } else console.log(`${deliver(first, second).length} files of the ${first} client`);
}
