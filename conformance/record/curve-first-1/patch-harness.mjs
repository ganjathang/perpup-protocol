// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
// Patches the copied LiteSVM harness so that transactions go through the recorder and keypairs are deterministic.
// Usage: node patch-harness.mjs <runner-src-dir> <runner-manifest> <conformance-runner-crate-dir>
import {readFileSync, writeFileSync, readdirSync} from 'node:fs';
import {join} from 'node:path';

const [srcDir, manifest, crateDir] = process.argv.slice(2);
if (!srcDir || !manifest || !crateDir) throw new Error('usage: patch-harness.mjs SRC_DIR MANIFEST CRATE_DIR');

const HELPERS_END_LINE = 560; // the send_* helpers of the upstream harness sit in the first 560 lines of main.rs
let replaced = 0;
const count = (text, re) => (text.match(re) ?? []).length;

const mainPath = join(srcDir, 'main.rs');
let main = readFileSync(mainPath, 'utf8').split('\n');
const head = main.slice(0, HELPERS_END_LINE).join('\n');
const patchedHead = head.replace(/\bsvm\.send_transaction\(/g, 'crate::conformance_hook::send(svm, ');
replaced += count(head, /\bsvm\.send_transaction\(/g);
main = [patchedHead, ...main.slice(HELPERS_END_LINE)].join('\n');
main = main.replace(/\bKeypair::new\(\)/g, 'crate::conformance_hook::keypair()').replace(/^mod boring_tests;$/m, 'mod boring_tests;\nmod conformance_hook;');
if (!main.includes('mod conformance_hook;')) throw new Error('main.rs: no `mod boring_tests;` line to extend');
writeFileSync(mainPath, main);

const harnessPath = join(srcDir, 'boring_tests.rs');
writeFileSync(harnessPath, readFileSync(harnessPath, 'utf8').replace(/\bKeypair::new\(\)/g, 'crate::conformance_hook::keypair()'));

for (const f of readdirSync(srcDir).filter(n => /^perpup_.*_tests\.rs$/.test(n))) {
  const p = join(srcDir, f);
  let t = readFileSync(p, 'utf8');
  replaced += count(t, /([A-Za-z_][A-Za-z_.]*\.svm)\.send_transaction\(/g);
  t = t.replace(/([A-Za-z_][A-Za-z_.]*\.svm)\.send_transaction\(/g, 'crate::conformance_hook::send(&mut $1, ').replace(/\bKeypair::new\(\)/g, 'crate::conformance_hook::keypair()');
  writeFileSync(p, t);
}
if (replaced < 8) throw new Error(`expected at least 8 send_transaction call sites, patched ${replaced}`);

let toml = readFileSync(manifest, 'utf8');
toml = `${toml.trimEnd()}\nperpup-conformance-runner = { path = ${JSON.stringify(crateDir)} }\n`;
writeFileSync(manifest, toml);
console.log(`patched ${replaced} send sites`);
