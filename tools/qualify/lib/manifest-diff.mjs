// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
/**
 * Reads an upstream `lake-manifest.json` and `lean-toolchain` and compares two of them: the packages (name, URL,
 * revision), the toolchain, and the lean-svm revision, the compiler every program is built with.
 */

const HEX40 = /^[0-9a-f]{40}$/;
const cleanName = name => String(name).replace(/^«|»$/g, '');

/** `{toolchain, leanVersion, packages: [{name, url, rev, inputRev, subDir, inherited}]}` from the two file texts. */
export function readManifest(manifestText, toolchainText) {
  const manifest = JSON.parse(manifestText);
  if (!Array.isArray(manifest.packages)) throw new Error('lake-manifest.json has no packages array');
  const packages = manifest.packages.map(p => {
    if (p.type !== 'git' || !HEX40.test(p.rev ?? '')) throw new Error(`package ${p.name} is not pinned to an exact git revision`);
    return {name: cleanName(p.name), url: p.url, rev: p.rev, inputRev: p.inputRev ?? null, subDir: p.subDir ?? null, inherited: p.inherited === true};
  }).sort((a, b) => a.name.localeCompare(b.name));
  const toolchain = String(toolchainText).trim();
  const version = /^leanprover\/lean4:v(\d+\.\d+\.\d+)$/.exec(toolchain);
  if (!version) throw new Error(`lean-toolchain "${toolchain}" is not an exact leanprover/lean4:vX.Y.Z release`);
  return {toolchain, leanVersion: version[1], packages};
}

/**
 * What changed from `before` to `after`. `leanSvm` is the lean-svm package comparison (the compiler), `notes` the
 * human-readable list a reviewer reads first. Nothing here decides qualification; the build steps do.
 */
export function diffManifests(before, after) {
  const index = list => new Map(list.map(p => [p.name, p]));
  const a = index(before.packages);
  const b = index(after.packages);
  const added = [...b.keys()].filter(n => !a.has(n)).map(n => b.get(n));
  const removed = [...a.keys()].filter(n => !b.has(n)).map(n => a.get(n));
  const changed = [...b.keys()].filter(n => a.has(n) && (a.get(n).rev !== b.get(n).rev || a.get(n).url !== b.get(n).url))
    .map(n => ({name: n, before: {url: a.get(n).url, rev: a.get(n).rev}, after: {url: b.get(n).url, rev: b.get(n).rev}}));
  const toolchain = {before: before.toolchain, after: after.toolchain, changed: before.toolchain !== after.toolchain};
  const svmBefore = a.get('lean-svm') ?? null;
  const svmAfter = b.get('lean-svm') ?? null;
  const leanSvm = {before: svmBefore?.rev ?? null, after: svmAfter?.rev ?? null, changed: (svmBefore?.rev ?? null) !== (svmAfter?.rev ?? null)};
  const notes = [];
  if (toolchain.changed) notes.push(`Lean toolchain changed: ${toolchain.before} -> ${toolchain.after}`);
  if (leanSvm.changed) notes.push(`lean-svm (the compiler) changed: ${leanSvm.before} -> ${leanSvm.after}`);
  for (const p of added) notes.push(`new package ${p.name} at ${p.rev} (${p.url})`);
  for (const p of removed) notes.push(`package ${p.name} removed (was ${p.rev})`);
  for (const c of changed) if (c.name !== 'lean-svm') notes.push(`package ${c.name}: ${c.before.rev} -> ${c.after.rev}`);
  return {toolchain, leanSvm, packages: {added, removed, changed}, unchanged: notes.length === 0, notes};
}
