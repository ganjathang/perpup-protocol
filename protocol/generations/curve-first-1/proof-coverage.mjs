// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
// Proof coverage of one curve-first-1 build: which Lean modules the build checked, and what it left out.
// It reads Lean import headers only (no Lean, no Lake) and the .olean files Lake wrote, so it can run after any
// build. Required, and a failure when missing:
//   - every Percolator.Verify.* module of the pinned checkout (only when --require-upstream);
//   - every LeanSVM.* module of the pinned lean-svm, except those in proof-coverage-exclusions.json
//     (only when --require-upstream);
//   - every proof file of this generation (always): any .lean file under proofs/, any *Proofs.lean, and any
//     .lean file that states a theorem or lemma, so a new proofs file fails the build until build.sh checks it,
//     except a file named, with its reason, under `generationProofFiles` in proof-coverage-exclusions.json: it is
//     reported as excluded (with the reason) when unchecked, never counted as checked unless it was compiled.
// "Checked" means: in the import closure of the modules Lake built in this run, with an .olean on disk.
//
// Usage: node proof-coverage.mjs --checkout <percolator-lean> --roots <module,...> --generation <dir>
//          --checked <generation-relative .lean path,...> [--lean-svm-main] [--require-upstream]
// Prints one JSON report on stdout; exit 1 when a required module or proof file is not covered.
// With --leaves it prints instead the LeanSVM modules outside the roots' closure and the exclusions, one per line.
import {existsSync, readdirSync, readFileSync, realpathSync} from 'node:fs';
import {join, relative, sep} from 'node:path';
import {fileURLToPath} from 'node:url';

export const EXCLUSIONS_FILE = new URL('./proof-coverage-exclusions.json', import.meta.url);
const IMPORT = /^(?:(?:public|meta|private)\s+)*import\s+(?:all\s+)?([A-Za-z_][A-Za-z0-9_.'«»]*)\s*$/;
const THEOREM = /^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*(?:theorem|lemma)\s/m;

// Removes nested /- -/ block comments and -- line comments outside string literals, as upstream
// scripts/check_orphans.py does, so that commented-out imports and theorems do not count.
export function stripComments(text) {
  let out = '';
  let depth = 0;
  let inString = false;
  for (let i = 0; i < text.length; i += 1) {
    const c = text[i];
    const next = text[i + 1];
    if (depth > 0) {
      if (c === '/' && next === '-') { depth += 1; i += 1; } else if (c === '-' && next === '/') { depth -= 1; i += 1; } else if (c === '\n') out += c;
    } else if (inString) {
      out += c;
      if (c === '\\' && i + 1 < text.length) { out += next; i += 1; } else if (c === '"') inString = false;
    } else if (c === '"') { inString = true; out += c; } else if (c === '/' && next === '-') { depth = 1; i += 1; } else if (c === '-' && next === '-') {
      while (i < text.length && text[i] !== '\n') i += 1;
      out += '\n';
    } else out += c;
  }
  return out;
}

export function parseImports(text) {
  return stripComments(text).split('\n').map(line => IMPORT.exec(line.trim())?.[1]).filter(Boolean);
}

export const statesTheorem = text => THEOREM.test(stripComments(text));

// A generation proof file, by convention or by content: anything in a proofs/ directory at any depth (for example
// sources/launch/proofs/), any *Proofs.lean, or any .lean file that states a theorem or lemma. `path` is
// generation-relative with forward slashes.
export const isProofFile = (path, text) =>
  /(^|\/)proofs\//.test(path) || /(^|\/)[^/]*Proofs\.lean$/.test(path) || statesTheorem(text);

// The checked list: the sources build.sh recorded as compiled (`--compiled <file>`, one generation-relative path per
// line, appended by each step right after its Lean compile succeeded). A `--checked` entry the record does not
// contain is an error, so a hand-written list is never trusted on its own.
export function checkedSources(compiledText, claimed) {
  const compiled = [...new Set(compiledText.split('\n').map(l => l.trim()).filter(Boolean))];
  const errors = claimed.filter(c => !compiled.includes(c)).map(c => `${c} is listed as checked but was not compiled`);
  return {checked: compiled, errors};
}

function walk(dir) {
  if (!existsSync(dir)) return [];
  return readdirSync(dir, {withFileTypes: true}).flatMap(entry => {
    const path = join(dir, entry.name);
    if (entry.isDirectory()) return entry.name.startsWith('.') ? [] : walk(path);
    return entry.name.endsWith('.lean') ? [path] : [];
  });
}

// Module name -> {file, imports} for `family.lean` and `family/**.lean` under `root`.
export function moduleFamily(root, family) {
  const files = [join(root, `${family}.lean`), ...walk(join(root, family))].filter(existsSync);
  return new Map(files.map(file => [
    relative(root, file).slice(0, -'.lean'.length).split(sep).join('.'),
    {file, imports: parseImports(readFileSync(file, 'utf8'))},
  ]));
}

export function closure(graph, roots) {
  const seen = new Set();
  const todo = [...roots];
  while (todo.length) {
    const name = todo.pop();
    if (seen.has(name) || !graph.has(name)) continue;
    seen.add(name);
    todo.push(...graph.get(name).imports);
  }
  return seen;
}

const builtArtifact = (lib, name) => existsSync(join(lib, ...name.split('.')) + '.olean');

// Pure core, separated from the file system for the tests.
export function coverage({graph, roots, built, requireUpstream, exclusions, generationProofFiles, checked,
  excludedProofFiles = {}}) {
  const reached = closure(graph, roots);
  const covered = name => reached.has(name) && built(name);
  const names = [...graph.keys()].sort();
  const verify = names.filter(n => n.startsWith('Percolator.Verify.'));
  const leanSvm = names.filter(n => n === 'LeanSVM' || n.startsWith('LeanSVM.'));
  const excluded = new Set(Object.keys(exclusions));
  const errors = [];
  for (const name of excluded) {
    if (!graph.has(name)) errors.push(`exclusion ${name} names no module at this pin; remove it`);
    else if (covered(name)) errors.push(`exclusion ${name} is covered by this build; remove it`);
  }
  const verifyMissing = verify.filter(n => !covered(n));
  const leanSvmMissing = leanSvm.filter(n => !excluded.has(n) && !covered(n));
  if (requireUpstream) {
    for (const n of verifyMissing) errors.push(`${n} is not checked by this build`);
    for (const n of leanSvmMissing) errors.push(`${n} is not checked by this build and not in the exclusion list`);
  }
  for (const f of Object.keys(excludedProofFiles)) {
    if (!generationProofFiles.includes(f)) errors.push(`proof file exclusion ${f} names no generation proof file; remove it`);
  }
  const unchecked = generationProofFiles.filter(f => !checked.includes(f));
  const proofFilesExcluded = unchecked.filter(f => f in excludedProofFiles);
  const proofFilesMissing = unchecked.filter(f => !(f in excludedProofFiles));
  for (const f of proofFilesMissing) errors.push(`generation proof file ${f} is not checked by build.sh`);
  return {
    complete: errors.length === 0 && requireUpstream,
    requireUpstream,
    percolator: {modules: names.filter(n => n === 'Percolator' || n.startsWith('Percolator.')).length,
      checked: names.filter(n => (n === 'Percolator' || n.startsWith('Percolator.')) && covered(n)).length},
    percolatorVerify: {modules: verify.length, checked: verify.length - verifyMissing.length},
    leanSvm: {modules: leanSvm.length, checked: leanSvm.filter(covered).length, excluded: [...excluded].sort()},
    generationProofFiles: {files: generationProofFiles, checked: generationProofFiles.length - unchecked.length,
      excluded: proofFilesExcluded.map(file => ({file, reason: excludedProofFiles[file]}))},
    errors,
  };
}

function argument(args, name) {
  const at = args.indexOf(name);
  return at === -1 ? undefined : args[at + 1];
}

const IS_MAIN = (() => { try { return Boolean(process.argv[1]) && realpathSync(process.argv[1]) === realpathSync(fileURLToPath(import.meta.url)); } catch { return false; } })();
if (IS_MAIN) {
  const args = process.argv.slice(2);
  const checkout = argument(args, '--checkout');
  const generation = argument(args, '--generation');
  const roots = (argument(args, '--roots') ?? '').split(',').filter(Boolean);
  const claimed = (argument(args, '--checked') ?? '').split(',').filter(Boolean);
  const compiledFile = argument(args, '--compiled');
  if (!checkout || !generation || roots.length === 0 || (!compiledFile && !args.includes('--leaves'))) {
    console.error('Usage: node proof-coverage.mjs --checkout <dir> --roots <m,...> --generation <dir> --compiled <file> [--checked <f,...>] [--require-upstream]');
    process.exit(2);
  }
  const leanSvmRoot = join(checkout, '.lake', 'packages', 'lean-svm');
  // `lake build lean-svm:lean-svm` builds the compiler executable, whose root Main imports these modules.
  if (args.includes('--lean-svm-main')) roots.push(...parseImports(readFileSync(join(leanSvmRoot, 'Main.lean'), 'utf8')));
  const graph = new Map([...moduleFamily(checkout, 'Percolator'), ...moduleFamily(leanSvmRoot, 'LeanSVM')]);
  const libs = [join(checkout, '.lake', 'build', 'lib', 'lean'), join(leanSvmRoot, '.lake', 'build', 'lib', 'lean')];
  const exclusionsFile = JSON.parse(readFileSync(EXCLUSIONS_FILE, 'utf8'));
  const exclusions = exclusionsFile.leanSvm;
  const excludedProofFiles = exclusionsFile.generationProofFiles ?? {};
  if (args.includes('--leaves')) {
    // The LeanSVM modules the roots do not reach (lean-svm's own `lake build` leaves them out too), minus the
    // documented exclusions: build.sh --verify-upstream builds these explicitly.
    const reached = closure(graph, roots);
    const leaves = [...graph.keys()].filter(n => (n === 'LeanSVM' || n.startsWith('LeanSVM.')) && !reached.has(n) && !(n in exclusions));
    process.stdout.write(leaves.sort().map(n => `${n}\n`).join(''));
    process.exit(0);
  }
  const generationProofFiles = walk(generation).map(f => [relative(generation, f).split(sep).join('/'), f])
    .filter(([path, f]) => isProofFile(path, readFileSync(f, 'utf8'))).map(([path]) => path).sort();
  const {checked, errors: recordErrors} = checkedSources(readFileSync(compiledFile, 'utf8'), claimed);
  const report = coverage({
    graph, roots, exclusions, generationProofFiles, checked, excludedProofFiles,
    built: name => libs.some(lib => builtArtifact(lib, name)),
    requireUpstream: args.includes('--require-upstream'),
  });
  report.errors.push(...recordErrors);
  if (recordErrors.length) report.complete = false;
  process.stdout.write(`${JSON.stringify(report)}\n`);
  for (const error of report.errors) console.error(`proof coverage: ${error}`);
  process.exit(report.errors.length ? 1 : 0);
}
