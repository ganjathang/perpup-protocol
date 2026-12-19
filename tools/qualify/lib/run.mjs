// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
/**
 * Process and evidence helpers of the upstream qualification: run a command with its output going to a log file,
 * hash files, and keep one JSON record per step so a later run can skip a step whose evidence exists for the same
 * inputs.
 */
import {spawnSync} from 'node:child_process';
import {createHash} from 'node:crypto';
import {closeSync, existsSync, mkdirSync, openSync, readFileSync, readdirSync, statSync, writeFileSync} from 'node:fs';
import {dirname, join, relative, sep} from 'node:path';

export const sha256Hex = data => createHash('sha256').update(data).digest('hex');
export const fileSha256 = path => sha256Hex(readFileSync(path));

/** Stable JSON: object keys sorted, so equal inputs hash equally. */
export function canonicalJson(value) {
  if (Array.isArray(value)) return `[${value.map(canonicalJson).join(',')}]`;
  if (value !== null && typeof value === 'object') {
    return `{${Object.keys(value).sort().map(k => `${JSON.stringify(k)}:${canonicalJson(value[k])}`).join(',')}}`;
  }
  return JSON.stringify(value) ?? 'null';
}
export const inputKey = inputs => sha256Hex(canonicalJson(inputs));


/**
 * Runs `command` with `args`, output (both streams) appended to `log`. `env` is the complete environment of the child
 * (the process environment only when none is given), so a caller that removed a variable can rely on it staying removed. Returns `{code, signal, seconds, tail}`. A
 * command that cannot start, is killed by a signal or exits non-zero never counts as success: `ok` is true only for
 * a normal exit with status 0.
 */
export function run(command, args, {cwd, env, log, input} = {}) {
  mkdirSync(dirname(log), {recursive: true});
  const fd = openSync(log, 'a');
  const started = Date.now();
  const header = `\n$ ${command} ${args.join(' ')}\n`;
  writeFileSync(fd, header);
  let result;
  try {
    result = spawnSync(command, args, {cwd, env: env ?? process.env, stdio: [input === undefined ? 'ignore' : 'pipe', fd, fd], input, maxBuffer: 1 << 20});
  } finally {
    closeSync(fd);
  }
  const text = readFileSync(log, 'utf8');
  const tail = text.slice(Math.max(0, text.length - 4000));
  const error = result.error ? String(result.error.message) : null;
  return {ok: !error && result.signal === null && result.status === 0, code: result.status, signal: result.signal, error,
    seconds: Math.round((Date.now() - started) / 100) / 10, tail};
}

/** Output of `git` in `cwd`; throws with the command and stderr when git fails. */
export function git(cwd, ...args) {
  const r = spawnSync('git', args, {cwd, encoding: 'utf8', maxBuffer: 64 << 20});
  if (r.error || r.status !== 0) throw new Error(`git ${args.join(' ')} failed (${r.status ?? r.error?.message}): ${(r.stderr ?? '').trim()}`);
  return r.stdout.trim();
}

/** Every file below `dir` as sorted POSIX-relative paths. */
export function listFiles(dir, skip = new Set()) {
  const out = [];
  const walk = d => {
    for (const e of readdirSync(d, {withFileTypes: true})) {
      if (skip.has(e.name)) continue;
      const full = join(d, e.name);
      if (e.isDirectory()) walk(full);
      else if (e.isFile()) out.push(relative(dir, full).split(sep).join('/'));
    }
  };
  walk(dir);
  return out.sort();
}

/** `{path, sha256, bytes}` of a file, with `path` relative to `base`. Throws when the file is missing. */
export function evidenceOf(base, path) {
  const full = join(base, path);
  return {path, sha256: fileSha256(full), bytes: statSync(full).size};
}

/** Whether every recorded evidence file still exists with the recorded hash. */
export function evidenceIntact(base, evidence) {
  return Array.isArray(evidence) && evidence.length > 0 && evidence.every(e => {
    const full = join(base, e.path);
    return existsSync(full) && fileSha256(full) === e.sha256;
  });
}

/**
 * Step store: one `<id>.json` per step below `dir`. `reuse(id, key, base)` returns the stored record only when it
 * passed, was produced from the same input key and its evidence is intact. Anything else reruns the step.
 */
export function stepStore(dir, base) {
  mkdirSync(dir, {recursive: true});
  const file = id => join(dir, `${id}.json`);
  return {
    reuse(id, key) {
      try {
        const record = JSON.parse(readFileSync(file(id), 'utf8'));
        if (record.status === 'passed' && record.inputKey === key && evidenceIntact(base, record.evidence)) return record;
      } catch { /* no usable record */ }
      return null;
    },
    save(id, record) { writeFileSync(file(id), `${JSON.stringify(record, null, 2)}\n`); },
    load(id) { try { return JSON.parse(readFileSync(file(id), 'utf8')); } catch { return null; } },
  };
}
