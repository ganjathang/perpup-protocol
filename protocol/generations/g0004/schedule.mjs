// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//
// Runs the jobs of build.sh, each after the jobs that build what it imports, several at a time.
// Usage: node schedule.mjs <plan> <folder for the job logs>
// The plan holds one job per line, tab-separated: the megabytes it needs and the seconds it takes, LEAN_PATH, its output files, its Lean source,
// further modules it needs, further files it reads, and the shell command. Files are separated by \x1f, modules by
// spaces; all but the command may be empty.
// Environment: PERPUP_JOBS and PERPUP_MEMORY_MB limit what runs at once. PERPUP_STAGE is the staging folder,
// PERPUP_LEAN_LIB the toolchain's library. With PERPUP_CACHE, the development mode, a job whose inputs have the hash of
// a stored result is not run.
import { spawn } from 'node:child_process';
import { createHash } from 'node:crypto';
import { closeSync, copyFileSync, existsSync, mkdirSync, openSync, readFileSync, renameSync, rmSync, writeFileSync } from 'node:fs';
import { availableParallelism, totalmem } from 'node:os';
import { dirname, join, relative } from 'node:path';

const [planFile, logs] = process.argv.slice(2);
const { PERPUP_STAGE: stage, PERPUP_LEAN_LIB: library, PERPUP_CACHE: cache, PERPUP_CACHE_SALT: salt = '' } = process.env;
const positive = (name, fallback) => {
  const value = Number(process.env[name] || fallback);
  if (!Number.isInteger(value) || value < 1) throw new Error(`${name} must be a positive whole number`);
  return value;
};

/** The modules that the head of a Lean file imports. */
function importsOf(source) {
  let code = source.replace(/--.*$/gm, '');
  for (let before = ''; before !== code;) [before, code] = [code, code.replace(/\/-(?:(?!\/-|-\/)[\s\S])*-\//g, ' ')];
  const modules = [];
  for (const line of code.split('\n')) {
    const found = line.match(/^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?(\S+)/);
    if (found) modules.push(found[1]);
    else if (!/^\s*(module|prelude)?\s*$/.test(line)) break;
  }
  return modules;
}

function readPlan() {
  return readFileSync(planFile, 'utf8').split('\n').filter(Boolean).map(line => {
    const [cost, leanPath, outputs, source, needs, inputs, command] = line.split('\t');
    const files = list => list.split('\x1f').filter(Boolean);
    const [megabytes, seconds = 0] = cost.split(' ').map(Number);
    const job = { megabytes, seconds, leanPath, outputs: files(outputs), source, inputs: files(inputs), command };
    job.name = job.outputs.length ? relative(stage, job.outputs[0]) : `check ${relative(stage, source)}`;
    job.imports = [...(source ? importsOf(readFileSync(source, 'utf8')) : []), ...needs.split(' ').filter(Boolean)];
    return job;
  });
}

/** Sets `after`, resolving each import along LEAN_PATH as Lean does, and returns the jobs in an order that runs. */
function order(jobs) {
  const builds = new Map(jobs.flatMap(job => job.outputs.map(output => [output, job])));
  for (const job of jobs) {
    job.after = new Set();
    for (const module of job.imports) {
      const olean = `${module.split('.').join('/')}.olean`;
      const found = [...job.leanPath.split(':'), library].map(folder => join(folder, olean)).find(file => builds.has(file) || existsSync(file));
      if (!found) throw new Error(`${job.name} imports ${module}, which no job builds and LEAN_PATH does not hold`);
      if (builds.has(found)) job.after.add(builds.get(found));
    }
  }
  const sorted = [];
  const seen = new Set();
  const visit = (job, above) => {
    if (above.includes(job)) throw new Error(`import cycle: ${[...above.slice(above.indexOf(job)), job].map(each => each.name).join(' -> ')}`);
    if (seen.has(job)) return;
    for (const earlier of job.after) visit(earlier, [...above, job]);
    seen.add(job);
    sorted.push(job);
  };
  for (const job of jobs) visit(job, []);
  // The longest chain of work that waits for a job, so that long chains start first.
  for (const job of sorted) job.waiting = 0;
  for (const job of [...sorted].reverse()) {
    job.priority = job.seconds + job.waiting;
    for (const earlier of job.after) earlier.waiting = Math.max(earlier.waiting, job.priority);
  }
  return sorted;
}

/** The hash of a job: its command, its source, the files it reads and the hashes of everything it imports. Modules that
    no job builds are pinned by the salt, which names the toolchain and the checkouts. */
function setKeys(sorted) {
  for (const job of sorted) {
    const hash = createHash('sha256');
    const add = part => hash.update(`${Buffer.byteLength(part)}:`).update(part);
    add(salt);
    add(job.command.replaceAll(stage, '$STAGE'));
    for (const file of [job.source, ...job.inputs].filter(Boolean)) add(readFileSync(file));
    for (const key of [...job.after].map(earlier => earlier.key).sort()) add(key);
    job.key = hash.digest('hex');
  }
}

const stored = job => join(cache, job.name.replace(/[^\w.-]+/g, '_'));

function restore(job) {
  const folder = stored(job);
  if (!existsSync(join(folder, 'key')) || readFileSync(join(folder, 'key'), 'utf8') !== job.key) return false;
  if (!job.outputs.every((_, index) => existsSync(join(folder, `${index}`)))) return false;
  job.outputs.forEach((output, index) => {
    mkdirSync(dirname(output), { recursive: true });
    copyFileSync(join(folder, `${index}`), output);
  });
  return true;
}

function store(job) {
  const folder = stored(job);
  mkdirSync(folder, { recursive: true });
  rmSync(join(folder, 'key'), { force: true });
  job.outputs.forEach((output, index) => copyFileSync(output, join(folder, `${index}`)));
  writeFileSync(join(folder, 'key.new'), job.key);
  renameSync(join(folder, 'key.new'), join(folder, 'key'));
}

async function main() {
  const slots = positive('PERPUP_JOBS', Math.max(1, Math.floor(availableParallelism() / 2)));
  const budget = positive('PERPUP_MEMORY_MB', Math.floor(totalmem() / 2 ** 21));
  const sorted = order(readPlan());
  if (cache) setKeys(sorted);
  mkdirSync(logs, { recursive: true });
  console.log(`${sorted.length} jobs, at most ${slots} at once in ${budget} MB`);

  const done = new Set();
  const running = new Map();
  const waiting = [...sorted].sort((a, b) => b.priority - a.priority);
  let failed = false;
  let skipped = 0;
  let finished = () => {};

  // Each job is its own process group, so that its compilers stop with it.
  const signal = name => {
    for (const child of running.values()) {
      try {
        process.kill(-child.pid, name);
      } catch {
        // It has ended.
      }
    }
  };
  const stop = () => {
    failed = true;
    signal('SIGTERM');
    setTimeout(() => signal('SIGKILL'), 5000).unref();
  };
  for (const name of ['SIGINT', 'SIGTERM', 'SIGHUP']) {
    process.on(name, () => {
      console.error(`stopped by ${name}`);
      stop();
    });
  }

  function start(job, number) {
    const log = join(logs, `${number}.log`);
    const file = openSync(log, 'w');
    const began = Date.now();
    const child = spawn(process.env.PERPUP_BASH || 'bash', ['-euo', 'pipefail', '-c', job.command], { detached: true, stdio: ['ignore', file, file] });
    closeSync(file);
    running.set(job, child);
    let ended = false;
    const end = result => {
      if (ended) return;
      ended = true;
      running.delete(job);
      const seconds = ((Date.now() - began) / 1000).toFixed(1);
      const output = () => `${job.command}\n${readFileSync(log, 'utf8')}`;
      if (failed) {
        console.log(`-- ${job.name}: stopped or ended after the failure`);
      } else if (result === 0) {
        process.stdout.write(`== ${job.name} (${seconds} s)\n${output()}`);
        if (cache) store(job);
        done.add(job);
      } else {
        process.stderr.write(`FAILED ${job.name} (${result}, ${seconds} s)\n${output()}`);
        stop();
      }
      finished();
    };
    child.on('error', error => end(error.message));
    child.on('exit', (code, name) => end(code ?? name));
  }

  let number = 0;
  while (!failed && done.size < sorted.length) {
    // Memory that a longer job waits for: the shorter ones after it do not take it, or it would never start.
    let held = 0;
    for (let index = 0; index < waiting.length && !failed;) {
      const job = waiting[index];
      const used = held + [...running.keys()].reduce((sum, each) => sum + each.megabytes, 0);
      if (![...job.after].every(earlier => done.has(earlier))) {
        index += 1;
      } else if (cache && restore(job)) {
        console.log(`== ${job.name}: unchanged, stored result`);
        skipped += 1;
        done.add(job);
        waiting.splice(index, 1);
        index = 0;
        held = 0;
      } else if (running.size < slots && (running.size === 0 || used + job.megabytes <= budget)) {
        waiting.splice(index, 1);
        start(job, number++);
      } else {
        if (running.size < slots && job.megabytes <= budget) held += job.megabytes;
        index += 1;
      }
    }
    if (running.size) await new Promise(resolve => (finished = resolve));
  }
  while (running.size) await new Promise(resolve => (finished = resolve));
  if (failed) process.exitCode = 1;
  else if (cache) console.log(`${skipped} of ${sorted.length} jobs taken from stored results`);
}

main().catch(error => {
  console.error(`error: ${error.message}`);
  process.exitCode = 1;
});
