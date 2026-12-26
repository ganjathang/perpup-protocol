// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//
// Runs the jobs of build.sh, each after the jobs that build what it imports, several at a time.
// Usage: node schedule.mjs <plan> <folder for the job logs>
// The plan holds one job per line, tab-separated: the megabytes it needs and the seconds it takes, LEAN_PATH, its output files, its Lean source,
// further modules it needs, further files it reads, and the shell command. Files are separated by \x1f, modules by
// spaces; all but the command may be empty.
// Imports are what `lean --deps-json` reads from a source. A job is done when it ends without an error and every one of
// its output files holds something.
// Environment: PERPUP_JOBS and PERPUP_MEMORY_MB limit what runs at once. PERPUP_STAGE is the staging folder,
// PERPUP_LEAN_LIB the toolchain's library, PERPUP_LEAN the `lean` to ask (tests use a stub). With PERPUP_CACHE, the
// development mode, a job whose inputs have the hash of a stored result is not run.
import { spawn, spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { closeSync, copyFileSync, existsSync, mkdirSync, mkdtempSync, openSync, readFileSync, renameSync, rmSync, statSync } from 'node:fs';
import { availableParallelism, constants, totalmem } from 'node:os';
import { dirname, join, relative } from 'node:path';
import { setTimeout as sleep } from 'node:timers/promises';

const [planFile, logs] = process.argv.slice(2);
const { PERPUP_STAGE: stage, PERPUP_LEAN_LIB: library, PERPUP_CACHE: cache, PERPUP_CACHE_SALT: salt = '' } = process.env;
const positive = (name, fallback) => {
  const value = Number(process.env[name] || fallback);
  if (!Number.isInteger(value) || value < 1) throw new Error(`${name} must be a positive whole number`);
  return value;
};

/** The modules that each file imports, as Lean itself reads its head. A head that Lean refuses is refused here. */
function importsOf(files) {
  if (!files.length) return new Map();
  const asked = spawnSync(process.env.PERPUP_LEAN || 'lean', ['--deps-json', ...files], { encoding: 'utf8', maxBuffer: 1 << 26 });
  if (asked.status !== 0) throw new Error(`lean --deps-json failed: ${asked.error?.message ?? asked.stderr}`);
  const read = JSON.parse(asked.stdout).imports;
  if (read?.length !== files.length) throw new Error('lean --deps-json did not answer for every source');
  return new Map(files.map((file, index) => {
    const { errors, result } = read[index];
    if (errors.length || !result) throw new Error(`cannot read the imports of ${file}: ${errors.join('; ')}`);
    return [file, result.imports.map(each => each.module)];
  }));
}

function readPlan() {
  const files = list => list.split('\x1f').filter(Boolean);
  const jobs = readFileSync(planFile, 'utf8').split('\n').filter(Boolean).map((line, row) => {
    const fields = line.split('\t');
    const [cost, leanPath, outputs, source, needs, inputs, command] = fields;
    if (fields.length !== 7 || !/^[1-9]\d*( \d+)?$/.test(cost) || !leanPath || !command || !(outputs || source)) {
      throw new Error(`malformed plan row ${row + 1}: ${line}`);
    }
    const [megabytes, seconds = 0] = cost.split(' ').map(Number);
    const job = { megabytes, seconds, leanPath, outputs: files(outputs), source, inputs: files(inputs), command };
    job.name = job.outputs.length ? relative(stage, job.outputs[0]) : `check ${relative(stage, source)}`;
    job.needs = needs.split(' ').filter(Boolean);
    return job;
  });
  const imports = importsOf([...new Set(jobs.map(job => job.source).filter(Boolean))]);
  for (const job of jobs) job.imports = [...(imports.get(job.source) ?? []), ...job.needs];
  return jobs;
}

/** Sets `after`, resolving each import as Lean does: the first entry of the search path that holds the module's first
    name part holds the module. Returns the jobs in an order that runs. */
function order(jobs) {
  const builds = new Map();
  const names = new Set();
  for (const job of jobs) {
    if (names.has(job.name)) throw new Error(`two jobs are named ${job.name}`);
    names.add(job.name);
    for (const output of job.outputs) {
      if (builds.has(output)) throw new Error(`two jobs build ${output}`);
      builds.set(output, job);
    }
  }
  const holds = (folder, part) => existsSync(join(folder, part)) || existsSync(join(folder, `${part}.olean`)) ||
    [...builds.keys()].some(output => output === join(folder, `${part}.olean`) || output.startsWith(`${join(folder, part)}/`));
  for (const job of jobs) {
    job.after = new Set();
    for (const module of job.imports) {
      const parts = module.split('.');
      const folder = [...job.leanPath.split(':'), library].find(each => holds(each, parts[0]));
      const olean = folder && join(folder, `${parts.join('/')}.olean`);
      if (!olean || !(builds.has(olean) || existsSync(olean))) {
        throw new Error(`${job.name} imports ${module}, which no job builds and LEAN_PATH does not hold`);
      }
      if (builds.has(olean)) job.after.add(builds.get(olean));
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
function keyOf(job) {
  const hash = createHash('sha256');
  const add = part => hash.update(`${Buffer.byteLength(part)}:`).update(part);
  add(salt);
  add(job.command.replaceAll(stage, '$STAGE'));
  for (const file of [job.source, ...job.inputs].filter(Boolean)) add(readFileSync(file));
  for (const key of [...job.after].map(earlier => earlier.key).sort()) add(key);
  return hash.digest('hex');
}

// An entry of the cache is a folder named by the key. It appears whole, by a rename, and is never changed.
function restore(job) {
  const entry = join(cache, job.key);
  if (!existsSync(entry)) return false;
  job.outputs.forEach((output, index) => {
    mkdirSync(dirname(output), { recursive: true });
    copyFileSync(join(entry, `${index}`), output);
  });
  return true;
}

function store(job) {
  mkdirSync(cache, { recursive: true });
  const own = mkdtempSync(join(cache, 'new-'));
  job.outputs.forEach((output, index) => copyFileSync(output, join(own, `${index}`)));
  try {
    renameSync(own, join(cache, job.key));
  } catch (error) {
    rmSync(own, { recursive: true, force: true });
    if (!['EEXIST', 'ENOTEMPTY'].includes(error.code)) throw error;
  }
}

const missing = job => job.outputs.find(output => !existsSync(output) || statSync(output).size === 0);

// Each job is its own process group, so that its compilers stop with it. A group is kept until it is seen empty.
const groups = new Set();
const alive = group => {
  try {
    process.kill(-group, 0);
    return true;
  } catch {
    return false;
  }
};
const forgetEnded = () => {
  for (const group of groups) if (!alive(group)) groups.delete(group);
};

async function teardown() {
  for (const signal of ['SIGTERM', 'SIGKILL']) {
    forgetEnded();
    for (const group of groups) {
      try {
        process.kill(-group, signal);
      } catch {
        // It has just ended.
      }
    }
    for (let tries = 0; tries < 20 && groups.size; tries += 1) {
      await sleep(100);
      forgetEnded();
    }
  }
}

async function main() {
  const slots = positive('PERPUP_JOBS', Math.max(1, Math.floor(availableParallelism() / 2)));
  const budget = positive('PERPUP_MEMORY_MB', Math.floor(totalmem() / 2 ** 21));
  const sorted = order(readPlan());
  if (cache) for (const job of sorted) job.key = keyOf(job);
  mkdirSync(logs, { recursive: true });
  console.log(`${sorted.length} jobs, at most ${slots} at once in ${budget} MB`);

  const done = new Set();
  const running = new Map();
  const ended = [];
  const waiting = [...sorted].sort((a, b) => b.priority - a.priority);
  let failed = false;
  let skipped = 0;
  let number = 0;
  let wake = () => {};

  for (const name of ['SIGINT', 'SIGTERM', 'SIGHUP']) {
    process.on(name, () => {
      if (!failed) console.error(`stopped by ${name}`);
      failed = true;
      process.exitCode = 128 + constants.signals[name];
      wake();
    });
  }
  process.stdout.on('error', () => {
    failed = true;
    wake();
  });

  function start(job) {
    job.log = join(logs, `${number++}.log`);
    job.began = Date.now();
    const file = openSync(job.log, 'w');
    const child = spawn(process.env.PERPUP_BASH || 'bash', ['-euo', 'pipefail', '-c', job.command], { detached: true, stdio: ['ignore', file, file] });
    closeSync(file);
    if (child.pid) groups.add(child.pid);
    running.set(job, child);
    const end = result => {
      ended.push([job, result]);
      wake();
    };
    child.on('error', error => end(error.message));
    child.on('exit', (code, signal) => end(code ?? signal));
  }

  function finish(job, result) {
    running.delete(job);
    forgetEnded();
    const seconds = ((Date.now() - job.began) / 1000).toFixed(1);
    const output = `${job.command}\n${readFileSync(job.log, 'utf8')}`;
    const absent = result === 0 && missing(job);
    if (result !== 0 || absent) {
      failed = true;
      process.exitCode = 1;
      process.stderr.write(`FAILED ${job.name} (${absent ? `no output in ${absent}` : result}, ${seconds} s)\n${output}`);
      return;
    }
    process.stdout.write(`== ${job.name} (${seconds} s)\n${output}`);
    done.add(job);
    if (!cache) return;
    // A file that changed while its job ran: neither this result nor one built on it belongs to the hash.
    job.changed = [...job.after].some(earlier => earlier.changed) || keyOf(job) !== job.key;
    if (job.changed) console.log(`-- ${job.name}: its inputs changed during the run, the result is not stored`);
    else store(job);
  }

  try {
    while (!failed && done.size < sorted.length) {
      // Memory that a longer job waits for: the shorter ones after it do not take it, or it would never start.
      let held = 0;
      for (let index = 0; index < waiting.length;) {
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
          start(job);
        } else {
          if (running.size < slots && job.megabytes <= budget) held += job.megabytes;
          index += 1;
        }
      }
      if (running.size && !ended.length) await new Promise(resolve => (wake = resolve));
      while (ended.length && !failed) finish(...ended.shift());
    }
  } finally {
    await teardown();
  }
  if (failed) {
    process.exitCode ||= 1;
    for (const job of running.keys()) console.log(`-- ${job.name}: stopped`);
  } else if (cache) console.log(`${skipped} of ${sorted.length} jobs taken from stored results`);
}

main().catch(error => {
  console.error(`error: ${error.message}`);
  process.exitCode = 1;
});
