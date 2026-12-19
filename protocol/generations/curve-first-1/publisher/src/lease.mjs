// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
// One writer per publisher key. The exclusive resource is a TCP listener on 127.0.0.1 whose port is derived from the
// publisher public key (20000 to 59999; there is no override: one key, one port): bound with `exclusive: true`, held for the
// whole process lifetime, and never serving anything (every incoming connection is closed at once). The kernel
// releases the port when the process exits or is killed, so there is no stale state to clean up and no takeover:
// EADDRINUSE means another instance (or a foreign program) holds it, and the service refuses to start.
//
// Assumptions, stated so nobody has to guess: a single host (127.0.0.1 is per host; several hosts need a database
// lock with a fencing generation, which is not built here), and a port collision with unrelated software is a safe
// refusal (the key is the only input, so two instances of one key can never run on different ports). The lease file in the lease directory is an informational record
// only (pid, process start time, host), written after the bind succeeded; nothing ever reads it to decide ownership.
import {execFileSync} from 'node:child_process';
import {createHash} from 'node:crypto';
import {writeFileSync} from 'node:fs';
import {createServer} from 'node:net';
import {hostname} from 'node:os';
import {join} from 'node:path';

export class LeaseLostError extends Error {
  constructor(message) { super(message); this.name = 'LeaseLostError'; }
}

const holders = new Map();

export function createMemoryLease(name) {
  const token = Symbol(name);
  return {
    driver: 'memory',
    acquire() {
      if (holders.has(name)) throw new LeaseLostError(`lease ${name} is held by another writer`);
      holders.set(name, token);
    },
    assertHeld() { if (holders.get(name) !== token) throw new LeaseLostError(`lease ${name} is not held`); },
    release() { if (holders.get(name) === token) holders.delete(name); },
  };
}

/** The process start time as `ps` prints it (informational), or null when no such process exists. */
export function processStartTime(pid) {
  try {
    return execFileSync('ps', ['-o', 'lstart=', '-p', String(pid)], {env: {...process.env, LC_ALL: 'C'}, encoding: 'utf8', stdio: ['ignore', 'pipe', 'ignore']}).trim() || null;
  } catch {
    return null;
  }
}

export const LEASE_PORT_MIN = 20_000;
export const LEASE_PORT_SPAN = 40_000;
export const LEASE_HOST = '127.0.0.1';

/** The deterministic lease port of one publisher key. */
export function leasePortFor(publicKeyBase58) {
  const digest = createHash('sha256').update(`perpup curve-first-1 publisher lease: ${publicKeyBase58}`).digest();
  return LEASE_PORT_MIN + digest.readUInt32BE(0) % LEASE_PORT_SPAN;
}

/** The informational record path for one publisher key inside `dir`. */
export const leasePathFor = (dir, publicKeyBase58) => join(dir, `publisher-${publicKeyBase58}.lock`);

export function createPortLease({publicKeyBase58, infoPath = null}) {
  const port = leasePortFor(publicKeyBase58);
  const host = LEASE_HOST;
  let server = null;
  return {
    driver: 'port',
    port,
    async acquire() {
      if (server) throw new LeaseLostError('lease is already held by this instance');
      const candidate = createServer(socket => socket.destroy());
      await new Promise((resolve, reject) => {
        candidate.once('error', reject);
        candidate.listen({port, host, exclusive: true}, resolve);
      }).catch(error => {
        candidate.close();
        if (error.code === 'EADDRINUSE') throw new LeaseLostError(`lease port ${host}:${port} is in use: another publisher instance or a foreign program holds it`);
        throw error;
      });
      candidate.on('error', () => {});
      candidate.unref();
      server = candidate;
      if (infoPath) {
        const pid = process.pid;
        writeFileSync(infoPath, JSON.stringify({pid, startTime: processStartTime(pid), host: hostname(), port}), {mode: 0o600});
      }
    },
    assertHeld() {
      if (!server?.listening) throw new LeaseLostError('lease port is no longer held by this process');
    },
    release() {
      const held = server;
      server = null;
      held?.close();
    },
  };
}
