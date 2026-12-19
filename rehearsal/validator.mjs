// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
/**
 * The rehearsal's own `solana-test-validator`: started only on free loopback ports with a ledger directory this
 * process just created, watched until ready (an exit first stops the run), and proved to be the endpoint the
 * rehearsal talks to before anything is signed: the genesis hash `agave-ledger-tool` reads from the new ledger must
 * equal the endpoint's `getGenesisHash`, and it must not be Devnet, Testnet or Mainnet.
 */
import {spawn, spawnSync} from 'node:child_process';
import {connect} from 'node:net';
import {join} from 'node:path';
import {Connection} from '../client/lib/solana.mjs';

/** Genesis hashes of the public clusters; the rehearsal refuses all of them. */
export const PUBLIC_GENESIS = {
  devnet: 'EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG',
  testnet: '4uhcVJyU9pJkvQyS88uRDiswHXSCkY3zQawwpjk2NsNY',
  mainnet: '5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d',
};

/** A binary of the Agave release in PERPUP_SOLANA_BIN, or the one on PATH. */
export const solanaBin = name => (process.env.PERPUP_SOLANA_BIN ? join(process.env.PERPUP_SOLANA_BIN, name) : name);

const sleep = ms => new Promise(done => setTimeout(done, ms));

/** Null when `versionText` (output of `solana-test-validator --version`) is Agave 4.3.x, else the reason. */
export function agaveVersionProblem(versionText) {
  const v = /(\d+)\.(\d+)\.(\d+)/.exec(versionText ?? '');
  if (!v) return 'solana-test-validator was not found or printed no version; install Agave 4.3 and set PERPUP_SOLANA_BIN=<agave-4.3 release>/bin';
  if (v[1] !== '4' || v[2] !== '3') return `solana-test-validator ${v[0]} found; the release executables need Agave 4.3.x (SBPF v3): set PERPUP_SOLANA_BIN=<agave-4.3 release>/bin`;
  return null;
}

/** Stops before anything starts unless the validator and ledger tool are Agave 4.3.x. */
export function assertAgave() {
  const out = spawnSync(solanaBin('solana-test-validator'), ['--version'], {encoding: 'utf8'});
  const problem = agaveVersionProblem(out.error ? '' : out.stdout);
  if (problem) throw new Error(problem);
  const tool = spawnSync(solanaBin('agave-ledger-tool'), ['--version'], {encoding: 'utf8'});
  if (tool.error || tool.status !== 0) throw new Error('agave-ledger-tool not found next to solana-test-validator; set PERPUP_SOLANA_BIN=<agave-4.3 release>/bin');
  return out.stdout.trim();
}

/** Whether something already accepts TCP connections on 127.0.0.1:port. */
export function portAccepting(port, timeoutMs = 500) {
  return new Promise(resolve => {
    const s = connect({host: '127.0.0.1', port});
    const done = v => { s.destroy(); resolve(v); };
    s.once('connect', () => done(true));
    s.once('error', () => done(false));
    s.setTimeout(timeoutMs, () => done(false));
  });
}

/** Refuses a non-loopback endpoint or a public cluster's genesis. */
export function assertLocalValidator({url, genesis}) {
  const host = new URL(url).hostname;
  if (!['127.0.0.1', 'localhost', '::1'].includes(host)) throw new Error(`refused: ${url} is not a loopback endpoint`);
  if (Object.values(PUBLIC_GENESIS).includes(genesis)) throw new Error(`refused: ${url} serves a public cluster (${genesis})`);
}

function ledgerGenesisHash(ledger) {
  const r = spawnSync(solanaBin('agave-ledger-tool'), ['genesis-hash', '--ledger', ledger], {encoding: 'utf8'});
  const hash = `${r.stdout}\n${r.stderr}`.split('\n').map(l => l.trim()).find(l => /^[1-9A-HJ-NP-Za-km-z]{43,44}$/.test(l));
  if (r.status !== 0 || !hash) throw new Error('could not read the genesis hash of the rehearsal ledger with agave-ledger-tool');
  return hash;
}

/** Starts the validator with `args`; returns `{child, conn, genesis}` once ownership is proved. */
export async function startOwnedValidator({args, ledger, rpcPort, checkPorts = true}) {
  if (checkPorts) {
    for (const p of [rpcPort, rpcPort + 1, rpcPort + 2, rpcPort + 3]) {
      if (await portAccepting(p)) throw new Error(`refused: port ${p} already accepts connections; the rehearsal only uses a validator it starts itself`);
    }
  }
  const url = `http://127.0.0.1:${rpcPort}`;
  const conn = new Connection(url);
  const child = spawn(solanaBin('solana-test-validator'), args, {stdio: 'ignore'});
  let failure = null;
  child.once('error', e => { failure = `could not start solana-test-validator: ${e.code ?? e.message}`; });
  child.once('exit', (code, signal) => { failure ??= `the validator exited before it was ready (code ${code}, signal ${signal})`; });
  for (let i = 0; ; i += 1) {
    if (failure) throw new Error(failure);
    if (i >= 120) { child.kill(); throw new Error('local validator did not become ready'); }
    try { if ((await conn.getSlot()) > 1) break; } catch { /* not ready yet */ }
    await sleep(1000);
  }
  try {
    const genesis = await conn.getGenesisHash();
    assertLocalValidator({url, genesis});
    const ledgerGenesis = ledgerGenesisHash(ledger);
    if (ledgerGenesis !== genesis) throw new Error(`refused: the endpoint serves genesis ${genesis}, the ledger this process created has ${ledgerGenesis}`);
    return {child, conn, genesis};
  } catch (error) {
    child.kill();
    throw error;
  }
}

/** Stops a validator child and waits for its exit. */
export async function stopValidator(child) {
  if (child.exitCode !== null) return;
  await new Promise(done => { child.once('exit', done); child.kill('SIGTERM'); });
}
