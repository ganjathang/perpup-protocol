#!/usr/bin/env node
// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

import {closeSync, existsSync, fsyncSync, mkdirSync, openSync, readFileSync, renameSync, rmdirSync, writeFileSync} from 'node:fs';
import {dirname, join, resolve} from 'node:path';
import {pathToFileURL} from 'node:url';
import {parseArgs} from 'node:util';
import {compactU16, compileLegacy, Connection, decodeBase58, encodeBase58, Keypair, signTransaction} from '../../../../client/lib/solana.mjs';
import {portfoliosOf} from './core-accounts.mjs';
import {planKeeper} from './keeper.mjs';

export const DEVNET_GENESIS = 'EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG';
const commitment = 'finalized';
const contextFields = ['core', 'dex', 'market', 'quoteMint', 'vault', 'tokenProgram'];

function loadConfig(path) {
  const fields = [...contextFields, 'poolPortfolio', 'feeAccount', 'receiver'];
  const source = JSON.parse(readFileSync(path, 'utf8'));
  const config = {};
  for (const field of fields) {
    if (field === 'receiver' && source[field] === undefined) continue;
    if (typeof source[field] !== 'string') throw new Error(`Expected a public address for ${field}.`);
    decodeBase58(source[field], 32);
    config[field] = source[field];
  }
  const {poolPortfolio, feeAccount, receiver, ...context} = config;
  return {context, poolPortfolio, feeAccount, receiver};
}

const fromRpc = account => ({owner: account.owner, data: Buffer.from(account.data[0], 'base64')});

async function readSnapshot(rpc, config) {
  const {core, dex, market} = config.context;
  const {size, holds} = portfoliosOf(dex);
  const filters = [{dataSize: size}, ...holds.map(([offset, bytes]) => ({memcmp: {offset, bytes: encodeBase58(bytes)}}))];
  const snapshot = await rpc.call('getProgramAccounts', [core, {filters, encoding: 'base64', commitment, withContext: true}]);
  const current = await rpc.call('getAccountInfo', [market, {
    encoding: 'base64', commitment, minContextSlot: snapshot.context.slot,
  }]);
  const accounts = new Map(snapshot.value.map(({pubkey, account}) => [pubkey, fromRpc(account)]));
  if (current.value) accounts.set(market, fromRpc(current.value));
  return {accounts, slot: BigInt(current.context.slot)};
}

async function prepareNext(rpc, config, payer) {
  const snapshot = await readSnapshot(rpc, config);
  const skipPortfolios = new Set();
  const refusals = [];
  let latest;
  for (;;) {
    const plan = planKeeper({...config, ...snapshot, payer: payer.publicKey, skipPortfolios});
    const details = refusals.length ? {...plan, refusals} : plan;
    if (!plan.instructions.length) {
      return {result: refusals.length ? {...details, outcome: 'failed'} : details};
    }

    latest ??= await rpc.getLatestBlockhash(commitment);
    const compiled = compileLegacy(plan.instructions, payer.publicKey, latest.blockhash);
    const wire = Buffer.concat([compactU16(compiled.signers.length), Buffer.alloc(64 * compiled.signers.length), compiled.message]);
    if (wire.length > 1232) throw new Error('The keeper transaction exceeds the packet limit.');
    const {err, logs, accounts, unitsConsumed} = await rpc.simulate(wire);
    const code = Connection.customCode(err);
    const instructions = plan.instructions.map(ix => ({...ix, data: ix.data.toString('hex')}));
    const result = {...details, instructions, simulation: {code, logs: logs ?? [], accounts, unitsConsumed: unitsConsumed ?? null}};
    if (err === null) return {result, compiled, lastValidBlockHeight: latest.lastValidBlockHeight};

    const [index, error] = Array.isArray(err?.InstructionError) ? err.InstructionError : [];
    if (!Number.isInteger(index) || index < 0 || index >= plan.instructions.length || error == null) {
      throw new Error(`Keeper simulation did not return an instruction result: ${JSON.stringify(err)}`);
    }
    if (!plan.portfolio) return {result: {...result, outcome: 'failed'}};

    // Each retry excludes a new portfolio from the fixed snapshot, so no portfolio is simulated twice.
    skipPortfolios.add(plan.portfolio);
    refusals.push({portfolio: plan.portfolio, code});
  }
}

function syncDirectory(directory) {
  const fd = openSync(directory, 'r');
  try { fsyncSync(fd); } finally { closeSync(fd); }
}

function savePending(directory, path, packet) {
  const temp = join(directory, 'pending.tmp');
  const fd = openSync(temp, 'w', 0o600);
  try {
    writeFileSync(fd, JSON.stringify(packet) + '\n');
    fsyncSync(fd);
  } finally { closeSync(fd); }
  renameSync(temp, path);
  syncDirectory(directory);
}

function readPending(path) {
  const packet = JSON.parse(readFileSync(path, 'utf8'));
  const wire = Buffer.from(packet.wire, 'base64');
  if (packet.genesis !== DEVNET_GENESIS || !Number.isSafeInteger(packet.lastValidBlockHeight)
    || wire[0] !== 1 || wire.length < 65 || encodeBase58(wire.subarray(1, 65)) !== packet.signature) {
    throw new Error('Invalid pending keeper packet. Preserve the journal and inspect it before sending again.');
  }
  return packet;
}

async function reconcile(rpc, packet) {
  const {signature, lastValidBlockHeight} = packet;
  const lookup = async () => (await rpc.getSignatureStatuses([signature], {searchTransactionHistory: true}))[0];
  const decided = status => status?.confirmationStatus === 'finalized'
    ? {outcome: status.err ? 'failed' : 'finalized', signature, error: status.err, slot: status.slot}
    : null;
  try {
    const status = await lookup();
    const seen = decided(status);
    if (seen) return seen;
    const height = await rpc.getBlockHeight(commitment);
    if (height > lastValidBlockHeight) {
      const afterExpiry = await lookup();
      return decided(afterExpiry) ?? {outcome: status === null && afterExpiry === null ? 'expired' : 'pending', signature};
    }
    return {outcome: 'pending', signature, canResend: status === null};
  } catch {
    return {outcome: 'pending', signature};
  }
}

async function submit(rpc, packet) {
  let preflightCode;
  try {
    await rpc.sendRawTransaction(Buffer.from(packet.wire, 'base64'));
  } catch (error) {
    // A transport failure can arrive after the node accepted the packet.
    if (error?.rpc?.code === -32002) preflightCode = Connection.customCode(error.rpc.data?.err);
  }
  const result = await reconcile(rpc, packet);
  return result.outcome === 'pending' && Number.isInteger(preflightCode) ? {...result, preflightCode} : result;
}

async function sendNext(rpc, directory, next) {
  if (!existsSync(directory)) {
    try { mkdirSync(directory, {mode: 0o700}); }
    catch (error) { if (error.code !== 'EEXIST') throw error; }
  }
  syncDirectory(dirname(resolve(directory)));
  const lock = join(directory, 'lock');
  mkdirSync(lock, {mode: 0o700});
  try {
    const path = join(directory, 'pending.json');
    let packet;
    let result;
    if (existsSync(path)) {
      packet = readPending(path);
      result = await reconcile(rpc, packet);
      if (result.canResend) result = await submit(rpc, packet);
    } else {
      const {result: candidate, compiled, lastValidBlockHeight, payer} = await next();
      if (!compiled) return candidate;
      if (!Number.isSafeInteger(lastValidBlockHeight) || lastValidBlockHeight < 0) throw new Error('RPC returned an invalid last valid block height.');
      const {wire, signature} = signTransaction(compiled, [payer]);
      if (existsSync(join(directory, `${signature}.json`))) throw new Error('This packet is already in the journal. Wait for a new blockhash.');
      const {action, reason, portfolio, refusals} = candidate;
      packet = {signature, wire: wire.toString('base64'), lastValidBlockHeight, genesis: DEVNET_GENESIS, action, reason,
        ...(portfolio && {portfolio}), ...(refusals && {refusals})};
      savePending(directory, path, packet);
      result = await submit(rpc, packet);
    }
    if (result.outcome !== 'pending') {
      renameSync(path, join(directory, `${packet.signature}.json`));
      syncDirectory(directory);
    }
    const {canResend, ...publicResult} = result;
    const {action, reason, portfolio, refusals} = packet;
    return {action, reason, ...(portfolio && {portfolio}), ...(refusals && {refusals}), ...publicResult};
  } finally {
    rmdirSync(lock);
  }
}

/** Runs one iteration. Inject a connection for offline tests. */
export async function runKeeper(options, rpc = new Connection(options.rpc, {
  commitment, fetchImpl: (url, init) => fetch(url, {...init, redirect: 'error', signal: AbortSignal.timeout(15_000)}),
})) {
  if (await rpc.getGenesisHash() !== DEVNET_GENESIS) throw new Error('The keeper requires Solana Devnet.');
  const next = async () => {
    const config = loadConfig(options.config);
    const payer = Keypair.fromFile(options.keypair);
    return {payer, ...await prepareNext(rpc, config, payer)};
  };
  if (options.send) {
    if (!options.journal) throw new Error('--send requires --journal.');
    return sendNext(rpc, options.journal, next);
  }
  const {result} = await next();
  return result;
}

async function main() {
  const {values} = parseArgs({options: {
    rpc: {type: 'string'}, config: {type: 'string'}, keypair: {type: 'string'}, journal: {type: 'string'}, send: {type: 'boolean'},
  }});
  if (!values.rpc || !values.config || !values.keypair) {
    throw new Error('Usage: node keeper-cli.mjs --rpc URL --config FILE --keypair FILE [--send --journal DIR]');
  }
  const url = new URL(values.rpc);
  if (!['http:', 'https:'].includes(url.protocol)) throw new Error('Expected an HTTP or HTTPS RPC URL.');
  const result = await runKeeper(values);
  console.log(JSON.stringify(result, null, 2));
  if (result.outcome === 'failed') process.exitCode = 1;
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  main().catch(error => {
    console.error(error.message);
    process.exitCode = 1;
  });
}
