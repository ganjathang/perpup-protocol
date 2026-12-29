// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// What brings a market to a current price, with no service and no keeper: the price source's own instruction (the pool
// price program's look, or its reading of the Pyth push account), the Adapter's record of the publication and the
// crank. Anyone may send all three. Each is kept only where the node takes it behind the ones before it, so that a
// source that cannot be read blocks nothing that the stored price still allows.
import {policyConstants} from '../sources/policy/commitment.mjs';
import {ADAPTER_SIZE, readAdapter} from './adapter-accounts.mjs';
import {oracleAuthorityAddress} from './addresses.mjs';
import {recordPrice} from './instructions/adapter.mjs';
import * as lp from './instructions/lp.mjs';
import {readonly, writable} from './instructions/metas.mjs';
import {fields} from './records.mjs';

const POLICY = Object.fromEntries(policyConstants().map(([name, value]) => [name, BigInt(value)]));
export const PRICE_SIZE = 304;
/** The Adapter's format of a price account's record. */
export const PRICE_RECORD = 1;
/** `Refresh`, `RefreshHop` and `RefreshPyth` of the price program, by the record's kind. */
export const PRICE_OP = {pool: 2, hop: 3, pyth: 5};
/**
 * A market other than the one a command is about gets no steps while its price is younger than this many slots: every
 * step costs accounts of the packet.
 */
export const OTHERS_AFTER_SLOTS = 64n;

const RECORD = {magic: ['u64', 0], kind: ['u8', 8], publishTime: ['i64', 93], sourceA: ['key', 136], sourceB: ['key', 168]};
const POOL = {coinVault: ['key', 336], pcVault: ['key', 368], lpMint: ['key', 464]};
const PYTH_PUBLISHED = {publishTime: ['i64', 93]};

/** The price account at `key` with the instruction of its source, or null when the account is no price record. */
export async function priceSource(node, key) {
  const [account] = await node.load([key]);
  if (account?.data.length !== PRICE_SIZE) return null;
  const record = fields(RECORD, account.data);
  const pyth = record.kind === 2;
  const pools = [];
  for (const pool of pyth ? [] : [record.sourceA, ...(record.kind === 1 ? [record.sourceB] : [])]) {
    const [found] = await node.load([pool]);
    if (!found) return {pyth, record, instruction: null};
    const {coinVault, pcVault, lpMint} = fields(POOL, found.data);
    pools.push(...[pool, coinVault, pcVault, lpMint].map(readonly));
  }
  const op = pyth ? PRICE_OP.pyth : record.kind === 1 ? PRICE_OP.hop : PRICE_OP.pool;
  const instruction = {programId: account.owner, data: Buffer.from([op]),
    keys: [writable(key), ...(pyth ? [readonly(record.sourceA)] : pools)]};
  return {pyth, record, instruction};
}

/** Why the source gives no price that the programs take, or null. */
async function tooOld(node, source, market, now) {
  let published = source.record.publishTime;
  if (source.pyth) {
    // The push account is what the reader would copy: it is what has to be young enough.
    const [push] = await node.load([source.record.sourceA]);
    if (push) published = fields(PYTH_PUBLISHED, push.data).publishTime;
  }
  const limit = source.pyth ? POLICY.PYTH_MAX_AGE_SECONDS : POLICY.EVIDENCE_MAX_AGE_SECONDS;
  const age = now - published;
  if (age <= limit) return null;
  return source.pyth
    ? `the Pyth price of the market ${market} was published ${age} s ago and the programs take at most ${limit} s: wait for `
      + 'the next publication of Pyth and send again'
    : `the price of the market ${market} was last published ${age} s ago and the programs take at most ${limit} s: send `
      + '`price` with the configuration of its coin, some seconds apart, until the pool price publishes again: after a '
      + 'pause with the fifth look, and additions are taken from the ninth';
}

/** The Adapter of the market: the one whose authority the market names. */
async function adapterOf(site, node, address, market) {
  for (const found of await node.list(site.adapterProgram, ADAPTER_SIZE, 40, address)) {
    const adapter = readAdapter(found, site.adapterProgram);
    if (adapter && oracleAuthorityAddress(site.adapterProgram, found.address) === market.oracleAuth) {
      return {...adapter, address: found.address};
    }
  }
  return null;
}

/**
 * `{steps, old}` for the active markets of `markets` (each `{address, ...readMarket}`): the instructions that go ahead of
 * whatever needs their price, and why a price cannot be had, or null. `own` is the market a command is about.
 */
export async function priceSteps(site, node, wallet, markets, own) {
  const steps = [];
  const reasons = [];
  const active = markets.filter(market => market.state === 'active');
  if (!active.length) return {steps, old: null};
  const {slot, now} = await node.clock();
  const takes = async instruction => (await node.simulate([...steps, instruction], wallet, [])).code === null;
  for (const market of active) {
    if (market.address !== own && slot - market.lastOracleSlot <= OTHERS_AFTER_SLOTS) continue;
    const adapter = await adapterOf(site, node, market.address, market);
    const source = adapter && await priceSource(node, adapter.feedAccount);
    if (!source) continue;
    if (source.instruction && await takes(source.instruction)) steps.push(source.instruction);
    const at = {adapterProgram: site.adapterProgram, adapterState: adapter.address, oracleAuthority: market.oracleAuth};
    let current = false;
    for (const instruction of [recordPrice({...at, adapter: adapter.address, feed: adapter.feedAccount, format: PRICE_RECORD}),
      lp.refreshIfStale({wrapper: site.wrapper, core: site.core, market: market.address}, at)]) {
      current = await takes(instruction);
      if (current) steps.push(instruction);
    }
    if (!current) {
      const reason = await tooOld(node, source, market.address, now);
      if (reason) reasons.push(reason);
    }
  }
  return {steps, old: reasons.join('; ') || null};
}
