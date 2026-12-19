// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
/**
 * Exit path B of docs/EXITS.md as code: find every Core portfolio with a leg in a curve's market, then wind the
 * market down, clear those legs, resolve and claim resolved PnL. Used by `client/perpup.mjs` and by journey 7 of the
 * fixture rehearsal, so the rehearsal exercises exactly this logic.
 *
 * Portfolio layout (Percolator Lean `Percolator/Layout.lean` at the pin): 976 bytes, a 144-byte header with the DEX
 * at offset 24, then 8 leg slots of 104 bytes; a leg is active when its byte 0 is 1, and holds the market at
 * offset 16 of the slot. Portfolios are found with one `getProgramAccounts` call per slot (filters: data size 976,
 * DEX at 24, market at 144 + 104 × slot + 16). Some public RPC endpoints restrict `getProgramAccounts`; use one that
 * allows it, or a local node.
 *
 * Leg classes, from Core's ClearDeadLeg and ClaimResolved at the pin (`Percolator/Core/TradeAndLiqOps.lean`):
 *   open  side != 0 (flat) and rawBasis > 0 (leg bytes 1 and 48): ClearDeadLeg applies (status Active or WindDown);
 *         Core refuses it on any other leg with invalidSide.
 *   flat  an active leg with side 0 or rawBasis 0: no position, possibly a residual PnL claim; only ClaimResolved,
 *         after resolution, applies.
 * A partly finished wind-down therefore restarts cleanly: legs already cleared are flat and are not sent again.
 *
 * Supported: portfolios whose open leg is in this market only. A portfolio with an open leg here and other active
 * legs may need a RefreshLeg of each other leg in the same transaction before ClearDeadLeg (Core checks the other
 * legs only when the settlement leaves a shortfall); the client does not automate that and takes the conservative
 * side: such portfolios are reported and the flow stops before ResolveMarket (Core refuses it while any open leg
 * remains).
 */
import {MKT, MKT_STATUS, CORE_ERR, ix} from '../../protocol/generations/curve-first-1/release/rehearse-market.mjs';
import {encodeBase58} from './solana.mjs';
import {curveFor, dexVaultOf, generation, migrationFor} from './perpup.mjs';

export const PORTFOLIO = Object.freeze({size: 976, dex: 24, legBase: 144, legStride: 104, legMarket: 16, legs: 8});
const STALENESS_SLOTS = BigInt(generation.terms.maxStalenessSlots);
const EXIT_WINDOW_SLOTS = BigInt(generation.terms.launch.market.exitWindowSlots);

/** Active legs of a portfolio account: `[{slot, market, open}]` (`open`: side not flat and raw basis above zero). */
export function activeLegs(data) {
  const out = [];
  for (let i = 0; i < PORTFOLIO.legs; i += 1) {
    const at = PORTFOLIO.legBase + i * PORTFOLIO.legStride;
    if (data[at] !== 1) continue;
    const open = data[at + 1] !== 0 && data.readBigUInt64LE(at + 48) > 0n;
    out.push({slot: i, market: encodeBase58(data.subarray(at + PORTFOLIO.legMarket, at + PORTFOLIO.legMarket + 32)), open});
  }
  return out;
}

/**
 * Every portfolio of the DEX with an active leg in `market`: `[{address, open, otherMarkets}]`, sorted by address.
 * `open` is true when that leg holds a position (ClearDeadLeg applies); false for a flat leg kept for a PnL claim.
 */
export async function marketPortfolios(conn, ids, market) {
  const found = new Map();
  for (let i = 0; i < PORTFOLIO.legs; i += 1) {
    const rows = await conn.getProgramAccounts(ids.core, [{dataSize: PORTFOLIO.size}, {memcmp: {offset: PORTFOLIO.dex, bytes: ids.dex}},
      {memcmp: {offset: PORTFOLIO.legBase + i * PORTFOLIO.legStride + PORTFOLIO.legMarket, bytes: market}}]);
    for (const r of rows) {
      const legs = activeLegs(r.account.data);
      const here = legs.find(l => l.market === market);
      if (!here) continue;
      found.set(r.pubkey, {address: r.pubkey, open: here.open, otherMarkets: [...new Set(legs.filter(l => l.market !== market).map(l => l.market))]});
    }
  }
  return [...found.values()].sort((a, b) => a.address.localeCompare(b.address));
}

/** Status of a curve's market: `{market, status, lastOracleSlot, staleAfterSlot}` or null when there is none. */
export async function marketState(conn, ids, mint) {
  const m = migrationFor(ids, curveFor(ids, mint));
  const acc = await conn.getAccountInfo(m.market);
  if (!acc || acc.owner !== ids.core) return null;
  const lastOracleSlot = acc.data.readBigUInt64LE(MKT.lastOracleSlot);
  return {market: m.market, m, status: acc.data[MKT.status], lastOracleSlot, staleAfterSlot: lastOracleSlot + STALENESS_SLOTS};
}

const STATUS_NAMES = ['active', 'windDown', 'resolved'];
export const statusName = status => STATUS_NAMES[status] ?? `unknown(${status})`;

/**
 * The steps `resolveMarketFlow` sends for a market in `status` with the discovered `portfolios`, in order; the
 * preview of `resolve-market` and the run both use it. Returns `{steps, startWindDown, clear, resolve, claim, open,
 * flat, unsupported, blocked}`: `steps` are the labels of the transactions, `clear` and `claim` the portfolio
 * addresses of ClearDeadLeg and ClaimResolved, `blocked` the reason the flow stops after `steps` (null when it runs
 * to the end). Pass `now` and `staleAfterSlot` to include the staleness condition of StartWindDown. The steps are
 * attempts: each is simulated first, and a ClaimResolved for a leg that ClearDeadLeg already removed answers Core
 * 125 and is not sent.
 */
export function windDownPlan({status, portfolios, now = null, staleAfterSlot = null}) {
  const open = portfolios.filter(p => p.open);
  const plan = {steps: [], startWindDown: status === MKT_STATUS.active, clear: [], resolve: false, claim: [],
    open: open.map(p => p.address), flat: portfolios.filter(p => !p.open).map(p => p.address),
    unsupported: status === MKT_STATUS.resolved ? [] : open.filter(p => p.otherMarkets.length > 0).map(p => p.address), blocked: null};
  if (plan.startWindDown) {
    if (now !== null && BigInt(now) <= BigInt(staleAfterSlot)) {
      plan.blocked = `the mark is not stale yet: wind-down is possible after slot ${staleAfterSlot} (now ${now})`;
      return plan;
    }
    plan.steps.push('StartWindDown');
  }
  if (status !== MKT_STATUS.resolved) {
    if (plan.unsupported.length) {
      plan.blocked = `portfolios with an open leg here and legs in other markets may need RefreshLeg of those legs with ClearDeadLeg; the client does not automate that: ${plan.unsupported.join(', ')}`;
      return plan;
    }
    plan.clear = plan.open;
    plan.resolve = true;
    plan.steps.push(...plan.clear.map(a => `ClearDeadLeg ${a}`), 'ResolveMarket');
  }
  plan.claim = portfolios.map(p => p.address);
  plan.steps.push(...plan.claim.map(a => `ClaimResolved ${a}`));
  return plan;
}

/**
 * Winds down, clears, resolves and claims for a curve's market. `step(label, instructions)` sends one transaction
 * (or simulates it) and returns `{slot}` or `{refused: code}`; `waitForSlot(slot)` waits until the cluster passed it;
 * `hooks.afterWindDown` runs right after StartWindDown and `hooks.afterClear(address)` after each ClearDeadLeg. Returns a
 * summary; throws when a step cannot proceed, including any ClaimResolved refusal other than 125 (all are listed).
 * The steps after StartWindDown are those of `windDownPlan` for the portfolios read at that point.
 */
export async function resolveMarketFlow({conn, ids, mint, caller, step, waitForSlot, hooks = {}, log = () => {}}) {
  const state = await marketState(conn, ids, mint);
  if (!state) throw new Error('the curve has no market (it has not graduated)');
  const {m} = state;
  const P = {...ids, dexVault: dexVaultOf(ids)};
  const summary = {market: state.market, portfolios: [], cleared: [], claimResolved: {}};
  let windDownSlot = null;
  if (state.status === MKT_STATUS.active) {
    const stale = windDownPlan({status: state.status, portfolios: [], now: BigInt(await conn.getSlot()), staleAfterSlot: state.staleAfterSlot});
    if (stale.blocked) throw new Error(stale.blocked);
    const r = await step('StartWindDown', [ix.startWindDown(P, m, caller)]);
    if (r.refused !== undefined) throw new Error(`StartWindDown refused with ${r.refused}`);
    windDownSlot = BigInt(r.slot ?? await conn.getSlot());
    if (hooks.afterWindDown) await hooks.afterWindDown();
  }
  const portfolios = await marketPortfolios(conn, ids, state.market);
  const plan = windDownPlan({status: state.status, portfolios});
  summary.portfolios = portfolios.map(p => p.address);
  log(`portfolios with a leg in ${state.market}: ${summary.portfolios.join(', ') || 'none'}`);
  summary.flat = plan.flat;
  if (plan.blocked) throw new Error(plan.blocked);
  for (const address of plan.clear) {
    const r = await step(`ClearDeadLeg ${address}`, [ix.clearDeadLeg(P, m, address)]);
    if (r.refused !== undefined) throw new Error(`ClearDeadLeg of ${address} refused with ${r.refused}`);
    summary.cleared.push(address);
    if (hooks.afterClear) await hooks.afterClear(address);
  }
  if (plan.resolve) {
    if (windDownSlot !== null) await waitForSlot(windDownSlot + EXIT_WINDOW_SLOTS);
    const r = await step('ResolveMarket', [ix.resolveMarket(P, m)]);
    if (r.refused !== undefined) throw new Error(`ResolveMarket refused with ${r.refused}${r.refused === 118 ? ' (a leg was not cleared)' : ''}`);
  }
  const unexpected = [];
  for (const address of plan.claim) {
    const r = await step(`ClaimResolved ${address}`, [ix.claimResolved(P, m, address)]);
    if (r.refused === undefined) summary.claimResolved[address] = 'ok';
    else if (r.refused === CORE_ERR.legNotFound) summary.claimResolved[address] = 'already settled (125), final';
    else unexpected.push(`${address}: ${r.refused}`);
  }
  if (unexpected.length) {
    const error = new Error(`ClaimResolved refused unexpectedly; residual PnL may remain unsettled: ${unexpected.join('; ')}`);
    error.summary = summary;
    throw error;
  }
  return summary;
}
