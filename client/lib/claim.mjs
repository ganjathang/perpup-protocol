// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
/**
 * When the `claim` command builds a Claim (exit paths B, C and D of docs/EXITS.md), when it refuses, and what the
 * refusals of the programs mean.
 *
 * The client builds only the simple case: the 20-account Claim against a flat vault portfolio without unsettled
 * PnL. While the vault holds a position, the upstream Vault (Percolator Lean `Percolator/PercolatorVault.lean` at
 * the pin) pays a withdrawal only if the vault's leg was refreshed in the slot of the claim and, in an Active
 * market, the mark equals a fresh feed price; that needs an Oracle Adapter crank and Core RefreshLeg in the same
 * transaction, and the Vault further limits what can leave. The client does not build that transaction: it says so
 * and names the holder's options. `--with-legs` gives the 22-account Claim for callers who add the preparation
 * themselves.
 */
import {MKT_STATUS} from '../../protocol/generations/curve-first-1/release/rehearse-market.mjs';
import {PORTFOLIO, activeLegs} from './exits.mjs';

export const CLAIM_CU_LIMIT = 1_400_000;
// `Percolator/Layout.lean`: PortfolioHeader.totalIm (sum of the active legs' initial margin) and Leg.posPnl
// (positive PnL of a leg that is not capital).
const PORTFOLIO_TOTAL_IM = 104;
const LEG_POS_PNL = 64;

/**
 * The vault portfolio's state: `{totalIm, open, pendingPnl}`. `open`: a leg with a side and a raw basis above zero.
 * `pendingPnl`: positive PnL of its legs that is not capital. The Vault prices a withdrawal on capital alone, so a
 * claim takes no part in pending PnL.
 */
export function vaultPosition(portfolioData) {
  const legs = activeLegs(portfolioData);
  return {totalIm: portfolioData.readBigUInt64LE(PORTFOLIO_TOTAL_IM), open: legs.some(l => l.open),
    pendingPnl: legs.reduce((sum, l) => sum + portfolioData.readBigUInt64LE(PORTFOLIO.legBase + l.slot * PORTFOLIO.legStride + LEG_POS_PNL), 0n)};
}

const pnlText = pnl => `the vault portfolio holds ${pnl} atoms of positive PnL that is not capital. A claim is paid from capital only, so shares claimed now take no part in whatever that PnL later adds to capital (its funded part at resolution, possibly nothing)`;

/**
 * Whether the client builds the claim. `vault` is `vaultPosition` of the vault portfolio, `status` the Core market
 * status or null when the market account was closed. Returns `{refuse, notes}`: `refuse` is the reason with the
 * holder's options (null: build the claim), `notes` are printed either way. `withLegs` is the manual 22-account
 * form and is never refused; `forfeitPnl` accepts claiming before the vault's PnL is settled.
 */
export function claimDecision({vault, status, mint, withLegs, forfeitPnl}) {
  const notes = [];
  const position = vault.open || vault.totalIm > 0n;
  if (withLegs) {
    notes.push('--with-legs builds the 22-account Claim only. While the vault holds a position the reliable construction puts Core RefreshLeg of the vault portfolio, and in an active market the Oracle Adapter crank before it, first in the same transaction; this command does not add them, the caller must (docs/EXITS.md C). The claim can still execute on its own, for example when another transaction refreshed the leg in the same slot or when the shares redeem no vault share: with --send it then burns the shares');
    if (vault.pendingPnl > 0n) notes.push(pnlText(vault.pendingPnl));
    return {refuse: null, notes};
  }
  const settling = status === MKT_STATUS.windDown || status === MKT_STATUS.resolved;
  if (position && settling) {
    // The Adapter crank needs an Active market, and the Vault asks for no feed once the market is winding down.
    return {notes, refuse: `the market is winding down and the vault portfolio holds a position (initial margin ${vault.totalIm} atoms). A claim then needs, in one transaction, Core RefreshLeg of the vault portfolio and the 22-account Claim, without an Oracle Adapter crank, and the upstream Vault limits what can be withdrawn. This client does not build that transaction. Options: let the wind-down finish (\`resolve-market ${mint}\` clears the vault's leg, resolves the market and settles every portfolio) and run claim again; or build the transaction yourself from the library (docs/EXITS.md C; --with-legs gives the 22-account Claim alone)`};
  }
  if (position) {
    return {notes, refuse: `the vault portfolio holds a position (initial margin ${vault.totalIm} atoms). A claim then needs, in one transaction, an Oracle Adapter crank, Core RefreshLeg of the vault portfolio and the 22-account Claim, and the upstream Vault limits what can be withdrawn. This client does not build that transaction. Options: wait until the vault portfolio is flat and run claim again; build the transaction yourself from the library (docs/EXITS.md C; --with-legs gives the 22-account Claim alone); or, once the mark is stale, wind the market down and claim afterwards (docs/EXITS.md B)`};
  }
  if (vault.pendingPnl > 0n && settling && !forfeitPnl) {
    const first = status === MKT_STATUS.resolved ? `run \`claim-resolved ${mint}\` first (anyone can; it credits the funded part to the vault), then claim`
      : `finish the wind-down first (\`resolve-market ${mint}\` resolves the market and settles every portfolio), then claim`;
    return {notes, refuse: `${pnlText(vault.pendingPnl)}. Options: ${first}; or pass --forfeit-pnl to claim now without it`};
  }
  if (vault.pendingPnl > 0n) notes.push(`${settling ? '--forfeit-pnl: ' : ''}${pnlText(vault.pendingPnl)}`);
  return {refuse: null, notes};
}

const WAIT = 'Claim fewer shares, wait until the vault\'s position is smaller or closed, or wind the market down once its mark is stale (docs/EXITS.md B).';

/**
 * Refusals a claim meets, by custom error code. Core, Oracle Adapter and Vault codes are upstream's (`Layout.lean`
 * PErr, `OracleAdapter.lean` OErr, `PercolatorVault.lean` VErr at the pin); the program ranges do not overlap.
 * The Vault checks the leg (122) and, in an Active market, the feed and the mark (300, 301, 509) before any capital;
 * the capital refusals then come in the order 108, 107, 510.
 */
const REFUSALS = {
  107: `Core 107 (insufficientMargin): after the payout the vault portfolio would not cover the initial margin of its open position; raised by RefreshLeg instead, the vault's leg carries a loss its margin does not cover. ${WAIT}`,
  108: `Core 108 (insufficientFunds): the payout exceeds the free capital of the vault portfolio; the rest is locked as margin of its open position. ${WAIT}`,
  122: 'Core 122 (stalePortfolioLeg): the vault holds a position and its leg is stale or no longer matches the market: not refreshed in the slot of the claim, refreshed before an oracle step of the same slot, or its entry price or cached margin differ from the market. The claim needs RefreshLeg of the vault portfolio in the same transaction, after the latest oracle step (docs/EXITS.md C); a position may have opened since the client read the vault.',
  125: 'Core 125 (legNotFound): the vault portfolio has no leg in this market, so there is nothing to refresh; the plain claim without --with-legs applies.',
  126: 'Core 126 (oracleSameSlot): another transaction already stepped the oracle in this slot, and Core allows one step per slot. Nothing was paid; send the transaction again.',
  300: 'Adapter 300 (feedStale): the market feed is older than 60 s. While the market is active, a claim against an open vault position needs a fresh publisher observation; without one, wait for the staleness limit and wind the market down (docs/EXITS.md B).',
  301: 'Adapter 301 (feedWideConf): the market feed\'s confidence is too wide for the Adapter or the Vault. Try again after the next observation.',
  509: 'Vault 509 (spotDiverged): the market\'s mark does not equal the feed price. The Vault pays against an open position only when they are equal; one Oracle Adapter crank moves the mark by a bounded step (docs/EXITS.md C).',
  510: `Vault 510 (imCapExceeded): a paying withdrawal must leave the initial margin of the vault's open position at or below one fifth of its remaining equity (free capital plus locked margin). ${WAIT}`,
};

/** The explanation of a refusal `code` of a claim, or null when there is none here (see docs/ERRORS.md). */
export const explainRefusal = code => (typeof code === 'number' && Object.hasOwn(REFUSALS, code) ? REFUSALS[code] : null);
