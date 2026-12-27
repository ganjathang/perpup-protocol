// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// What `status` says of a holder's locked shares, positions and free trading money in the released line: each figure is
// the chain's or that of a simulation, and a command is named only after it passed one.
import {decodeAccount} from '../../g0003/client/accounts.mjs';
import {epochEndAddress} from '../../g0003/client/addresses.mjs';
import {LP_SETTLE_MAX_AGE_SLOTS} from '../../g0003/client/limits.mjs';
import * as lp from '../../g0003/client/instructions/lp.mjs';
import {PORTFOLIO_COMMANDS} from './portfolio-commands.mjs';
import {lotPayment} from './pool-values.mjs';
import {RECORD_SIZE} from './pool-accounts.mjs';
import {endBlockers, endInstructions, endStep, settlement} from './released-end.mjs';
import {readMarket} from '../../g0003/client/core-accounts.mjs';
import {encodedRent} from './rent.mjs';
import {answer, waits} from './requests.mjs';
import {createTokenAccount, tokenAccountOf} from './site.mjs';

const U64 = (1n << 64n) - 1n;

const epochEnd = (c, data) => {
  if (!data) throw new Error('the settlement of the locked shares cannot be read, so no payment is told');
  return decodeAccount('epochEnd', data);
};

/** A lot that holds locked shares: what it is paid and how it gets there. */
export async function lotRow(site, node, wallet, c, market, clock, rent, lot) {
  const settled = lot.epoch < c.record.lockEpoch;
  const row = {...answer('locked shares', lot.lock, settled ? 'settled, not collected' : 'locked', null), lot: lot.number};
  const address = epochEndAddress(c.wrapper, c.pool, lot.epoch);
  const quote = tokenAccountOf(wallet, c.quoteMint);
  if (settled) {
    const [end, existing] = await node.load([address, quote]);
    const pays = lotPayment(lot, epochEnd(c, end?.data));
    const collect = lp.collectLocked(c, {holder: wallet, holderQuote: quote, epoch: lot.epoch, lot: lot.number});
    const {code} = await node.simulate([...(existing ? [] : [createTokenAccount(wallet, c.quoteMint)]), collect], wallet, [quote]);
    return code === null ? {...row, pays, send: 'collect-locked'}
      : {...row, pays, waits: waits(`collect-locked is refused now (${code})`, null, code)};
  }
  // A market that Core has closed has no price to be old.
  if (market.state === 'active' && clock.slot - market.lastOracleSlot <= market.maxStaleness) {
    const {code, accounts} = await settlement(site, node, wallet, c, rent, [address]);
    if (code !== null) {
      const reason = code === 1471
        ? `the price is older than a settlement takes (${LP_SETTLE_MAX_AGE_SLOTS} slots) and no published round renews it: a new price, `
          + 'or the end of the market'
        : `the locked shares cannot be paid now (${code}): the pool's position has to shrink, or the market to end`;
      return {...row, waits: waits(reason, 'a settlement', code)};
    }
    return {...row, pays: lotPayment(lot, epochEnd(c, accounts[0])), send: 'settle-locked'};
  }
  return {...row, ...await endStep(site, node, wallet, c, market, {userQuote: quote, rent})};
}

/** The command of a row, built as it would be sent but with no bound on the price, which the holder names. */
async function tried(site, node, wallet, c, row) {
  const args = {portfolio: row.portfolio, destination: tokenAccountOf(wallet, c.quoteMint)};
  if (row.send === 'close') {
    args.limit = row.side === 'short' ? U64 : 1n;
    return PORTFOLIO_COMMANDS.close(site, node, wallet, args, {pool: c});
  }
  if (row.send === 'withdraw' || row.send === 'refresh') return PORTFOLIO_COMMANDS[row.send](site, node, wallet, args, {pool: c});
  return endInstructions(site, node, wallet, row.send, args, c);
}

/** The rows of the wallet's portfolios, each with a command only where it passes now. */
export async function releasedRows(site, node, wallet, {record, context}, rows) {
  const c = {...context, record};
  const [account] = await node.load([c.market]);
  // In a market that ends, the other portfolios have to leave too: anyone can send what names them.
  const blockers = await endBlockers(site, node, c, readMarket(account, c.core));
  const found = [];
  for (const own of rows) {
    const others = blockers.filter(blocker => blocker.portfolio !== own.portfolio);
    let row = own.holding === 'position' && own.market === c.market && others.length ? {...own, blockers: others} : own;
    // In a market that winds down a position is cleared wherever that passes, also one whose loss no refresh takes.
    if (row.holding === 'position' && row.side && row.market === c.market && readMarket(account, c.core).state === 'windDown') {
      row = {...row, send: 'clear', waits: null};
    }
    const refused = reason => ({...row, send: null, waits: waits(reason)});
    if (row.market && row.market !== c.market) {
      found.push(refused('a position in another coin\'s market: run status and the command with that coin\'s configuration'));
    } else if (!row.send) {
      found.push(row);
    } else {
      try {
        const instructions = await tried(site, node, wallet, c, row);
        const [existing] = await node.load([tokenAccountOf(wallet, c.quoteMint)]);
        const create = row.send === 'withdraw' && !existing ? [createTokenAccount(wallet, c.quoteMint)] : [];
        const {code} = await node.simulate([...create, ...instructions], wallet, [row.portfolio]);
        found.push(code === null ? row : refused(`${row.send} is refused now (${code})`));
      } catch (error) {
        if (!error.refused) throw error;
        // A part of the position can be closed: the command stands, with the amount that the pool takes.
        found.push(error.takes > 0n ? {...row, takes: error.takes, waits: waits(error.message)} : refused(error.message));
      }
    }
  }
  return found;
}
