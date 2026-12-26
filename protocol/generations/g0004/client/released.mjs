// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The way out of the released line's pool towards this line's: a redemption there, built with that line's client,
// before `request-deposit` here. Its records and accounts differ from this line's, so they are read with its layouts.
import {decodeAccount} from '../../g0003/client/accounts.mjs';
import {lotAddress, lpRequestAddress, poolAddresses} from '../../g0003/client/addresses.mjs';
import * as lp from '../../g0003/client/instructions/lp.mjs';

export const RELEASED_COMMANDS = ['request-redeem', 'execute', 'cancel', 'collect'];

/** The pool record of the released line at `key`, or null when the account is none. */
export function readReleasedPool(account, wrapper) {
  if (account?.owner !== wrapper || account.data.subarray(0, 8).toString('latin1') !== 'PUPOOL02') return null;
  return decodeAccount('pool', account.data);
}

export async function releasedInstructions(site, node, wallet, command, args, record, poolKey) {
  if (!RELEASED_COMMANDS.includes(command)) throw new Error(`a pool of the released line is left with ${RELEASED_COMMANDS.join(', ')}; `
    + 'everything else is that line\'s client');
  const at = poolAddresses(site.wrapper, site.adapterProgram, site.mint, site.epoch);
  const c = {...record, pool: poolKey, wrapper: site.wrapper, core: site.core, dex: site.dex, vault: site.vault, quoteMint: site.quoteMint,
    tokenProgram: site.tokenProgram, rewardRecipient: at.rewardRecipient};
  const {userQuote, userShares, held, nonce = 0} = args;
  if (command === 'request-redeem') {
    const base = await node.rent(0);
    return [lp.requestRedeem(c, {user: wallet, userQuote, userShares, shares: args.shares ?? held, minOut: args.minOut ?? 0n,
      flags: args.flags ?? 1, lot: args.lot ?? 0, nonce, maxForfeit: args.maxForfeit ?? (1n << 64n) - 1n, rentBase: base,
      rentPerByte: await node.rent(1) - base})];
  }
  const request = lpRequestAddress(site.wrapper, poolKey, wallet, nonce);
  const [account] = await node.load([request]);
  if (account?.owner !== site.wrapper) throw new Error('there is no such request');
  const found = decodeAccount('lpRequest', account.data);
  if (command === 'collect') return [lp.collectRequest(c, {owner: wallet, request, quoteAccount: userQuote, shareAccount: userShares})];
  const lot = lp.reservesLot(found) ? lotAddress(site.wrapper, poolKey, found.user, found.lot) : null;
  return [command === 'execute' ? lp.executeLpRequest(c, {payer: wallet, request, record: found, lot})
    : lp.cancelLpRequest(c, {caller: wallet, request, record: found, lot})];
}
