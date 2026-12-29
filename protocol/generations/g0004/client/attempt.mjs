// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// What a command does with every step in front of it that anyone may send: a price update, a refresh of a portfolio. No
// holding is said to wait before the transaction with these steps was simulated and refused.

/**
 * `instructions` behind those `refreshes` that the node takes now, one after the other. Where the whole is refused, the
 * instructions alone are tried too. `{code, accounts, instructions}`: the refusal or null, the accounts at `addresses`
 * behind the transaction, and what to send.
 */
export async function withRefreshes(node, payer, refreshes, instructions, addresses = [], first = []) {
  const taken = [...first];
  for (const refresh of refreshes) {
    if ((await node.simulate([...taken, refresh], payer, [])).code === null) taken.push(refresh);
  }
  const whole = [...taken, ...instructions];
  const tried = await node.simulate(whole, payer, addresses);
  if (tried.code === null || !taken.length) return {...tried, instructions: whole};
  // Without the refreshes: a refused one must not stand in the way.
  const alone = await node.simulate(instructions, payer, addresses);
  return alone.code === null ? {...alone, instructions} : {...tried, instructions: whole};
}
