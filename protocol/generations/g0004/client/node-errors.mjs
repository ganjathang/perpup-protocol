// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// What a holder is told when the node does not answer a request: that nothing is known of the wallet, and what to do.
// An answer that did not come is never read as an empty one.
import {RpcError} from '../../../../client/lib/solana.mjs';

const LIMITED = /HTTP 429\b|too many requests|rate limit/i;
const UNKNOWN = 'This says nothing about what the wallet holds.';

/** The error of a run, with what to do where it is the node's refusal; every other error is returned as it is. */
export function explainNode(error) {
  if (!(error instanceof RpcError)) return error;
  let advice;
  if (error.rpc?.code === 429 || LIMITED.test(error.message)) {
    advice = `The node limits requests. ${UNKNOWN} Wait a minute and run the same command again, or name another node with --rpc.`;
  } else if (error.message.startsWith('getProgramAccounts:')) {
    advice = `The node did not list accounts, which the client needs to find holdings. ${UNKNOWN} Run the same command with `
      + '--rpc and a node that answers getProgramAccounts, another public one or your own.';
  } else {
    advice = `The node did not answer. ${UNKNOWN} Run the same command again, or name another node with --rpc.`;
  }
  return new Error(`${error.message}\n${advice}`, {cause: error});
}
