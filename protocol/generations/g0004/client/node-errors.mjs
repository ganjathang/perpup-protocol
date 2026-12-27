// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// What a holder is told when the node does not answer a request: the method, the status or code, which of the named
// nodes, and what to do. The node's own words and its address are not repeated: they can carry an access key.
import {RpcError} from '../../../../client/lib/solana.mjs';

const UNKNOWN = 'This says nothing about what the wallet holds.';

/** Every failed request of `connection` carries its method and the option that named the node. */
export function withRole(connection, option) {
  const call = connection.call?.bind(connection);
  if (!call) return connection;
  connection.call = async (method, params) => {
    try { return await call(method, params); } catch (error) {
      // What is not an answer of the node is a failed connection or a reply that cannot be read.
      const failure = error instanceof RpcError ? error : new RpcError(method, {message: 'no readable answer'});
      throw Object.assign(failure, {method, option});
    }
  };
  return connection;
}

/** The error of a run, with what to do where it is the node's failure; every other error is returned as it is. */
export function explainNode(error) {
  if (!(error instanceof RpcError)) return error;
  const {method = error.message.split(':')[0], option = '--rpc', rpc} = error;
  const status = Number(/^HTTP (\d{3})$/.exec(rpc?.message)?.[1]) || null;
  const code = Number.isInteger(rpc?.code) ? rpc.code : null;
  const what = status ? `HTTP ${status}` : code !== null ? `error ${code}` : 'no readable answer';
  const elsewhere = `name another node with ${option}`;
  let advice;
  if (status === 429 || code === 429) advice = `The node limits requests. Wait a minute and run the same command again, or ${elsewhere}.`;
  else if (status === 401) advice = `The node refuses access. Check the address given with ${option}, or ${elsewhere}.`;
  else if (method === 'getProgramAccounts' && status === 403) {
    advice = `The node did not list accounts: it may not offer the listing, or not allow this access. Check the access in the address `
      + `given with ${option}, or give ${option} a node that answers getProgramAccounts.`;
  } else if (method === 'getProgramAccounts') {
    advice = `The node did not list accounts, which the client needs to find holdings. Give ${option} a node that answers `
      + 'getProgramAccounts, another public one or your own.';
  } else if (status === 403) advice = `The node refuses access. Check the address given with ${option}, or ${elsewhere}.`;
  else advice = `Check the address given with ${option} and run the same command again, or ${elsewhere}.`;
  return new Error(`${method} at ${option}: ${what}\n${advice} ${UNKNOWN}`);
}
