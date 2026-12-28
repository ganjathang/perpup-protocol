// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

import {setTimeout} from 'node:timers/promises';

export const READ_LIMIT = 50;
const WINDOW_MS = 10_000;
const LIMITS = {getProgramAccounts: 10, getMultipleAccounts: 50};
const limited = new WeakSet();

/** Counts RPC calls when dispatched, including simulations, journal reads and both named nodes. */
export function publicRpcBudget({now = () => performance.now(), wait = setTimeout} = {}) {
  const all = [];
  const methods = new Map(Object.entries(LIMITS).map(([method, limit]) => [method, {limit, sent: []}]));
  const next = (sent, limit, time) => {
    while (sent.length && time - sent[0] >= WINDOW_MS) sent.shift();
    return sent.length >= limit ? sent[0] + WINDOW_MS - time : 0;
  };
  return async method => {
    const calls = methods.get(method);
    for (;;) {
      const time = now();
      const delay = Math.max(next(all, 250, time), calls ? next(calls.sent, calls.limit, time) : 0);
      if (delay === 0) {
        all.push(time);
        calls?.sent.push(time);
        return;
      }
      await wait(Math.ceil(delay));
    }
  };
}

export function limitRpc(connection, budget) {
  if (limited.has(connection)) return connection;
  const call = connection.call?.bind(connection);
  if (call) {
    connection.call = async (method, params) => {
      await budget(method);
      return call(method, params);
    };
    limited.add(connection);
  }
  return connection;
}
