// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
// Append-only journal of signed packets. A packet is written and fsynced BEFORE it is sent; afterwards only
// status lines are appended. On restart every unresolved packet is reconciled by its signature: it is
// rebroadcast byte for byte while its blockhash can still land, and abandoned only once a successful status
// lookup returns nothing after the blockhash expired. Nothing is ever re-signed.
import {closeSync, existsSync, fsyncSync, openSync, readFileSync, writeSync} from 'node:fs';

export const TERMINAL = new Set(['landed', 'failed', 'expired']);

/** Folds journal lines into packets by id, with their latest status. Malformed lines stop the service. */
export function foldJournal(text) {
  const packets = new Map();
  text.split('\n').forEach((line, i) => {
    if (line.trim() === '') return;
    let entry;
    try { entry = JSON.parse(line); } catch { throw new Error(`journal line ${i + 1} is not JSON`); }
    if (entry.kind === 'packet') {
      if (packets.has(entry.id)) throw new Error(`journal line ${i + 1} repeats packet ${entry.id}`);
      for (const k of ['id', 'mint', 'signature', 'wire']) if (typeof entry[k] !== 'string') throw new Error(`journal line ${i + 1} lacks ${k}`);
      if (!Number.isSafeInteger(entry.lastValidBlockHeight)) throw new Error(`journal line ${i + 1} lacks lastValidBlockHeight`);
      packets.set(entry.id, {...entry, status: 'journaled'});
    } else if (entry.kind === 'status') {
      const packet = packets.get(entry.id);
      if (!packet) throw new Error(`journal line ${i + 1} updates unknown packet ${entry.id}`);
      if (TERMINAL.has(packet.status)) throw new Error(`journal line ${i + 1} updates terminal packet ${entry.id}`);
      packet.status = entry.status;
      packet.detail = entry.detail;
    } else {
      throw new Error(`journal line ${i + 1} has unknown kind`);
    }
  });
  return packets;
}

/**
 * What to do with an unresolved packet given one successful getSignatureStatuses value (`status`, null when
 * the cluster knows no such signature), the finalized block height and whether the lookup's context was current. RPC failures never reach this
 * function: the caller keeps the packet pending and asks again.
 */
export function reconcileDecision(packet, status, finalizedBlockHeight, lookupCurrent = true) {
  if (status) {
    if (status.confirmationStatus !== 'finalized') return 'pending';
    return status.err ? 'failed' : 'landed';
  }
  // Absence is declared only when the finalized height (read BEFORE the lookup) is past the packet's last valid
  // height and the lookup itself ran at a context at least as new as the finalized slot read before it.
  if (finalizedBlockHeight > packet.lastValidBlockHeight) return lookupCurrent ? 'expired' : 'pending';
  return 'rebroadcast';
}

export function openJournal(path) {
  const packets = existsSync(path) ? foldJournal(readFileSync(path, 'utf8')) : new Map();
  const fd = openSync(path, 'a', 0o600);
  const write = entry => {
    writeSync(fd, JSON.stringify(entry) + '\n');
    fsyncSync(fd);
  };
  return {
    packets,
    unresolved: mint => [...packets.values()].filter(p => !TERMINAL.has(p.status) && (mint === undefined || p.mint === mint)),
    recordPacket(packet) {
      if (packets.has(packet.id)) throw new Error(`packet ${packet.id} already journaled`);
      write({kind: 'packet', ...packet});
      packets.set(packet.id, {...packet, status: 'journaled'});
    },
    recordStatus(id, status, detail) {
      const packet = packets.get(id);
      if (!packet || TERMINAL.has(packet.status)) throw new Error(`cannot update packet ${id}`);
      write({kind: 'status', id, status, ...(detail === undefined ? {} : {detail}), at: new Date().toISOString()});
      packet.status = status;
      packet.detail = detail;
    },
    close: () => closeSync(fd),
  };
}
