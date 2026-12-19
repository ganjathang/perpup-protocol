#!/usr/bin/env node
// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
/**
 * Generates docs/ERRORS.md and docs/ACCOUNTS.md from the Lean sources of the three PerpUp programs, so the
 * reference cannot drift from the code. `tools/docs/gen-reference.test.mjs` regenerates both files and fails
 * when the committed copies differ.
 *
 * Usage: node tools/docs/gen-reference.mjs [--check]
 *   without flags: rewrites docs/ERRORS.md and docs/ACCOUNTS.md
 *   --check:       exits 1 when either committed file differs from the generated text
 */
import {readFileSync, realpathSync, writeFileSync} from 'node:fs';
import {fileURLToPath} from 'node:url';

const ROOT = new URL('../../', import.meta.url);
const SOURCES = 'protocol/generations/curve-first-1/sources/';
const read = path => readFileSync(new URL(path, ROOT), 'utf8');

/** The three program sources: name, source path, program id role and the error namespace marker. */
export const PROGRAMS = [
  {name: 'Launch', path: `${SOURCES}launch/Launch.lean`, errors: ['/-! ### Errors -/', '/-! ### Fixed formats']},
  {name: 'FEED', path: `${SOURCES}feed/Feed.lean`, errors: ['namespace FErr', 'end FErr']},
  {name: 'Fee splitter', path: `${SOURCES}fee-splitter/FeeSplitter.lean`, errors: ['namespace SErr', 'end SErr']},
];

/**
 * Plain-language meaning of each error, from reading the handler that raises it. Keyed by program and name; the
 * test fails when a code has no entry or an entry names no code, so the table follows the source.
 */
export const MEANINGS = {
  Launch: {
    badState: 'The curve is in the wrong phase for this instruction (for example Buy on a frozen curve, Graduate below the target, Reopen before a freeze, Claim before graduation).',
    badAccount: 'An account is not the one the curve, the generation or the instruction requires (wrong key, owner, size, token mint, token owner, program, or a non-canonical PDA).',
    badAmount: 'The amount is zero, larger than the supply, or the fee and spend exceed the amount sent; or an unknown flag value.',
    slippage: 'The result is below the caller\'s minimum (`minimumShares` or `minimumQuote`).',
    badAccounting: 'A token balance after a transfer is not the expected one; the instruction is rolled back.',
    badEvidence: 'Price evidence or market feed is not a FEED account of this mint in the expected layout, out of bounds, or not the aggregate of the two records passed.',
    staleEvidence: 'Price evidence or market feed is older than the generation allows (signed Devnet slot or Mainnet observation time).',
    sameVenue: 'Both evidence records come from the same venue.',
    priceDisagrees: 'The two venue prices, or their mean and the market feed, differ by more than the agreement band.',
    tooEarly: 'Reopen was sent before 600 seconds of cluster time have passed since the freeze.',
    pendingWithdrawal: 'The curve\'s vault receipt carries a pending withdrawal request, which this generation never creates.',
    dust: 'The payout rounds to zero; resend with flag bit 0 set to burn the shares for nothing on purpose.',
  },
  FEED: {
    badInstruction: 'Unknown opcode or wrong data length.',
    badAccounts: 'Wrong number of accounts, a missing signer or writable flag, or a wrong System or Rent account.',
    sameVenue: 'Both records come from the same venue.',
    disagree: 'The two venue prices differ by more than the agreement band.',
  },
  'Fee splitter': {
    badInstruction: 'Unknown opcode or wrong data length.',
    badAccounts: 'Wrong number of accounts, a duplicate account, or a missing writable flag.',
    badTokenProgram: 'The token program is not classic SPL Token.',
    badCoreProgram: 'The Core program or the market owner is not the generation\'s Core.',
    badMarket: 'The market is not a Core market or its reward recipient is not this splitter PDA.',
    badVault: 'The vault is not owned by the generation\'s Vault program or does not belong to the market.',
    badRecipient: 'The recipient is not the canonical PDA `["fees", market, vault]` with the given bump.',
    badEscrow: 'The escrow is not a plain quote token account owned by the recipient (no delegate, no close authority).',
    badTreasury: 'The treasury account is not a plain quote token account of the compiled treasury owner.',
    accounting: 'A balance after a transfer or deposit is not the expected one; the crank is rolled back.',
  },
};

const between = (text, [start, end]) => {
  const a = text.indexOf(start);
  const b = text.indexOf(end, a + start.length);
  if (a < 0 || b < 0) throw new Error(`section ${start} not found`);
  return text.slice(a, b);
};

/** `abbrev|def name : UInt64 := code  -- comment` lines with codes 800 to 1099 (the PerpUp custom error range). */
export function parseErrors(text) {
  const out = [];
  for (const m of text.matchAll(/^\s*(?:abbrev|def)\s+(\w+)\s*:\s*UInt64\s*:=\s*(\d+)\s*(?:--\s*(.*))?$/gm)) {
    const code = Number(m[2]);
    if (code >= 800 && code < 1100) out.push({code, name: m[1], note: (m[3] ?? '').trim()});
  }
  return out.sort((a, b) => a.code - b.code);
}

/** Built-in Solana program errors the source raises through lean-svm's `Err` namespace. */
export const parseBuiltinErrors = text => [...new Set([...text.matchAll(/\bErr\.(\w+)/g)].map(m => m[1]))].sort();

/** `/-- Op N Name: K accounts, L bytes. -/` entry-point comments of the Launch dispatcher. */
export function parseEntryPoints(text) {
  return [...text.matchAll(/\/-- Op (\d+) ([^:]+): (\d+) accounts?, (\d+) bytes?\. -\//g)]
    .map(m => ({op: Number(m[1]), name: m[2].trim(), accounts: Number(m[3]), bytes: Number(m[4])}));
}

/** Offsets of the curve account: `abbrev OFF_X : UInt64 := N  -- comment`, sorted by offset. */
export function parseOffsets(text, prefix) {
  const re = new RegExp(`^abbrev ${prefix}(\\w+)\\s*:\\s*UInt64\\s*:=\\s*(\\d+)\\s*(?:--\\s*(.*))?$`, 'gm');
  return [...text.matchAll(re)].map(m => ({field: m[1], offset: Number(m[2]), note: (m[3] ?? '').trim()})).sort((a, b) => a.offset - b.offset);
}

/** Fields of a `namespace NS ... end NS` block of `abbrev name : UInt64 := offset  -- comment` lines. */
export function parseNamespace(text, ns) {
  const block = text.match(new RegExp(`namespace ${ns}\\n([\\s\\S]*?)\\nend ${ns}`));
  if (!block) throw new Error(`namespace ${ns} not found`);
  return [...block[1].matchAll(/abbrev\s+(\w+)\s*:\s*UInt64\s*:=\s*(\d+)\s*(?:--\s*(.*))?/g)]
    .map(m => ({field: m[1], offset: Number(m[2]), note: (m[3] ?? '').trim()}));
}

/** Four-byte PDA seed tags: `abbrev TAG_X : UInt32 := 0x... -- "text"`. */
export function parseTags(text) {
  return [...text.matchAll(/^abbrev (\w*TAG\w*)\s*:\s*UInt32\s*:=\s*0x([0-9a-fA-F]+)\s*(?:--\s*(.*))?$/gm)].map(m => {
    const bytes = Buffer.alloc(4);
    bytes.writeUInt32LE(Number.parseInt(m[2], 16));
    return {name: m[1], ascii: bytes.toString('latin1').replace(/\0+$/, ''), note: (m[3] ?? '').replace(/^"[^"]*",?\s*/, '').trim()};
  });
}

/** Accounts the program creates: `createPda payer <account> sysProg rent <owner> <size> <tag> <seed key> <bump>`. */
export function parseCreated(text) {
  return [...text.matchAll(/createPda payer (\w+) sysProg rent (\S+|\(AccountView\.keyPtr \w+\)) (\w+) (\w+) (\(.*?\)|\S+) \w+$/gm)].map(m => ({
    account: m[1], owner: m[2].replace(/^\(AccountView\.keyPtr (\w+)\)$/, '$1').replace(/^program$/, 'this program'), size: m[3], tag: m[4],
    key: m[5].replace(/^\((\w+) \+ \w+\.(\w+)\)$/, '$2 of $1'),
  }));
}

/** A `/-- ... -/` or `/-! ... -/` comment that starts with `marker`, flattened to one line. */
export function commentAfter(text, marker) {
  const at = text.indexOf(marker);
  if (at < 0) throw new Error(`comment ${marker} not found`);
  const end = text.indexOf('-/', at);
  return text.slice(at, end).replace(/\s+/g, ' ').trim();
}

const constant = (text, name) => {
  const m = text.match(new RegExp(`^abbrev ${name}\\s*:\\s*\\w+\\s*:=\\s*(\\S+)`, 'm'));
  if (!m) throw new Error(`${name} not found`);
  return m[1];
};
const cell = s => s.replace(/\|/g, '\\|');
// REUSE-IgnoreStart
const HEADER = text => `<!-- SPDX-License-Identifier: Apache-2.0 -->\n<!-- SPDX-FileCopyrightText: 2026 The PerpUp Authors -->\n<!-- Generated by tools/docs/gen-reference.mjs from the Lean sources; do not edit by hand. -->\n${text}`;
// REUSE-IgnoreEnd

export function renderErrors() {
  let out = '# Error codes\n\nCustom error codes of the three PerpUp programs (generation `curve-first-1`), read from the Lean sources. A failed instruction returns `Custom(<code>)`; nothing it did is kept. Errors of the four upstream Percolator programs (Core, Vault, Matcher, Oracle Adapter) are defined in Percolator Lean at the pinned commit and are not listed here.\n';
  for (const p of PROGRAMS) {
    const text = read(p.path);
    out += `\n## ${p.name}\n\nSource: [\`${p.path}\`](../${p.path})\n\n| Code | Name | Meaning |\n| --- | --- | --- |\n`;
    for (const e of parseErrors(between(text, p.errors))) {
      const meaning = [MEANINGS[p.name]?.[e.name], e.note && `Source: ${e.note}`].filter(Boolean).join(' ');
      out += `| ${e.code} | \`${e.name}\` | ${cell(meaning)} |\n`;
    }
    const builtin = parseBuiltinErrors(text);
    if (builtin.length) out += `\nBuilt-in program errors also raised: ${builtin.map(b => `\`${b}\``).join(', ')} (wrong account count or data length, missing signer).\n`;
  }
  return HEADER(out);
}

const table = (rows, size) => {
  let s = '| Offset | Field | Note |\n| --- | --- | --- |\n';
  for (const r of rows) s += `| ${r.offset} | \`${r.field}\` | ${cell(r.note)} |\n`;
  return size ? `${s}\nSize: ${size} bytes.\n` : s;
};

export function renderAccounts() {
  const launch = read(PROGRAMS[0].path);
  const feed = read(PROGRAMS[1].path);
  const splitter = read(PROGRAMS[2].path);
  let out = '# Accounts, seeds and instructions\n\nRead from the Lean sources of the three PerpUp programs. All integers are little-endian. A PDA `["tag", key]` is derived with the four ASCII bytes of the tag (or the bytes stated) and the 32-byte key as seeds. Account lists use `(W)` for writable and `(S)` for signer.\n';

  out += '\n## Launch\n\n### Instructions\n\n| Op | Instruction | Accounts | Data bytes |\n| --- | --- | --- | --- |\n';
  for (const e of parseEntryPoints(launch)) out += `| ${e.op} | ${e.name} | ${e.accounts} | ${e.bytes} |\n`;
  out += '\nAccount lists, as stated in the source:\n\n';
  for (const [label, marker] of [['Open (op 0)', 'Accounts: 0 payer (W,S), 1 curve'], ['Buy (op 1), shared purchase', 'The purchase shared by all buy forms'],
    ['Buy with evidence (op 1, 12 accounts)', 'Op 1 with 12 accounts'], ['Sell (op 3)', 'Accounts as Buy without evidence'], ['Reopen (op 5)', 'Accounts: 0 curve (W). Permissionless'],
    ['Graduate (op 6)', 'Account array indices: 0 payer'], ['Claim (op 7)', 'Accounts: 0 holder (S), 1 curve (W)']]) {
    out += `- **${label}.** ${cell(commentAfter(launch, marker).replace(/^\/-[-!]\s*/, ''))}\n`;
  }
  out += `\n### Curve account\n\nOwner: the Launch program. PDA \`["curv", Mainnet mint]\`. Magic \`${constant(launch, 'CURVE_MAGIC')}\` ("PUCURVE1"). Phases: 0 Open, 1 Frozen, 2 Graduated.\n\n`;
  out += table(parseOffsets(launch, 'OFF_'), constant(launch, 'CURVE_SIZE'));
  out += '\n### Accounts the Launch creates\n\n| Account | Owner program | Size constant | Seed tag | Seed key |\n| --- | --- | --- | --- | --- |\n';
  for (const c of parseCreated(launch)) out += `| \`${c.account}\` | ${c.owner} | \`${c.size}\` | \`${c.tag}\` | \`${c.key}\` |\n`;
  out += '\nThe Launch derives every account above with its own program id. Graduate also checks two PDAs of other programs: the oracle authority `["orac", adapter state]` of the Oracle Adapter and the vault authority `["pvlt", vault]` of the Vault. The market\'s `rewardRecipient` is the fee splitter\'s PDA `["fees", market, vault]`.\n';
  out += '\n### Seed tags\n\n| Constant | ASCII | Note |\n| --- | --- | --- |\n';
  for (const t of parseTags(launch)) out += `| \`${t.name}\` | \`${t.ascii}\` | ${cell(t.note)} |\n`;

  out += '\n## FEED\n\n### Instructions\n\n';
  out += `${cell(commentAfter(feed, 'Instructions (byte 0 of data').replace(/-\/$/, ''))}\n`;
  out += '\n### Signed observation message (256 bytes)\n\nBytes 0 to 15 are the domain tag `PERPUP_FEED_OBS1`.\n\n' + table(parseNamespace(feed, 'MsgOff'));
  out += `\n### Evidence record\n\nOwner: FEED. PDA \`["ev" + venue id (u16), mint]\`. Magic \`${constant(feed, 'RECORD_MAGIC')}\` ("PUEVID02").\n\n` + table(parseNamespace(feed, 'RecOff'), constant(feed, 'RECORD_SIZE'));
  out += `\n### Market feed\n\nOwner: FEED. PDA \`["mfed", mint]\`. Pyth \`PriceUpdateV2\` layout in its first 134 bytes (price at 73, confidence at 81, exponent at 89, publish time at 93, posted slot at 125), then the source binding:\n\n` + table(parseNamespace(feed, 'FeedSrc'), constant(feed, 'FEED_SIZE'));

  out += '\n## Fee splitter\n\n';
  out += `${cell(commentAfter(splitter, 'Accounts (11, fixed order').replace(/-\/$/, ''))}\n`;
  out += '\nThe splitter has no state account. Its recipient PDA is `["fees", market, vault]` of the splitter program; the escrow it pays LP capital from is the Launch PDA `["sesc", curve]`, a quote token account whose token owner is that recipient.\n';
  return HEADER(out);
}

export const OUTPUTS = {'docs/ERRORS.md': renderErrors, 'docs/ACCOUNTS.md': renderAccounts};

const IS_MAIN = (() => { try { return Boolean(process.argv[1]) && realpathSync(process.argv[1]) === realpathSync(fileURLToPath(import.meta.url)); } catch { return false; } })();
if (IS_MAIN) {
  const check = process.argv.includes('--check');
  let stale = 0;
  for (const [path, render] of Object.entries(OUTPUTS)) {
    const text = render();
    const file = fileURLToPath(new URL(path, ROOT));
    if (check) {
      let current = '';
      try { current = readFileSync(file, 'utf8'); } catch { /* missing counts as stale */ }
      if (current !== text) { console.error(`${path} is out of date: run node tools/docs/gen-reference.mjs`); stale += 1; }
    } else writeFileSync(file, text);
  }
  if (check && stale === 0) console.log('reference docs are up to date');
  process.exit(stale ? 1 : 0);
}
