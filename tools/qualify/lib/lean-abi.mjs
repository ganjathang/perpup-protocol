// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
/**
 * ABI facts of the upstream Lean sources and their comparison.
 *
 * `extractFacts` turns upstream source files into a flat map `key -> value`:
 *   <module>:<Namespace>.<NAME>          a constant (`def` or `abbrev` with a type and a one-line value), numbers normalised
 *   <module>:struct.<Struct>.<field>     `type@offset` of an `svm_struct` field (account layouts)
 *   <module>:size.<Struct>               a size stated as `Struct.size = N`
 *   <module>:dispatch.<opExpr>           the handler an opcode expression routes to (`if op == X then handler`)
 *   <module>:opcode.<n>                  the same by number, with `IxOp.*` resolved through the constants
 *   <module>:handler.<name>              SHA-256 of the whitespace- and comment-normalised text of `def <name>`
 *   <module>:closure.<name>              SHA-256 over the text of a handler and of every `def` of the ABI surface it names, transitively
 *                                        (helpers, constants, other handlers' parsers): any change to code a call can reach
 *   <module>:wire.<name>                 the wire contract of a handler (or `unpack`): instruction-data length checks and reads
 *                                        (`u64@9`), the account count, the order and names of the accounts it takes, the signer
 *                                        and writable checks, and the `unpack` helpers it calls (their contract is appended)
 * Modules are `layout`, `accounts`, `core`, `adapter`, `matcher`, `vault` (see MODULE_FILES). `accounts:accounts.<Name>` is the
 * normalised text of an `svm_accounts` declaration: the ordered accounts of an instruction with their signer, writable,
 * owner, size and magic constraints. The text of a handler's helpers is
 * not part of its fingerprint; the compiled executables and the LiteSVM tests cover behaviour.
 */
import {createHash} from 'node:crypto';

/** Upstream paths that define the ABI PerpUp depends on, by module tag. A directory entry covers its `.lean` files. */
export const MODULE_FILES = Object.freeze({
  layout: ['Percolator/Layout.lean'],
  accounts: ['Percolator/TypedAccounts.lean'],
  core: ['Percolator/Core/'],
  adapter: ['Percolator/OracleAdapter.lean'],
  matcher: ['Percolator/OracleAmmMatcher.lean'],
  vault: ['Percolator/PercolatorVault.lean'],
});

/** Module tag of an upstream path, or null when the file is not part of the ABI surface. */
export function moduleOf(path) {
  for (const [tag, entries] of Object.entries(MODULE_FILES)) {
    if (entries.some(e => (e.endsWith('/') ? path.startsWith(e) && path.endsWith('.lean') : path === e))) return tag;
  }
  return null;
}

/** Replaces block (nesting) and line comments by spaces, keeping line structure. */
export function stripComments(text) {
  let out = '';
  let depth = 0;
  for (let i = 0; i < text.length; i += 1) {
    const two = text.slice(i, i + 2);
    if (two === '/-') { depth += 1; i += 1; out += '  '; continue; }
    if (depth > 0 && two === '-/') { depth -= 1; i += 1; out += '  '; continue; }
    if (depth > 0) { out += text[i] === '\n' ? '\n' : ' '; continue; }
    if (two === '--') { while (i < text.length && text[i] !== '\n') i += 1; out += '\n'; continue; }
    out += text[i];
  }
  return out;
}

const NUMBER = /^(0x[0-9a-fA-F_]+|\d[\d_]*)$/;
/** A numeric literal as its decimal string (`n:123`); any other expression as whitespace-collapsed text. */
export function normalizeValue(text) {
  const t = text.trim().replace(/\s+/g, ' ');
  if (NUMBER.test(t)) return `n:${BigInt(t.replace(/_/g, '')).toString()}`;
  return t;
}

const sha = text => createHash('sha256').update(text).digest('hex');
const DEF = /^\s*(?:private\s+|protected\s+)?(?:@\[[^\]]*\]\s*)?(def|abbrev)\s+([A-Za-z_][\w.']*)\s*:\s*([^:=]+?)\s*:=\s*(\S.*)$/;
const NAMESPACE = /^\s*namespace\s+([\w.]+)\s*$/;
const END = /^\s*end(?:\s+([\w.]+))?\s*$/;
const SECTION = /^\s*section(?:\s+[\w.]+)?\s*$/;
const ACCOUNTS = /^\s*svm_accounts\s+(\w+)\b/;
const STRUCT = /^\s*svm_struct\s+(\w+)\s+where\s*$/;
const FIELD = /^\s+(\w+)\s*:\s*(\w+)\s*@\s*(\d+)\s*$/;
const ANY_DEF = /^\s*(?:private\s+|protected\s+)?(?:@\[[^\]]*\]\s*)?(?:def|abbrev)\s+([A-Za-z_][\w.']*)/;
const FUNCTION = /^(?:private\s+)?(?:@\[[^\]]*\]\s*)?def\s+(handle\w*|dispatch|unpack)\b/;
const TOP_LEVEL = /^(?:def|theorem|lemma|namespace|end|section|structure|inductive|instance|abbrev|private|@\[|open|import|svm_struct|\/-)/;

/** Facts of one source file (constants, struct fields, sizes, dispatch arms, handler fingerprints). */
export function extractFileFacts(module, source, defs = null) {
  const facts = new Map();
  const text = stripComments(source);
  const lines = text.split('\n');
  const stack = [];
  const qualified = name => [...stack.filter(Boolean), name].join('.');
  let struct = null;
  for (let i = 0; i < lines.length; i += 1) {
    const line = lines[i];
    const ns = NAMESPACE.exec(line);
    if (ns) { stack.push(ns[1]); struct = null; continue; }
    if (SECTION.test(line)) { stack.push(''); continue; }
    const end = END.exec(line);
    if (end) { stack.pop(); struct = null; continue; }
    const st = STRUCT.exec(line);
    if (st) { struct = st[1]; continue; }
    const acc = ACCOUNTS.exec(line);
    if (acc) {
      let j = i;
      while (j + 1 < lines.length && lines[j + 1].trim() !== '') j += 1;
      facts.set(`${module}:accounts.${qualified(acc[1])}`, lines.slice(i, j + 1).join(' ').replace(/\s+/g, ' ').trim());
      i = j;
      continue;
    }
    const field = struct ? FIELD.exec(line) : null;
    if (field) { facts.set(`${module}:struct.${struct}.${field[1]}`, `${field[2]}@${field[3]}`); continue; }
    if (line.trim() !== '') struct = null;
    const def = DEF.exec(line);
    if (def && !/\bfun\b/.test(def[4])) facts.set(`${module}:${qualified(def[2])}`, `${def[3].trim()}=${normalizeValue(def[4])}`);
    const anyDef = ANY_DEF.exec(line);
    if (anyDef && defs) defs.set(`${module}:${qualified(anyDef[1])}`, bodyFrom(lines, i));
    const fn = FUNCTION.exec(line);
    if (fn) {
      const name = fn[1] === 'unpack' ? qualified('unpack') : fn[1];
      const body = bodyFrom(lines, i);
      facts.set(`${module}:handler.${name}`, sha(body));
      facts.set(`${module}:wire.${name}`, wireSchema(body));
    }
  }
  for (const m of text.matchAll(/\b([A-Z]\w*)\.size\s*=\s*(\d+)\b/g)) facts.set(`${module}:size.${m[1]}`, `n:${m[2]}`);
  for (const arm of dispatchArms(text)) facts.set(`${module}:dispatch.${arm.op}`, arm.handler);
  return facts;
}

/** The normalised text of the `def` starting at line `i` of `lines`, up to the next top-level item. */
export function bodyFrom(lines, i) {
  let j = i + 1;
  while (j < lines.length && !(TOP_LEVEL.test(lines[j]) && lines[j] !== '')) j += 1;
  return lines.slice(i, j).join(' ').replace(/\s+/g, ' ').trim();
}

/**
 * The wire contract visible in the text of a handler: what it requires of the instruction data and the accounts, in
 * source order. Helpers other than `unpack` functions are not followed.
 */
export function wireSchema(body) {
  const items = [];
  const re = /\bix\.len\s*(==|>=|<=|<|>)\s*(\d+)|\bload(U8|U16|U32|U64)\s+ix\.ptr\s+(\d+)|\bix\.ptr\s*\+\s*(\d+)|\bammOptIxU64\s+ix\s+(\d+)\s+(\d+)|\bn\s*(>=|==)\s*(\d+)|\b(\w+)\s*←\s*AccountView\.nextCursor\b|\b(?:isSigner|requireSigner)\s+(\w+)|\b(?:isWritable|requireWritable)\s+(\w+)|([A-Z][\w.]*\.unpack)\b/g;
  for (const m of body.matchAll(re)) {
    if (m[1]) items.push(`len${m[1]}${m[2]}`);
    else if (m[3]) items.push(`${m[3].toLowerCase()}@${m[4]}`);
    else if (m[5]) items.push(`ptr+${m[5]}`);
    else if (m[6]) items.push(`opt64@${m[6]}/${m[7]}`);
    else if (m[8]) items.push(`accounts${m[8]}${m[9]}`);
    else if (m[10]) items.push(`account:${m[10]}`);
    else if (m[11]) items.push(`signer:${m[11]}`);
    else if (m[12]) items.push(`writable:${m[12]}`);
    else if (m[13]) items.push(`unpack:${m[13]}`);
  }
  return items.join(';');
}

/** `[{op, handler}]` from `if|else if op == X then handler` chains inside `def dispatch`. */
export function dispatchArms(text) {
  const start = text.search(/^def dispatch\b/m);
  if (start === -1) return [];
  const rest = text.slice(start);
  const stop = rest.search(/^def entrypoint\b/m);
  const block = stop === -1 ? rest : rest.slice(0, stop);
  const arms = [];
  for (const m of block.matchAll(/\bop\s*==\s*([\w.]+)\s+then\s+([A-Za-z_][\w.]*)/g)) {
    const op = NUMBER.test(m[1]) ? String(BigInt(m[1].replace(/_/g, ''))) : m[1];
    arms.push({op, handler: m[2]});
  }
  return arms;
}

/**
 * Facts of a whole upstream checkout given as `{path -> source}` (only ABI-surface paths are read). Adds the by-number
 * `opcode.<n>` facts: a literal opcode stays as is, `IxOp.name` is resolved through the layout constants.
 */
export function extractFacts(files) {
  const facts = new Map();
  const defs = new Map();
  for (const [path, source] of Object.entries(files)) {
    const module = moduleOf(path);
    if (!module) continue;
    for (const [k, v] of extractFileFacts(module, source, defs)) facts.set(k, v);
  }
  for (const [name, closure] of closures(facts, defs)) facts.set(name, closure);
  resolveUnpackWires(facts);
  for (const [key, handler] of [...facts]) {
    const m = /^(\w+):dispatch\.(.+)$/.exec(key);
    if (!m) continue;
    const [, module, op] = m;
    let number = op;
    if (!/^\d+$/.test(op)) {
      const constant = [...facts].find(([k]) => k.startsWith('layout:') && k.endsWith(`.${op}`) || k === `layout:${op}`);
      const value = constant?.[1].split('=n:')[1];
      if (value === undefined) continue;
      number = value;
    }
    facts.set(`${module}:opcode.${number}`, handler);
  }
  return facts;
}

const IDENT = /[A-Za-z_][\w.']*/g;
const MAX_CLOSURE = 400;

/**
 * `closure.<handler>` facts: for every `handler.<name>` fact, the SHA-256 over the sorted texts of the handler and of every
 * `def` whose simple name a body in the set mentions, transitively. Names are matched by their last segment across the
 * whole ABI surface, which over-approximates (a change to an unrelated def of the same name is reported too).
 */
export function closures(facts, defs) {
  const bySimple = new Map();
  for (const [key, body] of defs) {
    const simple = key.slice(key.indexOf(':') + 1).split('.').pop();
    if (!bySimple.has(simple)) bySimple.set(simple, []);
    bySimple.get(simple).push([key, body]);
  }
  const out = new Map();
  for (const key of facts.keys()) {
    const m = /^(\w+):handler\.(.+)$/.exec(key);
    if (!m) continue;
    const [, module, name] = m;
    const roots = [...defs].filter(([k]) => k.startsWith(`${module}:`) && k.split('.').pop() === name.split('.').pop());
    const seen = new Map(roots);
    const queue = [...roots];
    while (queue.length > 0 && seen.size < MAX_CLOSURE) {
      const [, body] = queue.pop();
      for (const token of new Set(body.match(IDENT) ?? [])) {
        for (const entry of bySimple.get(token.split('.').pop()) ?? []) {
          if (!seen.has(entry[0])) { seen.set(entry[0], entry[1]); queue.push(entry); }
        }
      }
    }
    out.set(`${module}:closure.${name}`, `${seen.size}:${sha([...seen].sort(([a], [b]) => a.localeCompare(b)).map(([k, b]) => `${k}\0${b}`).join('\n'))}`);
  }
  return out;
}

/** Appends the wire contract of each `unpack` helper a handler names (matched by dotted suffix) to the handler's own. */
function resolveUnpackWires(facts) {
  const unpackers = [...facts].filter(([k]) => /:wire\..*\.unpack$/.test(k));
  const accountDecls = [...facts].filter(([k]) => /^\w+:accounts\./.test(k));
  for (const [key, wire] of [...facts]) {
    if (!key.includes(':wire.') || !wire.includes('unpack:')) continue;
    const resolved = wire.replace(/unpack:([\w.]+)/g, (_, name) => {
      const declared = name.replace(/\.unpack$/, '');
      const hits = [...unpackers.filter(([k]) => k.endsWith(`.${name}`) || k.endsWith(`wire.${name}`)),
        ...accountDecls.filter(([k]) => k.endsWith(`.${declared}`))];
      return `unpack:${name}{${hits.map(([, w]) => w).sort().join('|')}}`;
    });
    facts.set(key, resolved);
  }
}

/** `[{key, change, before, after}]` between two fact maps, sorted by key. */
export function diffFacts(before, after) {
  const out = [];
  for (const key of new Set([...before.keys(), ...after.keys()])) {
    const b = before.get(key);
    const a = after.get(key);
    if (b === a) continue;
    out.push({key, change: b === undefined ? 'added' : a === undefined ? 'removed' : 'changed', before: b ?? null, after: a ?? null});
  }
  return out.sort((x, y) => x.key.localeCompare(y.key));
}

/**
 * Upstream facts that source files of PerpUp name: `files` is `{path -> text}` of PerpUp Lean sources. A fact is used
 * when a token equals its qualified name or a dotted suffix of it with at least two segments, or its bare name when
 * that is an UPPER_CASE constant (`MAGIC_DEX`). Returns `{key -> [paths]}`.
 */
export function usedByPerpUp(facts, files) {
  const tokens = new Map();
  for (const [path, text] of Object.entries(files)) {
    for (const t of new Set(stripComments(text).match(/[A-Za-z_][\w.']*/g) ?? [])) {
      if (!tokens.has(t)) tokens.set(t, []);
      tokens.get(t).push(path);
    }
  }
  const used = {};
  for (const key of facts.keys()) {
    const name = key.slice(key.indexOf(':') + 1);
    const candidates = new Set();
    const field = /^struct\.(\w+)\.(\w+)$/.exec(name);
    if (field) {
      for (const accessor of [field[2], `${field[2]}Off`, `get_${field[2]}`, `set_${field[2]}`, `ptr_${field[2]}`, `require_${field[2]}`, `store_${field[2]}`]) candidates.add(`${field[1]}.${accessor}`);
    }
    if (/^(?:size|dispatch|opcode|handler|wire)\./.test(name)) {
      const size = /^size\.(\w+)$/.exec(name);
      if (size) candidates.add(`${size[1]}.size`);
      else continue;
    }
    if (field || /^size\./.test(name)) {
      const paths = new Set();
      for (const c of candidates) for (const p of tokens.get(c) ?? []) paths.add(p);
      if (paths.size > 0) used[key] = [...paths].sort();
      continue;
    }
    const parts = name.split('.');
    for (let i = 0; i < parts.length - 1; i += 1) candidates.add(parts.slice(i).join('.'));
    if (/^[A-Z][A-Z0-9_]+$/.test(parts[parts.length - 1])) candidates.add(parts[parts.length - 1]);
    const paths = new Set();
    for (const c of candidates) for (const p of tokens.get(c) ?? []) paths.add(p);
    if (paths.size > 0) used[key] = [...paths].sort();
  }
  return used;
}

/**
 * Evaluates the dependency catalog against two fact maps.
 *
 * Catalog entry: `{id, key, kind, expected, usedBy}`.
 *   kind `value`    PerpUp hard-codes `expected`; the key must equal it at both pins.
 *   kind `opcode`   `expected` is the handler name the opcode must route to (`key` is `<module>:opcode.<n>`).
 *   kind `closure`  PerpUp calls this handler (key `<module>:closure.<name>`); a changed closure is a review item: not
 *                   breaking by itself, but the caller must acknowledge it.
 *   kind `wire`     the wire contract of a called handler (key `<module>:wire.<name>`); any change is breaking.
 * Returns `{breaking, review, catalogErrors, touched}`:
 *   breaking       a depended-on value, opcode route or struct field that changed, vanished or differs from `expected`
 *   review         a called handler whose text changed
 *   catalogErrors  entries that do not hold at the baseline pin (the catalog is stale, not the candidate)
 *   touched        every depended-on key that changed in any way
 */
export function evaluateCatalog(catalog, before, after, autoUsed = {}) {
  const breaking = [];
  const review = [];
  const catalogErrors = [];
  const touched = [];
  const entries = [...catalog];
  for (const key of Object.keys(autoUsed)) {
    if (!entries.some(e => e.key === key)) entries.push({id: `auto:${key}`, key, kind: 'value', expected: null, usedBy: autoUsed[key], auto: true});
  }
  for (const e of entries) {
    const b = before.get(e.key);
    const a = after.get(e.key);
    const normalizedExpected = e.expected === null || e.expected === undefined ? null : normalizeValue(String(e.expected));
    const matches = value => value !== undefined && (normalizedExpected === null || valueMatches(e.kind, value, normalizedExpected));
    if (!e.auto && !matches(b)) catalogErrors.push({id: e.id, key: e.key, expected: normalizedExpected, atBaseline: b ?? null});
    if (b === a) {
      if (!e.auto && a !== undefined && !matches(a)) breaking.push(describe(e, b, a, 'differs from the value PerpUp assumes'));
      continue;
    }
    touched.push({id: e.id, key: e.key, before: b ?? null, after: a ?? null});
    if (e.kind === 'closure') review.push(describe(e, b, a, 'code reachable from a called handler changed'));
    else breaking.push(describe(e, b, a, a === undefined ? 'removed upstream' : 'changed upstream'));
  }
  return {breaking, review, catalogErrors, touched};
}

function valueMatches(kind, value, expected) {
  if (kind === 'opcode') return value === expected || value.endsWith(`.${expected}`);
  if (kind === 'closure') return true;
  const raw = value.includes('=') ? value.slice(value.lastIndexOf('=') + 1) : value;
  return raw === expected || value === expected;
}

const describe = (e, before, after, why) => ({id: e.id, key: e.key, why, before: before ?? null, after: after ?? null, usedBy: e.usedBy ?? []});
