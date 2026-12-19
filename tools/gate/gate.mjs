#!/usr/bin/env node
// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
/**
 * Privacy and hygiene gate for an exported source tree.
 *
 * Scans every file below a root directory and reports each hit as `file:line: [rule] message`. A hit fails the
 * gate unless an exact waiver in the configuration names its file, rule and matched text. The rules cover
 * personal names (compared as SHA-256 hashes of lowercase word tokens, so the configuration never spells
 * them), e-mail addresses, home-directory and temporary paths, host names, API keys and URL credentials,
 * Ed25519 secret keys (base58 keypairs and JSON byte arrays), forbidden file names (environment files, key
 * files, journals, logs), receipts with absolute paths, binary and non-UTF-8 files, oversized files, CRLF line
 * ends, TODO notes naming people or sessions, links to private resources, configurable deny words, missing
 * licence and copyright statements (SPDX header or REUSE.toml annotation), and relative imports or Markdown links that do
 * not resolve inside the tree.
 *
 * Usage: node gate.mjs <root> [--config <json>]... [--quiet]
 * Exit status: 0 when no unwaived hit remains, 1 otherwise, 2 on a usage error.
 */
import {createHash, createPrivateKey, createPublicKey} from 'node:crypto';
import {existsSync, lstatSync, readdirSync, readFileSync, realpathSync} from 'node:fs';
import {hostname} from 'node:os';
import {join, posix, relative, sep} from 'node:path';
import {fileURLToPath} from 'node:url';

const SLASH = '/';
// Built from pieces so this file never contains the literal paths it searches for.
const HOME_ROOTS = ['Users', 'home'].map(part => SLASH + part + SLASH);
const BASE58_ALPHABET = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz';
const PKCS8_ED25519_PREFIX = Buffer.from('302e020100300506032b657004220420', 'hex');

/** Default limits and allowances; a configuration file may extend every list. */
export const DEFAULT_CONFIG = Object.freeze({
  maxFileBytes: 262_144,
  allowedEmails: [],
  denyTokenHashes: [],
  denyHosts: [],
  denyWords: [],
  binaryFiles: [],
  largeFiles: [],
  waivers: [],
  extraPatterns: [],
  definitionFiles: [],
  ignore: ['.git'],
  internalSessionWords: ['session'],
});

/** sha256 hex of a lowercase token; the form in which personal names are configured. */
export const tokenHash = token => createHash('sha256').update(token.toLowerCase()).digest('hex');

/** Merges configuration objects: scalars are replaced, lists are concatenated. */
export function mergeConfig(...configs) {
  const out = {...DEFAULT_CONFIG};
  for (const c of configs) {
    for (const [key, value] of Object.entries(c ?? {})) {
      if (key.startsWith('$') || key === 'note') continue;
      out[key] = Array.isArray(value) ? [...(out[key] ?? []), ...value] : value;
    }
  }
  return out;
}

/** Decodes base58 text to bytes, or returns null when the text is not base58. */
export function base58Decode(text) {
  let value = 0n;
  for (const ch of text) {
    const digit = BASE58_ALPHABET.indexOf(ch);
    if (digit < 0) return null;
    value = value * 58n + BigInt(digit);
  }
  const bytes = [];
  while (value > 0n) { bytes.unshift(Number(value & 0xffn)); value >>= 8n; }
  for (const ch of text) { if (ch !== '1') break; bytes.unshift(0); }
  return Buffer.from(bytes);
}

/** True when 64 bytes are an Ed25519 keypair: the last 32 bytes are the public key of the first 32 (the seed). */
export function isEd25519Keypair(bytes) {
  if (!bytes || bytes.length !== 64) return false;
  try {
    const key = createPrivateKey({key: Buffer.concat([PKCS8_ED25519_PREFIX, bytes.subarray(0, 32)]), format: 'der', type: 'pkcs8'});
    const pub = createPublicKey(key).export({format: 'der', type: 'spki'}).subarray(-32);
    return pub.equals(bytes.subarray(32, 64));
  } catch {
    return false;
  }
}

/**
 * Every file below `root` as a POSIX relative path. `ignore` lists directory names (anywhere) and relative paths
 * (git-ignored build output, for example) that are skipped. Symbolic links are listed, never followed.
 */
export function listFiles(root, ignore = DEFAULT_CONFIG.ignore) {
  const out = [];
  const walk = dir => {
    for (const entry of readdirSync(dir, {withFileTypes: true})) {
      const full = join(dir, entry.name);
      const rel = relative(root, full).split(sep).join('/');
      if (ignore.includes(entry.name) || ignore.includes(rel)) continue;
      if (entry.isDirectory()) walk(full);
      else if (entry.isFile() || entry.isSymbolicLink()) out.push(relative(root, full).split(sep).join('/'));
    }
  };
  walk(root);
  return out.sort();
}

// REUSE-IgnoreStart
/**
 * The REUSE.toml annotation paths that carry `tag` (default: a licence; `SPDX-FileCopyrightText` for copyright).
 * Exact paths only; glob patterns are not accepted.
 */
export function reuseAnnotatedPaths(text, tag = 'SPDX-License-Identifier') {
  const paths = new Set();
  for (const block of text.split('[[annotations]]').slice(1)) {
    if (!new RegExp(`${tag}\\s*=\\s*"[^"]+"`).test(block)) continue;
    const list = block.match(/path\s*=\s*\[([^\]]*)\]/s) ?? block.match(/path\s*=\s*("[^"]*")/);
    if (!list) continue;
    for (const m of list[1].matchAll(/"([^"]+)"/g)) paths.add(m[1]);
  }
  return paths;
}

const lineOf = (text, index) => text.slice(0, index).split('\n').length;
const mask = s => (s.length <= 12 ? s : `${s.slice(0, 6)}…${s.slice(-4)}`);

/** Content rules: each returns hits `{line, rule, match, message}` for one text file. */
function contentHits(file, text, config) {
  const hits = [];
  const add = (index, rule, match, message) => hits.push({file, line: lineOf(text, index), rule, match, message});

  const denyHashes = new Set(config.denyTokenHashes);
  const hostTokens = new Set([...config.denyHosts, ...(config.includeLocalHost === false ? [] : [hostname().split('.')[0]])]
    .filter(Boolean).map(h => h.toLowerCase()));
  for (const m of text.matchAll(/[A-Za-z0-9]+/g)) {
    const token = m[0].toLowerCase();
    if (token.length >= 3 && denyHashes.has(tokenHash(token))) add(m.index, 'personal-name', m[0], 'token matches a configured personal name');
    if (hostTokens.has(token)) add(m.index, 'host-name', m[0], 'build machine or configured host name');
  }
  const allowedEmails = new Set(config.allowedEmails.map(e => e.toLowerCase()));
  for (const m of text.matchAll(/[A-Za-z0-9._%+-]+@[A-Za-z0-9-]+(?:\.[A-Za-z0-9-]+)*\.[A-Za-z]{2,}/g)) {
    if (!allowedEmails.has(m[0].toLowerCase())) add(m.index, 'email', m[0], 'e-mail address not on the allow list');
  }
  for (const root of HOME_ROOTS) {
    for (let i = text.indexOf(root); i !== -1; i = text.indexOf(root, i + 1)) add(i, 'home-path', root, 'home-directory path');
  }
  for (const m of text.matchAll(/[A-Za-z]:\\Users\\/g)) add(m.index, 'home-path', m[0], 'Windows home-directory path');
  for (const m of text.matchAll(/\/private\/(?:tmp|var)\b|\/var\/folders\//g)) add(m.index, 'temp-path', m[0], 'machine-specific temporary path');

  const credentialPatterns = [
    [/[?&](?:api[-_]?key|apikey|access[-_]?token|auth|token|key)=[^&\s'"`)]{8,}/gi, 'API key in a URL query'],
    [/\b[a-z][a-z0-9+.-]*:\/\/[^/\s:@'"`]+:[^/\s@'"`]+@/gi, 'credentials in a URL'],
    [/-----BEGIN [A-Z ]*PRIVATE KEY-----/g, 'PEM private key'],
    [/\b(?:ghp|gho|ghs|ghu|ghr|github_pat)_[A-Za-z0-9_]{20,}/g, 'GitHub token'],
    [/\bAKIA[0-9A-Z]{16}\b/g, 'AWS access key id'],
    [/\bsk-(?:ant-)?[A-Za-z0-9_-]{20,}/g, 'API secret key'],
    [/\bxox[abprs]-[A-Za-z0-9-]{10,}/g, 'Slack token'],
    [/\b(?:[A-Z][A-Z0-9_]*_(?:API_KEY|TOKEN|SECRET)|API_KEY|SECRET|PASSWORD)\s*[:=]\s*['"]?[A-Za-z0-9_\-./+]{12,}/g, 'assigned secret value'],
  ];
  for (const [re, message] of credentialPatterns) for (const m of text.matchAll(re)) add(m.index, 'credential', mask(m[0]), message);

  for (const m of text.matchAll(/[1-9A-HJ-NP-Za-km-z]{80,90}/g)) {
    if (isEd25519Keypair(base58Decode(m[0]))) add(m.index, 'secret-key', mask(m[0]), 'base58 Ed25519 keypair (secret key)');
  }
  for (const m of text.matchAll(/\[\s*(?:\d{1,3}\s*,\s*){63}\d{1,3}\s*\]/g)) {
    const bytes = m[0].slice(1, -1).split(',').map(s => Number(s.trim()));
    if (bytes.every(b => b <= 255)) add(m.index, 'secret-key', mask(m[0].replace(/\s+/g, '')), 'JSON array of 64 bytes (key file format)');
  }

  const sessionWords = config.internalSessionWords.map(w => w.toLowerCase());
  for (const m of text.matchAll(/\b(?:TODO|FIXME|XXX|HACK)\b[^\n]*/g)) {
    const tokens = (m[0].match(/[A-Za-z0-9]+/g) ?? []).map(t => t.toLowerCase());
    const named = /\b(?:TODO|FIXME|XXX|HACK)\s*\(/.test(m[0]) || tokens.some(t => sessionWords.includes(t) || denyHashes.has(tokenHash(t)));
    if (named) add(m.index, 'todo-internal', m[0].slice(0, 40), 'work note (to-do marker) naming a person, owner or session');
  }

  const linkPatterns = [
    [/\bsession_[A-Za-z0-9]{12,}/g, 'session identifier'],
    [/\b[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}\b/gi, 'UUID (possible internal thread or session id)'],
  ];
  for (const [re, message] of linkPatterns) for (const m of text.matchAll(re)) add(m.index, 'private-link', m[0], message);
  // Configured patterns: `{rule, pattern, message}` (regular expression source, global), for tool-specific links or paths.
  for (const p of config.extraPatterns) for (const m of text.matchAll(new RegExp(p.pattern, 'g'))) add(m.index, p.rule, m[0], p.message);

  for (const word of config.denyWords) {
    for (let i = text.indexOf(word); i !== -1; i = text.indexOf(word, i + 1)) add(i, 'deny-word', word, 'configured deny word');
  }
  if (/\r\n/.test(text)) add(text.indexOf('\r\n'), 'crlf', 'CRLF', 'CRLF line ending');
  return hits;
}

/** File-level rules: name, size, encoding, licence statement. */
function fileHits(root, file, bytes, config, annotated) {
  const hits = [];
  const add = (rule, message, line = 1, match = file) => hits.push({file, line, rule, match, message});
  const base = posix.basename(file);
  const forbidden = [
    [/^\.env(?:\..*)?$/, 'environment file'],
    [/\.(?:pem|key|p12|pfx|keystore|jks)$/i, 'key or certificate file'],
    [/^id_(?:rsa|ecdsa|ed25519)/, 'SSH key'],
    [/keypair[^/]*\.json$/i, 'keypair file'],
    [/\.jsonl$/i, 'journal or log stream (JSON lines)'],
    [/journal[^/]*\.(?:json|log|txt)$/i, 'journal file'],
    [/\.log$/i, 'log file'],
    [/\.(?:sqlite|db)(?:-wal|-shm)?$/i, 'database file'],
    [/\.(?:bak|orig|swp)$|~$/, 'backup or editor file'],
  ];
  for (const [re, message] of forbidden) if (re.test(base)) add('forbidden-file', message);
  if (file.split('/').some(part => /^(?:keys|\.keys|secrets?)$/i.test(part))) add('forbidden-file', 'key or secret directory');
  if (bytes.length > config.maxFileBytes && !config.largeFiles.includes(file)) add('size', `${bytes.length} bytes exceeds ${config.maxFileBytes}`);

  const binary = bytes.includes(0);
  let text = null;
  if (!binary) {
    try { text = new TextDecoder('utf-8', {fatal: true}).decode(bytes); } catch { /* reported below */ }
  }
  if (binary || text === null) {
    if (!config.binaryFiles.includes(file)) add(binary ? 'binary' : 'non-utf8', binary ? 'binary file not on the allow list' : 'not valid UTF-8');
    return {hits, text: null};
  }
  if (/receipt/i.test(base) && /"\/[A-Za-z]/.test(text)) add('receipt-path', 'receipt containing an absolute path');
  const head = text.split('\n').slice(0, 20).join('\n');
  const exempt = file === 'REUSE.toml' || file.startsWith('LICENSES/');
  if (!exempt && !/SPDX-License-Identifier:\s*\S+/.test(head) && !annotated.licence.has(file)) add('licence', 'no SPDX-License-Identifier header and no REUSE.toml annotation');
  if (!exempt && !/SPDX-FileCopyrightText:\s*\S+/.test(head) && !annotated.copyright.has(file)) add('copyright', 'no SPDX-FileCopyrightText header and no REUSE.toml annotation');
  return {hits, text};
}

// REUSE-IgnoreEnd

/** Relative imports (.mjs, .js) and Markdown links that point outside the tree or to a missing file. */
function referenceHits(root, file, text) {
  const hits = [];
  const check = (index, target, rule, message) => {
    const clean = decodeURIComponent(target.split('#')[0].split('?')[0]);
    if (!clean) return;
    const full = posix.normalize(posix.join(posix.dirname(file), clean));
    if (full.startsWith('../') || full === '..' || !existsSync(join(root, full))) {
      hits.push({file, line: lineOf(text, index), rule, match: target, message});
    }
  };
  if (/\.(?:mjs|js|cjs)$/.test(file)) {
    for (const m of text.matchAll(/(?:\bfrom\s*|\bimport\s*\(\s*|\bimport\s+)(['"])(\.{1,2}\/[^'"]+)\1/g)) check(m.index, m[2], 'broken-import', 'relative import does not resolve inside the tree');
  }
  if (file.endsWith('.md')) {
    const body = text.replace(/```[\s\S]*?```/g, block => block.replace(/[^\n]/g, ' '));
    for (const m of body.matchAll(/\]\(([^)\s]+)(?:\s+"[^"]*")?\)/g)) {
      const target = m[1];
      if (/^[a-z][a-z0-9+.-]*:/i.test(target) || target.startsWith('#') || target.startsWith('mailto:')) continue;
      check(m.index, target, 'broken-link', 'Markdown link does not resolve inside the tree');
    }
  }
  return hits;
}

/** The matched texts one waiver covers: `match`, or the list `matches` (every entry must be used). */
const waiverTexts = w => w.matches ?? [w.match];

/** Runs every rule over `root`; returns `{failures, waived, files}`. */
export function runGate(root, config = DEFAULT_CONFIG) {
  const files = listFiles(root, config.ignore);
  const reuse = join(root, 'REUSE.toml');
  const reuseText = existsSync(reuse) ? readFileSync(reuse, 'utf8') : '';
  const annotated = {licence: reuseAnnotatedPaths(reuseText), copyright: reuseAnnotatedPaths(reuseText, 'SPDX-FileCopyrightText')};
  const all = [];
  for (const file of files) {
    const full = join(root, file);
    if (lstatSync(full).isSymbolicLink()) {
      all.push({file, line: 1, rule: 'symlink', match: file, message: 'symbolic link (the export writes regular files only)'});
      continue;
    }
    const {hits, text} = fileHits(root, file, readFileSync(full), config, annotated);
    all.push(...hits);
    if (text !== null) {
      // A file that defines the configured patterns and waivers must spell what they search for; their rules do not apply to it.
      const defines = config.definitionFiles.includes(file);
      const patternRules = new Set(config.extraPatterns.map(p => p.rule));
      all.push(...contentHits(file, text, config).filter(h => !(defines && patternRules.has(h.rule))), ...referenceHits(root, file, text));
    }
  }
  for (const path of annotated.licence) {
    if (!files.includes(path)) all.push({file: 'REUSE.toml', line: 1, rule: 'licence', match: path, message: 'annotation names a file that does not exist'});
  }
  const waived = [];
  const failures = [];
  const used = new Set();
  for (const hit of all) {
    const w = config.waivers.findIndex(x => x.file === hit.file && x.rule === hit.rule && waiverTexts(x).includes(hit.match));
    if (w === -1) failures.push(hit); else { waived.push({...hit, reason: config.waivers[w].reason}); used.add(`${w}\u0000${hit.match}`); }
  }
  config.waivers.forEach((w, i) => {
    for (const text of waiverTexts(w)) {
      if (!used.has(`${i}\u0000${text}`)) failures.push({file: w.file, line: 1, rule: 'stale-waiver', match: text, message: `waiver for [${w.rule}] matches nothing`});
    }
  });
  return {failures, waived, files};
}

export const formatHit = h => `${h.file}:${h.line}: [${h.rule}] ${h.message}${h.match && h.match !== h.file ? ` (${h.match})` : ''}`;

function main(argv) {
  const root = argv.find(a => !a.startsWith('--') && argv[argv.indexOf(a) - 1] !== '--config');
  if (!root) { console.error('Usage: node gate.mjs <root> [--config <json>]... [--quiet]'); return 2; }
  const configs = [];
  argv.forEach((a, i) => { if (a === '--config') configs.push(JSON.parse(readFileSync(argv[i + 1], 'utf8'))); });
  const {failures, waived, files} = runGate(root, mergeConfig(...configs));
  if (!argv.includes('--quiet')) for (const h of waived) console.log(`waived  ${formatHit(h)}: ${h.reason}`);
  for (const h of failures) console.error(`FAIL    ${formatHit(h)}`);
  console.log(`gate: ${files.length} files, ${failures.length} failures, ${waived.length} waived`);
  if (files.length === 0) { console.error(`gate: examined no files under ${root}; refusing to report success`); return 1; }
  return failures.length === 0 ? 0 : 1;
}

const IS_MAIN = (() => { try { return Boolean(process.argv[1]) && realpathSync(process.argv[1]) === realpathSync(fileURLToPath(import.meta.url)); } catch { return false; } })();
if (IS_MAIN) process.exit(main(process.argv.slice(2)));
