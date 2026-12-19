// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
// Heuristic source lint of this generation's Lean proof files: a fast pre-check, not the authority. The
// authoritative check for the Launch proofs is the Lean audit `sources/launch/proofs/AuditCore.lean`, which
// inspects the elaborated environment. This lint also covers what the environment cannot show (options that
// weaken checking) and files the Lean audit does not see (the splitter's proofs).
// String literals and comments are stripped first. Refuses:
//   - `sorry`, `sorryAx`, `admit`, `native_decide`, `axiom`, `opaque`, `unsafe`, `implemented_by`, `extern`;
//   - `set_option` of an option that weakens checking (`debug.*`, `*skipKernelTC*`, `*KernelTC*`, `compiler.*`);
//   - an existential followed by an implication in a theorem statement, spelled `∃` or `Exists`.
// Usage: node proof-source-audit.mjs <file.lean> ...   (exit 1 and one line per finding on stderr)
import {readFileSync, realpathSync} from 'node:fs';
import {fileURLToPath} from 'node:url';

export function stripStringsAndComments(text) {
  let out = '';
  let i = 0;
  let depth = 0;
  const keep = c => (c === '\n' ? '\n' : ' ');
  while (i < text.length) {
    if (depth > 0) {
      if (text.startsWith('/-', i)) { depth++; out += '  '; i += 2; continue; }
      if (text.startsWith('-/', i)) { depth--; out += '  '; i += 2; continue; }
      out += keep(text[i]); i++; continue;
    }
    if (text.startsWith('/-', i)) { depth = 1; out += '  '; i += 2; continue; }
    if (text.startsWith('--', i)) { while (i < text.length && text[i] !== '\n') { out += ' '; i++; } continue; }
    if (text[i] === '"') {
      out += ' '; i++;
      while (i < text.length && text[i] !== '"') {
        if (text[i] === '\\') { out += keep(text[i]); i++; }
        if (i < text.length) { out += keep(text[i]); i++; }
      }
      out += ' '; i++; continue;
    }
    if (text[i] === "'" && text[i + 2] === "'") { out += '   '; i += 3; continue; } // char literal
    out += text[i]; i++;
  }
  return out;
}

const FORBIDDEN = /(?<![A-Za-z_.'])(sorry|sorryAx|admit|native_decide|axiom|opaque|unsafe|implemented_by|extern)(?![A-Za-z_'])/;
const WEAKENING = /\bset_option\s+(debug\.[\w.]*|[\w.]*KernelTC[\w.]*|compiler\.[\w.]*)/;

export function findings(path, text) {
  const code = stripStringsAndComments(text);
  const out = [];
  code.split('\n').forEach((line, i) => {
    if (FORBIDDEN.test(line) || WEAKENING.test(line)) out.push(`${path}:${i + 1}: ${line.trim()}`);
  });
  for (const m of code.matchAll(/\btheorem\s+(\S+)([\s\S]*?):=/g)) {
    const stmt = m[2];
    const e = stmt.search(/∃|\bExists\b/);
    if (e >= 0 && stmt.slice(e).includes('→')) out.push(`${path}: theorem ${m[1]}: existential followed by an implication`);
  }
  return out;
}

const IS_MAIN = (() => { try { return Boolean(process.argv[1]) && realpathSync(process.argv[1]) === realpathSync(fileURLToPath(import.meta.url)); } catch { return false; } })();
if (IS_MAIN) {
  const all = process.argv.slice(2).flatMap(p => findings(p, readFileSync(p, 'utf8')));
  for (const f of all) console.error(f);
  process.exit(all.length ? 1 : 0);
}
