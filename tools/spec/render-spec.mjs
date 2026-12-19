#!/usr/bin/env node
// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
/**
 * Renders the reference sections of a generation's SPEC.md from its machine-readable specification
 * (`spec/*.json`). Each section sits between `<!-- BEGIN GENERATED: name -->` and `<!-- END GENERATED: name -->`
 * and is replaced as a whole; everything outside the markers is written by hand.
 *
 * Usage: node tools/spec/render-spec.mjs [--check] [generation directory]
 *        (default directory: protocol/generations/g0001; --check reports stale sections and writes nothing)
 */
import {readFileSync, realpathSync, writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {fileURLToPath} from 'node:url';

export const SPEC_FILES = ['terms', 'accounts', 'pdas', 'instructions', 'errors', 'cpi', 'guarantees'];
export const DEFAULT_DIR = 'protocol/generations/g0001';

/** The parsed `spec/*.json` files of a generation directory, keyed by file name without extension. */
export function loadSpec(dir) {
  return Object.fromEntries(SPEC_FILES.map(name => [name, JSON.parse(readFileSync(join(dir, 'spec', `${name}.json`), 'utf8'))]));
}

const group = s => String(s).replace(/\B(?=(\d{3})+(?!\d))/g, ',');
const cell = s => String(s ?? '').replace(/\|/g, '\\|').replace(/\n/g, ' ');
const table = (head, rows) => [`| ${head.join(' | ')} |`, `| ${head.map(() => '---').join(' | ')} |`, ...rows.map(r => `| ${r.map(cell).join(' | ')} |`)].join('\n');
/** Atoms as an exact USDC amount: whole part grouped, the six decimals shown unless they are all zero. */
export const usdc = atoms => {
  const a = BigInt(atoms);
  const whole = group(a / 1_000_000n);
  const fraction = String(a % 1_000_000n).padStart(6, '0');
  return fraction === '000000' ? whole : `${whole}.${fraction}`;
};
const flags = a => [a.writable ? 'W' : '', a.signer ? (a.signedBy === 'pda' ? 'S (seeds)' : a.signedBy === 'either' ? 'S (signer or seeds)' : 'S') : ''].filter(Boolean).join(', ') || '-';

function renderTiers({terms}) {
  return table(['Tier id', 'Target (USDC)', 'Target (atoms)', 'Virtual quote (atoms)', 'Virtual shares (atoms)', 'Buffer seed (USDC)', 'Largest inventory cap (USDC)', 'Largest open-interest cap (USDC)', 'Largest fill cap (USDC)', 'Depth at which riskBase = target (USDC)', 'Clusters'],
    terms.tiers.map(t => [t.id, group(t.targetUsdc), group(t.target), group(t.derived.virtualQuote), group(t.derived.virtualShares), usdc(t.derived.bufferSeed), usdc(t.derived.fullInventoryNotional), usdc(t.derived.fullOiNotional), usdc(t.derived.fullFillNotional), usdc(t.derived.depthForFullCapacity), t.clusters.join(', ')]));
}

function renderConstants({terms}) {
  return table(['Constant', 'Value', 'Type', 'Unit', 'Programs', 'Derivation'],
    terms.constants.map(c => [`\`${c.id}\``, group(c.value), c.type, c.unit, c.programs.join(', '), c.status === 'provisional' ? `${c.derivation} **Provisional.**` : c.derivation]));
}

function layoutTable(fields) {
  return table(['Offset', 'Size', 'Type', 'Field', 'Meaning'], fields.map(f => [f.offset, f.size, f.type, `\`${f.name}\``, f.desc]));
}

function renderAccounts({accounts}) {
  const out = [];
  for (const a of accounts.accounts) {
    out.push(`#### \`${a.id}\` (${a.program}, ${a.size} bytes, PDA \`${a.pda}\`)\n`);
    if (a.note) out.push(`${a.note}\n`);
    out.push(`${layoutTable(a.fields)}\n`);
  }
  out.push('#### Token accounts and mints the programs create\n');
  out.push(`${table(['Account', 'Kind', 'Size', 'PDA', 'Initialization'], accounts.tokenAccounts.map(t => [`\`${t.id}\``, t.kind, t.size, `\`${t.pda}\``, t.init]))}\n`);
  out.push('#### Upstream accounts created by Graduate\n');
  out.push(`${table(['Account', 'Program', 'Size', 'PDA', 'Layout source'], accounts.upstreamAccounts.map(u => [`\`${u.id}\``, u.program, group(u.size), `\`${u.pda}\``, u.source]))}\n`);
  out.push('#### Fields of other programs\' accounts that Launch and FEED read\n');
  for (const v of accounts.foreignViews) {
    out.push(`\`${v.id}\` (${v.size} bytes; ${v.source}; read by ${v.readBy.join(', ')})${v.note ? `. ${v.note}` : ''}\n`);
    out.push(`${table(['Offset', 'Type', 'Field', 'Meaning'], v.fields.map(f => [f.offset, f.type, `\`${f.name}\``, f.desc]))}\n`);
  }
  return out.join('\n').trimEnd();
}

function renderMessage({accounts}) {
  const m = accounts.messages[0];
  return `${m.size} bytes, signed by ${m.signedBy}.\n\n${layoutTable(m.fields)}`;
}

function renderPdas({pdas}) {
  const seedText = s => (s.kind === 'ascii' ? `"${s.value}"` : s.kind === 'pubkey' ? s.value : `${s.value} (${s.kind})`);
  return table(['PDA', 'Program', 'Seeds', 'Holds', 'Created by', 'Signs'],
    pdas.pdas.map(p => [`\`${p.id}\``, `\`${p.program}\``, p.seeds.map(seedText).join(', '), p.holds, p.createdBy, p.signs ?? '-']));
}

function renderInstruction(i) {
  const out = [];
  const forms = i.forms.map(f => `${f.accounts} accounts, ${f.dataLength} data byte${f.dataLength === 1 ? '' : 's'}${f.note ? ` (${f.note})` : ''}`).join('; or ');
  out.push(`#### ${i.name} (\`${i.id}\`, opcode ${i.opcode})\n`);
  out.push(`${i.summary} Forms: ${forms}.\n`);
  out.push(`${table(['#', 'Account', 'Flags', 'Kind', 'Meaning'], i.accounts.map(a => [a.index, `\`${a.name}\``, flags(a), a.kind, a.desc]))}\n`);
  out.push(`Data: ${i.data.map(d => `\`${d.name}\` ${d.type} at ${d.offset}${d.desc ? ` (${d.desc})` : ''}`).join('; ')}.\n`);
  out.push(`Checks, in order:\n\n${table(['#', 'Error', 'Rule', 'CPI contracts'], i.checks.map(c => [c.n, c.error, c.rule, `${c.when ? `Only when ${c.when}: ` : ''}${(c.cpi ?? []).map(x => `\`${x.contract}\`${x.form ? `, ${x.form} accounts` : ''}${x.bind ? ` [${Object.entries(x.bind).map(([f, v]) => `${f} = ${v}`).join(', ')}]` : ''}${x.when ? ` (when ${x.when})` : ''}`).join('; ')}`]))}\n`);
  if (i.phases) out.push(`Phases:\n\n${table(['Phase', 'Name', 'Steps', 'CPI contracts', 'On failure'], i.phases.map(p => [p.id, p.name, p.steps, (p.cpi ?? []).map(c => `\`${c}\``).join(', ') || '-', p.onFailure]))}\n`);
  out.push(`Effects, after every check has passed:\n\n${i.effects.map(e => `- ${e}`).join('\n')}\n`);
  return out.join('\n');
}

function renderInstructions({instructions}) {
  const out = [];
  out.push(`Account kinds:\n\n${table(['Kind', 'How the slot is validated'], Object.entries(instructions.accountKinds).map(([k, v]) => [k, v]))}\n`);
  for (const [program, title] of [['launch', 'Launch'], ['feed', 'FEED']]) {
    out.push(`### ${title}\n`);
    out.push(`${instructions.dispatch[program]}\n`);
    for (const i of instructions.instructions.filter(x => x.id.startsWith(`${program}.`))) out.push(renderInstruction(i));
  }
  return out.join('\n').trimEnd();
}

function renderErrors({errors}) {
  const out = [];
  for (const [program, title] of [['launch', 'Launch'], ['feed', 'FEED']]) {
    const p = errors.programs[program];
    out.push(`### ${title}\n`);
    out.push(`${table(['Code', 'Name', 'Meaning'], p.codes.map(c => [c.code, `\`${c.name}\``, c.meaning]))}\n`);
    if (p.builtin.length) out.push(`Built-in program errors also returned: ${p.builtin.map(b => `\`${b}\``).join(', ')}.\n`);
    if (p.retiredNote) out.push(`${p.retiredNote}\n`);
  }
  return out.join('\n').trimEnd();
}

function renderCpi({cpi}) {
  const out = [];
  for (const c of cpi.contracts) {
    out.push(`#### \`${c.id}\`: ${c.instruction} of \`${c.callee}\`\n`);
    out.push(`Source: ${c.source}. Used by: ${c.usedBy.map(u => `\`${u}\``).join(', ')}.\n`);
    out.push(`${table(['#', 'Account', 'Flags', 'Meaning'], c.accounts.map(a => [a.index, `\`${a.name}\``, flags(a), a.desc]))}\n`);
    if (c.accounts.some(a => a.optional)) out.push(`Short form: without ${c.accounts.filter(a => a.optional).map(a => `\`${a.name}\``).join(', ')}.\n`);
    out.push(`Data (${c.dataLength} bytes): ${c.data.map(d => `${d.type} at ${d.offset} = ${d.value}`).join('; ')}.\n`);
    out.push(`Signer seeds: ${c.signerSeeds.length ? c.signerSeeds.map(s => `\`${s}\``).join(' and ') : 'none'}.\n`);
    const list = (title, items) => { if (items.length) out.push(`${title}:\n\n${items.map(x => `- ${x}`).join('\n')}\n`); };
    list('Preconditions', c.preconditions);
    list('Permitted mutations', c.permittedMutations);
    list('Postconditions', c.postconditions);
    out.push(`Failure: ${c.failure}\n`);
  }
  return out.join('\n').trimEnd();
}

function renderEnvelopes({cpi, instructions}) {
  const byId = Object.fromEntries(instructions.instructions.map(i => [i.id, i]));
  return table(['Instruction', 'Accounts', 'Data bytes', 'Highest invoke height', 'Compute budget (units)', 'Note'],
    cpi.envelopes.map(e => {
      const i = byId[e.instruction];
      return [`\`${e.instruction}\``, i.forms.map(f => f.accounts).join(' or '), [...new Set(i.forms.map(f => f.dataLength))].join(' or '), e.maxInvokeHeight, group(e.computeBudget), e.note];
    }));
}

function renderGuarantees({guarantees}) {
  return guarantees.guarantees.map(g => {
    // The evidence of each level is spelled out in guarantees.json; the document names the levels.
    const evidence = [...new Set(g.evidence.map(e => e.level))].join('; ');
    // The upstream facts a guarantee rests on are listed in guarantees.json (assumes); the document says that there are some.
    const assumes = g.assumes.length ? ' Rests on upstream behaviour listed there.' : '';
    const scope = g.instructions.length ? g.instructions.map(i => `\`${i}\``).join(', ') : 'all instructions';
    const answers = g.answers.length ? `\n- Answers: ${g.answers.join('; ')}.` : '';
    return `**${g.id}. ${g.title}.** ${g.statement}\n\n- Instructions: ${scope}.${answers}\n- Status: ${g.status}. Intended evidence, by level (what each level is to show is in spec/guarantees.json): ${evidence}.${assumes}`;
  }).join('\n\n');
}

export const SECTIONS = {
  tiers: renderTiers,
  constants: renderConstants,
  accounts: renderAccounts,
  message: renderMessage,
  pdas: renderPdas,
  instructions: renderInstructions,
  errors: renderErrors,
  cpi: renderCpi,
  envelopes: renderEnvelopes,
  guarantees: renderGuarantees,
};

/** The documents with generated sections, and which sections each holds. The CPI contracts have their own file to keep SPEC.md inside the repository's size limit. */
export const DOCUMENTS = {'SPEC.md': Object.keys(SECTIONS).filter(n => n !== 'cpi'), 'CPI.md': ['cpi']};

const begin = name => `<!-- BEGIN GENERATED: ${name} -->`;
const end = name => `<!-- END GENERATED: ${name} -->`;

/** `text` with every generated section replaced by its rendering; throws when a section's markers are missing. */
export function renderInto(text, spec, names = DOCUMENTS['SPEC.md']) {
  let out = text;
  for (const name of names) {
    const render = SECTIONS[name];
    const a = out.indexOf(begin(name));
    const b = out.indexOf(end(name));
    if (a === -1 || b === -1 || b < a) throw new Error(`no generated section "${name}"`);
    out = `${out.slice(0, a + begin(name).length)}\n${render(spec)}\n${out.slice(b)}`;
  }
  return out;
}

/** Names of the generated sections of `text` that differ from the rendering of `spec`. */
export function staleSections(text, spec, names = DOCUMENTS['SPEC.md']) {
  const stale = [];
  for (const name of names) {
    const render = SECTIONS[name];
    const a = text.indexOf(begin(name));
    const b = text.indexOf(end(name));
    if (a === -1 || b === -1 || b < a) { stale.push(name); continue; }
    if (text.slice(a + begin(name).length, b) !== `\n${render(spec)}\n`) stale.push(name);
  }
  return stale;
}

const IS_MAIN = (() => { try { return Boolean(process.argv[1]) && realpathSync(process.argv[1]) === realpathSync(fileURLToPath(import.meta.url)); } catch { return false; } })();
if (IS_MAIN) {
  const args = process.argv.slice(2);
  const check = args.includes('--check');
  const root = fileURLToPath(new URL('../../', import.meta.url));
  const dir = join(root, args.find(a => !a.startsWith('--')) ?? DEFAULT_DIR);
  const spec = loadSpec(dir);
  let failed = false;
  for (const [document, names] of Object.entries(DOCUMENTS)) {
    const file = join(dir, document);
    const text = readFileSync(file, 'utf8');
    if (check) {
      const stale = staleSections(text, spec, names);
      if (stale.length) { console.error(`${document} is out of date (${stale.join(', ')}): run node tools/spec/render-spec.mjs`); failed = true; }
      else console.log(`${document} generated sections are up to date`);
    } else {
      writeFileSync(file, renderInto(text, spec, names));
      console.log(`${document} rendered`);
    }
  }
  if (failed) process.exit(1);
}
