// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//
// Programs for the harness that differ from the built ones: each changes one place of a staged copy.
// Usage: node faults.mjs                lists all of them, the fixtures too
//        node faults.mjs <name> <dir>   applies one in <dir> and lists its program and the modules to compile again, in order
// ../../harness/faults.mjs runs the tests that the faults name.
import { readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { pathToFileURL } from 'node:url';

const risk = 'storeU64 values Val.risk risk';
const base = 'storeU64 values Val.base base';
const maxOi = 'storeU64 values Val.maxOi (min Policy.OI_QUANTITY_MAX (base * Matcher.Policy.MAX_OI_CAPACITIES))';
const capital = 'callDeposit ctx (← acc arr 15) (← acc arr 8) 6 (← loadU64 c Crv.capitalPaid)';
const buffer = 'callDeposit ctx (← acc arr 12) (← acc arr 19) 24 (← loadU64 c Crv.bufferPaid)';

const handedOut = 'handOut arr args (← acc arr 4) (← acc arr 7) errReserveMoved';

/** Modules in the order they are compiled; a changed one and all after it are compiled again. For the Wrapper these are the
    modules of the pool's shares: none of them imports `Graduate` or `Reserve`, so a fault there compiles it and `Program`
    alone. */
const MODULES = { Curve: ['Handover', 'Finalize', 'Program'], Wrapper: ['LpLayout', 'LpMath', 'LpRules', 'LpSupport', 'LpRecords', 'LpCalls', 'LpMarket', 'LpFees',
  'LpRequest', 'LpExecute', 'LpSettle', 'LpCollect', 'LpAssert', 'LpDispatch', 'Program'] };

/** The tests of `harness/tests/<suite>.rs` that have to refuse or catch a fault, as `<suite>:<test>`. */
const GRADUATION = 'graduation:faulty_wrappers_cannot_graduate';
const FEE = 'graduation:a_market_with_another_fee_does_not_start';
const CAPITAL = 'graduation:a_market_does_not_start_with_another_capital';
const SHARES = 'lp:faulty_share_accounting_is_caught';
const SEARCH = 'lp:the_search_sees_a_deposit_that_costs_the_others';

/** Every fault with the tests that run it and the line it changes, in `Graduate` of the Wrapper if it names no other module.
    CI runs exactly these tests, and fails if one of them does not load and catch each fault that names it. */
export const FAULTS = {
  risk_high: { tests: [GRADUATION], change: [risk, 'storeU64 values Val.risk (risk + 1)'] },
  risk_low: { tests: [GRADUATION], change: [risk, 'storeU64 values Val.risk (risk - 1)'] },
  base_high: { tests: [GRADUATION], change: [base, 'storeU64 values Val.base (base + 1)'] },
  base_low: { tests: [GRADUATION], change: [base, 'storeU64 values Val.base (base - 1)'] },
  max_high: { tests: [GRADUATION],
    change: [maxOi, 'storeU64 values Val.maxOi (min Policy.OI_QUANTITY_MAX (base * Matcher.Policy.MAX_OI_CAPACITIES) + 1)'] },
  max_low: { tests: [GRADUATION],
    change: [maxOi, 'storeU64 values Val.maxOi (min Policy.OI_QUANTITY_MAX (base * Matcher.Policy.MAX_OI_CAPACITIES) - 1)'] },
  capital: { tests: [GRADUATION, CAPITAL], change: [capital, 'callDeposit ctx (← acc arr 15) (← acc arr 8) 6 ((← loadU64 c Crv.capitalPaid) - 1)'] },
  buffer: { tests: [GRADUATION], change: [buffer, 'callDeposit ctx (← acc arr 12) (← acc arr 19) 24 ((← loadU64 c Crv.bufferPaid) - 1)'] },
  ceiling: { tests: [GRADUATION], change: ['SolanaM.require (reserved <= ceiling) errCeiling', 'SolanaM.require (reserved <= ceiling * 2) errCeiling'] },
  // The first capacity comes from the curve's reserve instead of the capital that was paid.
  base_reserve: { tests: [CAPITAL], change: ['let money ← loadU64 c Crv.capitalPaid', 'let money ← loadU64 c Crv.reserve'] },
  // The reservation asks Core for another trading fee than the curve's.
  trading_fee: { tests: [FEE], module: 'Reserve', change: ['storeU64 d 25 fee', 'storeU64 d 25 (fee - 1)'] },
  // The pool's shares: a deposit that does not pay for the buffer, a buffer paid out before the
  // resolution, a deposit priced without Core's refresh, a cost rounded in the joiner's favour.
  lp_buffer: { tests: [SHARES, SEARCH], module: 'LpMarket', change: ['loadU64 (AccountView.dataPtr market) Mkt.buffer', 'pure 0'] },
  lp_early_buffer: { tests: [SHARES], module: 'LpFees', change: ['if status == 2 then buffer else 0', 'if status <= 2 then buffer else 0'] },
  lp_no_refresh: { tests: [SHARES], module: 'LpExecute', change: ['  refreshPool block 0\n  settleFees', '  settleFees'] },
  lp_rounding: { tests: [SHARES, SEARCH], module: 'LpMath', change: ['quotientUp minted base total', 'quotient minted base total'] },
};

/** Changed programs that nothing has to refuse. */
export const FIXTURES = {
  // A Curve for the cases with more capital than the reserve: its record names the pot on top, and the fee escrow pays the
  // part of the pool.
  extra_capital: { program: 'Curve', module: 'Handover', change: [handedOut, `${handedOut}
  storeU64 c Crv.capitalPaid ((← loadU64 c Crv.reserve) + (← loadU64 c Crv.pot))
  storeU64 args 8 (← loadU64 c Crv.poolPart)
  transferByCurve (← acc arr 10) (← acc arr 5) (← acc arr 7) (← acc arr 0) args`] },
};

const BUILDS = { ...FAULTS, ...FIXTURES };
export const fileOf = name => BUILDS[name].module ?? 'Graduate';
export const programOf = name => BUILDS[name].program ?? 'Wrapper';

export function apply(source, name) {
  if (!BUILDS[name]) throw new Error(`unknown fault ${name}`);
  const [from, to] = BUILDS[name].change;
  if (source.split(from).length !== 2) throw new Error(`${name}: the line to change is not there exactly once`);
  return source.replace(from, to);
}

if (import.meta.url === pathToFileURL(process.argv[1] ?? '').href) {
  const [name, directory] = process.argv.slice(2);
  if (!name) process.stdout.write(`${Object.keys(BUILDS).join('\n')}\n`);
  else {
    const [program, module] = [programOf(name), fileOf(name)];
    const file = join(directory, program, `${module}.lean`);
    writeFileSync(file, apply(readFileSync(file, 'utf8'), name));
    const all = MODULES[program];
    const again = all.includes(module) ? all.slice(all.indexOf(module)) : [module, 'Program'];
    process.stdout.write(`${[program, ...again].join(' ')}\n`);
  }
}
