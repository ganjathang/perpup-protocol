// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//
// Programs for the harness that differ from the built ones: each changes one place of a staged copy.
// Usage: node faults.mjs                lists all of them
//        node faults.mjs <name> <dir>   applies one in <dir> and lists its program and the modules to compile again, in order
// ../../harness/faults.mjs runs the tests that the faults name.
import { readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { pathToFileURL } from 'node:url';

const risk = 'storeU64 values Val.risk risk';
const base = 'storeU64 values Val.base base';
const maxOi = 'storeU64 values Val.maxOi reserved';
const capital = 'callDeposit ctx (← acc arr 15) (← acc arr 8) 6 (← loadU64 c Crv.capitalPaid)';
const buffer = 'callDeposit ctx (← acc arr 12) (← acc arr 19) 24 (← loadU64 c Crv.bufferPaid)';

const named = '(← add (← loadU64 c Crv.reserve) extra)';

/** Modules in the order they are compiled; a changed one and all after it are compiled again. For the Wrapper these are the
    modules of the pool's shares: none of them imports `Graduate` or `Reserve`, so a fault there compiles it and `Program`
    alone. */
const MODULES = { Curve: ['Open', 'Trade', 'Reset', 'Sweep', 'Handover', 'Finalize', 'Program'], Wrapper: ['LpLayout', 'LpMath', 'LpRules', 'LpSupport', 'LpRecords', 'LpCalls', 'LpMarket', 'LpFees',
  'LpRequest', 'LpExecute', 'LpSettle', 'LpCollect', 'LpAssert', 'LpDispatch', 'Program'], Price: ['Math', 'Program'],
  Matcher: ['Policy', 'Layout', 'Program'] };

/** The tests of `harness/tests/<suite>.rs` that have to refuse or catch a fault, as `<suite>:<test>`. */
const GRADUATION = 'graduation:faulty_wrappers_cannot_graduate';
const FEE = 'graduation:a_market_with_another_fee_does_not_start';
const CAPITAL = 'graduation:a_market_does_not_start_with_another_capital';
const SHARES = 'lp:faulty_share_accounting_is_caught';
const SEARCH = 'lp:the_search_sees_a_deposit_that_costs_the_others';
const READERS = 'price:faulty_readers_are_caught';
const OPENINGS = 'signed:faulty_openings_are_caught';
const REDUCING = 'matcher:faulty_reducing_rules_are_caught';
const FAIR_RULES = 'offers:faulty_fair_rules_are_caught';
/** One rule of a fair launch in the Curve, left out. */
const fairRule = (module, line, without = 'pure ()') => ({ tests: [FAIR_RULES], program: 'Curve', module, change: [line, without] });
const inMatcher = (module, change) => ({ tests: [REDUCING], program: 'Matcher', module, change });
const ofAdding = (module, change) => ({ tests: ['matcher:faulty_adding_rules_are_caught'], program: 'Matcher', module, change });
/** Faults of what a `CheckMark` records from one check to the next, which takes the pool's price account. */
const ofWindow = (module, change) => ({ tests: ['lp:faulty_windows_are_caught'], program: 'Matcher', module, change });
/** One check of the price account that a curve opens on, left out. */
const atOpening = line => ({ tests: [OPENINGS], program: 'Curve', module: 'Open', change: [line, 'pure ()'] });
const inPrice = change => ({ tests: [READERS], program: 'Price', module: 'Program', change });

/** Every fault with the tests that run it and the line it changes, in `Graduate` of the Wrapper if it names no other program or module.
    CI runs exactly these tests, and fails if one of them does not load and catch each fault that names it. */
export const FAULTS = {
  hop_list: inPrice(['(both (head.hopVenue == Venue.raydiumClmm) clmm)) errHop', '(either (both (head.hopVenue == Venue.raydiumClmm) clmm) true)) errHop']),
  source_address: atOpening('requireKey source (data + 72) errSource'),
  source_owner: atOpening('SolanaM.require (← keyIs (AccountView.ownerPtr source) SOURCE_PROGRAM_0 SOURCE_PROGRAM_1 SOURCE_PROGRAM_2 SOURCE_PROGRAM_3) errSource'),
  source_size: atOpening('SolanaM.require ((← AccountView.dataLen source) == sourceSize) errSource'),
  source_record: atOpening('SolanaM.require ((← Policy.recordDiff e) == 0) errSource'),
  source_coin: atOpening('SolanaM.require (← pubkeyEq (e + sourceCoin) (data + 1)) errSource'),
  // A fair launch: a kind beyond the two, a pot, shares and a sale by the price path, fees in the capital without a bound.
  kind_range: fairRule('Open', 'SolanaM.require ((← loadU8 data 104) <= kindFair) errOpeningTerms'),
  fair_pot: fairRule('Trade', 'if (← loadU8 c Crv.kind) == kindFair then return 0\n  mulDiv64 (← issued c)', 'mulDiv64 (← issued c)'),
  fair_shares: fairRule('Trade', 'if (← loadU8 c Crv.kind) == kindFair then return net * FAIR_SHARES'),
  fair_out: fairRule('Trade', 'if (← loadU8 c Crv.kind) == kindFair then return shares / FAIR_SHARES'),
  fair_capital: fairRule('Handover', 'if (← loadU8 c Crv.kind) == kindFair then\n    mulDiv64', 'if false then\n    mulDiv64'),
  risk_high: { tests: [GRADUATION], change: [risk, 'storeU64 values Val.risk (risk + 1)'] },
  risk_low: { tests: [GRADUATION], change: [risk, 'storeU64 values Val.risk (risk - 1)'] },
  base_high: { tests: [GRADUATION], change: [base, 'storeU64 values Val.base (base + 1)'] },
  base_low: { tests: [GRADUATION], change: [base, 'storeU64 values Val.base (base - 1)'] },
  max_high: { tests: [GRADUATION],
    change: [maxOi, 'storeU64 values Val.maxOi (reserved + 1)'] },
  max_low: { tests: [GRADUATION],
    change: [maxOi, 'storeU64 values Val.maxOi (reserved - 1)'] },
  capital: { tests: [GRADUATION, CAPITAL], change: [capital, 'callDeposit ctx (← acc arr 15) (← acc arr 8) 6 ((← loadU64 c Crv.capitalPaid) - 1)'] },
  buffer: { tests: [GRADUATION], change: [buffer, 'callDeposit ctx (← acc arr 12) (← acc arr 19) 24 ((← loadU64 c Crv.bufferPaid) - 1)'] },
  ceiling: { tests: [GRADUATION], change: ['SolanaM.require (reserved <= ceiling) errCeiling', 'SolanaM.require (reserved <= ceiling * 2) errCeiling'] },
  price_binding: { tests: [GRADUATION], change: ['requireSourceKey c evidence', 'pure ()'] },
  unsettled: { tests: [GRADUATION], change: ['SolanaM.require ((← loadU64 e Price.settled) == 1) errEvidence', 'pure ()'] },
  // The first capacity comes from the curve's reserve instead of the capital that was paid.
  base_reserve: { tests: [CAPITAL], change: ['let money ← loadU64 c Crv.capitalPaid', 'let money ← loadU64 c Crv.reserve'] },
  // The curve's record names one atom more or less than the handover pays.
  curve_names_more: { tests: [CAPITAL], program: 'Curve', module: 'Handover', change: [named, `(${named} + 1)`] },
  curve_names_less: { tests: [CAPITAL], program: 'Curve', module: 'Handover', change: [named, `(${named} - 1)`] },
  // The reservation asks Core for another trading fee than the curve's.
  trading_fee: { tests: [FEE], module: 'Reserve', change: ['storeU64 d 25 fee', 'storeU64 d 25 (fee - 1)'] },
  // The pool's shares: a deposit that does not pay for the buffer, a buffer paid out before the
  // resolution, a deposit priced without Core's refresh, a cost rounded in the joiner's favour.
  lp_buffer: { tests: [SHARES, SEARCH], module: 'LpMarket', change: ['loadU64 (AccountView.dataPtr market) Mkt.buffer', 'pure 0'] },
  lp_early_buffer: { tests: [SHARES], module: 'LpFees', change: ['if status == 2 then buffer else 0', 'if status <= 2 then buffer else 0'] },
  lp_no_refresh: { tests: [SHARES], module: 'LpExecute', change: ['  refreshPool block 0\n  settleFees', '  settleFees'] },
  lp_rounding: { tests: [SHARES, SEARCH], module: 'LpMath', change: ['quotientUp minted base total', 'quotient minted base total'] },
  // A redemption: the reserve ignored, no exit fee, a fee on the last share, all shares burned whatever is free, the
  // bounds not scaled to the part, a part taken without consent, the other shares not returned, the pricing window
  // not ending and a pool without equity keeping the shares.
  lp_reserve: { tests: [SHARES], module: 'LpMath', change: ['else min free (equity - reserve)', 'else free'] },
  lp_exit_fee: { tests: [SHARES], module: 'LpMath', change: ['else quotientUp gross Policy.LP_EXIT_FEE_BPS Policy.BPS', 'else 0'] },
  lp_last_fee: { tests: [SHARES], module: 'LpMath', change: ['if burned == total then 0', 'if total == 0 then 0'] },
  lp_burn_all: { tests: [SHARES], module: 'LpMath', change: ['else min shares (quotient available total equity)', 'else shares'] },
  lp_least: { tests: [SHARES], module: 'LpMath',
    change: ['wideLe (productHigh minOut burned) (minOut * burned) (productHigh pay shares) (pay * shares)', 'wideLe 0 minOut 0 pay'] },
  lp_forfeit: { tests: [SHARES], module: 'LpMath',
    change: ['wideLe (productHigh forfeit shares) (forfeit * shares) (productHigh maxForfeit burned) (maxForfeit * burned)', 'wideLe 0 forfeit 0 maxForfeit'] },
  lp_whole: { tests: [SHARES], module: 'LpExecute', change: ['if burned < shares && flags &&& flagTakeFree == 0 then', 'if false then'] },
  lp_rest: { tests: [SHARES], module: 'LpExecute', change: ['payAsset way shareEscrow shareAcc shareMint (rest - owedRest)', 'payAsset way shareEscrow shareAcc shareMint 0'] },
  lp_empty: { tests: [SHARES], module: 'LpMath', change: ['if equity == 0 then shares', 'if equity == 0 then 0'] },
  // A deposit taken above its signed loss, a loss that leaves out the exit fee, a request that anybody but its holder
  // ends while it cannot be filled: a redemption that waits for money, a deposit and a redemption outside their limits.
  lp_loss: { tests: [SHARES], module: 'LpExecute', change: ['if exitLoss minted cost total equity drop > (← loadU64 r Req.maxForfeit) then', 'if false then'] },
  lp_loss_fee: { tests: [SHARES], module: 'LpMath', change: ['cost - gross + exitFee gross minted after', 'cost - gross'] },
  lp_wait_stranger: { tests: [SHARES], module: 'LpExecute', change: ['SolanaM.require (← pubkeyEq (← keyAt arr 0) (r + Req.user)) errNotFree', 'SolanaM.require true errNotFree'] },
  lp_missed_deposit: { tests: [SHARES], module: 'LpExecute', change: ['(← loadU64 r Req.maxForfeit) then returnToHolder arr way r\n    else takeDeposit', '(← loadU64 r Req.maxForfeit) then returnAsset arr way r\n    else takeDeposit'] },
  lp_missed_redemption: { tests: [SHARES], module: 'LpExecute', change: ['flags then returnToHolder arr way r', 'flags then returnAsset arr way r'] },
  // The look: a payment, a price of new shares and a loss on leaving at once that forget it, a loss up to it that spares no
  // unpaid gain, a look of an earlier slot, and shares that end for nothing.
  lp_look: { tests: [SHARES], module: 'LpExecute', change: ['less equity (← loadU64 v PoolVal.drop)', 'less equity 0'] },
  lp_look_join: { tests: [SHARES], module: 'LpExecute', change: ['let rise ← loadU64 v PoolVal.rise', 'let rise : UInt64 := 0'] },
  lp_look_loss: { tests: [SHARES], module: 'LpExecute', change: ['let drop ← loadU64 v PoolVal.drop', 'let drop : UInt64 := 0'] },
  lp_look_gain: { tests: [SHARES], module: 'LpMarket', change: ['(less move (← loadU64 v PoolVal.profit))', 'move'] },
  lp_look_slot: { tests: [SHARES], module: 'LpMarket', change: ['>>> 16 == (← loadU64 clock 0)', '>>> 16 <= (← loadU64 clock 0)'] },
  lp_look_empty: { tests: [SHARES], module: 'LpExecute', change: ['else if worth == 0 && equity != 0 then', 'else if false then'] },
  // The bound on the look for anybody but the user: left out, and asked for the way that costs the user nothing.
  lp_near: { tests: [SHARES], module: 'LpExecute', change: ['  checkNear arr r v kind\n', ''] },
  lp_near_way: { tests: [SHARES], module: 'LpExecute', change: ['  if kind == 0 then\n    let base', '  if kind != 0 then\n    let base'] },
  lp_window: { tests: [SHARES], module: 'LpRules', change: ['age < Policy.LP_PRICE_WINDOW_SLOTS', 'age < 411429'] },
  cpmm_creator_fee: inPrice(['Query.word pool Cpmm.creator0)', 'Query.word pool Cpmm.fund0)']),
  cpmm_status: inPrice(['status &&& Cpmm.noSwap == 0 && time >= openTime', 'time >= openTime']),
  cpmm_vault: inPrice(['Query.check (← Query.same (.account coinVault) (.field pool Cpmm.vault0)) errVault', 'Query.check true errVault']),
  cpmm_hop_venue: inPrice(['readVenue (venueIn venues Venue.second) 5 6 7 8 time', 'readVenue (venueIn venues Venue.first) 5 6 7 8 time']),
  whirl_oracle: inPrice(['Query.check ((← Query.word oracle Whirl.oracleEnabled) <= time) errStatus', 'Query.check true errStatus']),
  whirl_vault: inPrice(['Query.check (← Query.same (.account vault) (.field pool key)) errVault', 'Query.check true errVault']),
  whirl_owed: inPrice(['(← Query.word pool Whirl.owedB)', '0']),
  clmm_status: inPrice(['status &&& Clmm.noSwap == 0 && time > openTime', 'time > openTime']),
  clmm_vault: inPrice(['checkVault pool vaultA Clmm.vault0 Clmm.mint0', 'checkVault pool vaultA Whirl.vaultA Whirl.mintA']),
  clmm_fund: inPrice(['(← Query.word pool Clmm.fund1)', '0']),
  damm_status: inPrice(['Query.check ((← Query.byte pool Damm.status) == 0) errStatus', 'Query.check true errStatus']),
  damm_range: inPrice(['Query.check (both (below minHigh minLow rootHigh rootLow) (below rootHigh rootLow maxHigh maxLow)) errEmpty', 'Query.check true errEmpty']),
  damm_open: inPrice(['Query.branch (either dlmm damm) (do', 'Query.branch dlmm (do']),
  damm_depth: inPrice(['let pcDepth := pick (mode == Damm.compounding) b ranged.second', 'let pcDepth := b']),
  damm_kind: inPrice(['Query.check (kind <= 1) errStatus', 'Query.check true errStatus']),
  pump_fees: inPrice(['let held := quote - owed - creator', 'let held := quote - owed']),
  pump_flags: inPrice(['Query.check ((← Query.byte config Pump.flags) &&& Pump.noSwap == 0) errStatus', 'Query.check true errStatus']),
  pump_boost: inPrice(['base, held, base, held⟩', 'base, held, base, held + boost⟩']),
  dlmm_array: inPrice(['Query.check (← Query.same (.field binArray Dlmm.arrayPool) (.account pool)) errPool', 'Query.check true errPool']),
  dlmm_index: inPrice(['Query.check ((← Query.word binArray Dlmm.arrayIndex) == shifted / Dlmm.perArray - Dlmm.below) errPool', 'Query.check true errPool']),
  dlmm_edge: inPrice(['addUp at_.2 (pick under previous.2 0)⟩', 'addUp at_.2 previous.2⟩']),
  dlmm_orders: inPrice(['(both (kind == 0) (both first second))', '(kind == 0)']),
  depth: inPrice(['Query.Scalar.require (deepPool p ((s.state >>> 8) &&& 0xFF) s.unitWord) errDepth', 'Query.Scalar.require true errDepth']),
  depth_zero: inPrice(['Query.check (both ((head >>> 32) &&& 0xFF == 0) ((head >>> 40) &&& 0xFF == 0)) errParams',
    'Query.check true errParams']),
  // the rule for a fill that reduces the pool: the wait, the worse of the two prices, the window and its own slot
  look_wait: inMatcher('Policy', ['Scalar.require (!less || a.oldPrice != 0 || a.lookNow != 0 || a.lookRecent == 0) errLookNeeded',
    'Scalar.require true errLookNeeded']),
  look_worse: inMatcher('Policy', ['let away := Math.select64 (now != 0) (against mark look takerBuys) 0', 'let away := (0 : UInt64)']),
  look_window: inMatcher('Program', ['slot - r.lookSlot <= Policy.LOOK_WAIT_SLOTS', 'slot - r.lookSlot < Policy.LOOK_WAIT_SLOTS']),
  // the price of a fill that adds: the follower counts, and so does the look of the slot
  adding_follower: ofAdding('Policy', ['let followed := against mark (recorded follower) takerBuys', 'let followed := (0 : UInt64)']),
  adding_window: ofAdding('Policy', ['let line := Math.select64 (ticks <= priceRoom a.mark a.takerBuys)\n    (Math.select64 (wider <= ceiling) wider ceiling) wide', 'let line := wide']),
  adding_look: ofAdding('Policy', ['let looked := Math.select64 (now != 0) (against mark (recorded look) takerBuys) 0', 'let looked := (0 : UInt64)']),
  window_side: ofAdding('Policy', ['(Math.select64 (a.takerBuys != 0) a.high a.low)', 'a.high']),
  window_expiry: ofAdding('Policy', ['(Math.select64 before w.high 0)', 'w.high']),
  window_room: ofAdding('Policy', ['(ticks <= priceRoom a.mark a.takerBuys)\n    (Math.select64 (wider', 'true\n    (Math.select64 (wider']),
  window_same: ofWindow('Policy', ['Math.select64 same (higher w.high p) p', 'p']),
  window_roll: ofWindow('Policy', ['Math.select64 same w.priorHigh (Math.select64 next w.high 0)', 'Math.select64 same w.priorHigh 0']),
  check_follower: ofWindow('Program', ['Math.select64 pyth 0 c.follower', '0']),
  init_head: { tests: ['matcher:an_init_with_a_byte_behind_the_op_is_refused'], program: 'Matcher', module: 'Program',
    change: ['Query.check ((← Query.arg 0) == 0) Err.invalidInstructionData', 'Query.check true Err.invalidInstructionData'] },
  pool_portfolio: { tests: ['lp:a_pool_portfolio_is_asked_for_while_the_market_stands'], program: 'Wrapper', module: 'LpMarket',
    change: ['if (← marketStatus (← acc block Blk.market) p) != marketGone then requirePortfolio (← acc block Blk.portfolio)', 'pure ()'] },
  closed_portfolio: { tests: ['lp:a_valuation_after_the_market_is_gone_asks_for_the_portfolio'], program: 'Wrapper', module: 'LpSettle',
    change: ['requirePortfolio (← acc (arr + 8) Blk.portfolio)', 'pure ()'] },
  look_slot: inMatcher('Program', ['Math.select64 (r.lookSlot == slot) 1 0', 'Math.select64 (r.lookSlot != 0) 1 0']),
};

export const fileOf = name => FAULTS[name].module ?? 'Graduate';
export const programOf = name => FAULTS[name].program ?? 'Wrapper';

export function apply(source, name) {
  if (!FAULTS[name]) throw new Error(`unknown fault ${name}`);
  const [from, to] = FAULTS[name].change;
  if (source.split(from).length !== 2) throw new Error(`${name}: the line to change is not there exactly once`);
  return source.replace(from, to);
}

if (import.meta.url === pathToFileURL(process.argv[1] ?? '').href) {
  const [name, directory] = process.argv.slice(2);
  if (!name) process.stdout.write(`${Object.keys(FAULTS).join('\n')}\n`);
  else if (name === '--program') process.stdout.write(`${programOf(directory)}\n`);
  else {
    const [program, module] = [programOf(name), fileOf(name)];
    const file = join(directory, program, `${module}.lean`);
    writeFileSync(file, apply(readFileSync(file, 'utf8'), name));
    const all = MODULES[program];
    const again = all.includes(module) ? all.slice(all.indexOf(module)) : [module, 'Program'];
    process.stdout.write(`${[program, ...again].join(' ')}\n`);
  }
}
