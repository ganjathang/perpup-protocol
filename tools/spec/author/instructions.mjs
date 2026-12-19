// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
// Authoring input for spec/instructions.json and spec/errors.json.
import {contracts as CONTRACTS} from './cpi.mjs';

const accounts = rows => rows.map(([name, f, desc], index) => ({index, name, signer: f.includes('S'), writable: f.includes('W'), ...(f.includes('O') ? {optional: true} : {}), desc}));
const SZ = {u8: 1, i8: 1, u16: 2, u32: 4, u64: 8, pubkey: 32};
const data = rows => { let off = 0; return rows.map(([name, type, desc]) => { const f = {offset: off, size: SZ[type], type, name, desc}; off += f.size; return f; }); };

/** One CPI invocation: the contract, the instruction account passed for each contract account, and its condition. */
function inv(contract, map = {}, when = null, {bind = null, form = null} = {}) {
  const c = CONTRACTS.find(x => x.id === contract);
  if (!c) throw new Error(`unknown contract ${contract}`);
  const used = form ? c.accounts.slice(0, form) : c.accounts;
  const passed = Object.fromEntries(used.map(a => [a.name, map[a.name] ?? a.name]));
  for (const k of Object.keys(map)) if (!(k in passed)) throw new Error(`${contract} has no account ${k}`);
  // bind: the value this invocation writes into each contract field that declares a binding; form: the number of accounts passed.
  return {contract, ...(when ? {when} : {}), ...(form ? {form} : {}), accounts: passed, ...(bind ? {bind} : {})};
}
/** The account creation procedure of SPEC 4.3 for `target`, paid by `payer`. */
const createInvs = (target, payer) => [
  inv('system.transfer', {from: payer, to: target}, 'the target holds less than the rent-exempt minimum'),
  inv('system.allocate', {account: target}),
  inv('system.assign', {account: target}),
];
const xfer = (source, destination, authority, mint = 'quoteMint', when = null, amount = null) => inv('token.transferChecked', {source, mint, destination, authority}, when, amount ? {bind: {amount}} : {});
const burn = (account, authority, when = null, amount = 'shares') => inv('token.burn', {account, mint: 'shareMint', authority}, when, {bind: {amount}});
const init3 = (account, mint = 'quoteMint', when = null) => inv('token.initializeAccount3', {account, mint}, when);

const checks = rows => rows.map(([error, rule, invs, phase], i) => {
  const calls = error === 'callee' || error === 'create';
  if (calls !== Array.isArray(invs)) throw new Error(`row "${rule.slice(0, 60)}" must carry its invocations exactly when it is a callee or create row`);
  // A create row that applies only in some states says so in its rule ("When x: create ..."); the condition is also structured.
  const when = error === 'create' && rule.startsWith('When ') ? rule.slice(5, rule.indexOf(':')) : null;
  return {n: i + 1, error, rule, ...(when ? {when} : {}), ...(calls ? {cpi: invs} : {}), ...(phase ? {phase} : {})};
});
const inPhase = (phase, rows) => rows.map(([e, r, invs]) => [e, r, invs, phase]);
/** Phase list with the check numbers and CPI contracts of each phase filled in from the checks. */
const phased = (cs, defs) => defs.map(d => {
  const mine = cs.filter(c => c.phase === d.id);
  const ns = mine.map(c => c.n);
  if (ns.length === 0) throw new Error(`phase ${d.id} (${d.name}) has no check`);
  if (ns[ns.length - 1] - ns[0] + 1 !== ns.length) throw new Error(`phase ${d.id} is not contiguous`);
  const span = ns.length === 1 ? `Check ${ns[0]}.` : `Checks ${ns[0]} to ${ns[ns.length - 1]}.`;
  const cpi = [...new Set(mine.flatMap(c => (c.cpi ?? []).map(x => x.contract)))];
  return {id: d.id, name: d.name, cpi, steps: `${span}${d.note ? ` ${d.note}` : ''}`, onFailure: d.onFailure};
});
const withPhases = (ix, rows, defs) => { const cs = checks(rows); return {...ix, checks: cs, phases: phased(cs, defs)}; };

const IID = 'InvalidInstructionData';
const MRS = 'MissingRequiredSignature';
const CALL = 'callee';
const CREATE = 'create';

const TREASURY = 'treasury is a treasury account (SPEC 4.4).';
const CURVE_RW = 'curve is writable, owned by Launch, 408 bytes, magic PUCURVE3.';
const CURVE_RO = 'curve is owned by Launch, 408 bytes, magic PUCURVE3.';
const MINT_STATE = 'mintState is PDA mintState of curve.mint, writable, owned by Launch, 64 bytes, magic PUMINT01';
const DUP = [901, 'No account appears twice in the account list.'];
const DUPF = [1001, 'No account appears twice in the account list.'];
const TOKEN = 'tokenProgram is SPL Token and executable';
const DEX_RULE = [901, 'dex = DEX, owned by the Core program, 136 bytes, magic PDEX; dex.quoteMint = QUOTE_MINT; dex.decimals = 6; dexVault = dex.vaultPda; dexVault is a plain quote token account (SPEC 4.4) whose token owner is dexVault itself.'];
const mk = (what, size, owner, payer = 'payer') => [CREATE, `Create ${what} (${size} bytes, owner ${owner}) by the procedure of SPEC 4.3.`, createInvs(what, payer)];
const FRESH = t => `now >= 0; ${t} >= 0; when ${t} > now, ${t} - now <= 30, otherwise now - ${t} <= 60`;
const SLOT_FRESH = 'signedSlot <= slot and slot - signedSlot <= 150';

// ---------------------------------------------------------------- Launch
const openAccounts = [
  ['payer', 'WS', 'Pays the rent of the created accounts. Gains no right.'],
  ['mintState', 'W', 'PDA mintState of the mint.'],
  ['curve', 'W', 'PDA curve of (mint, epoch).'],
  ['shareMint', 'W', 'PDA shareMint of the curve.'],
  ['escrow', 'W', 'PDA escrow of the curve.'],
  ['feeEscrow', 'W', 'PDA feeEscrow of the curve.'],
  ['quoteMint', '', 'QUOTE_MINT.'],
  ['tokenProgram', '', 'SPL Token.'],
  ['systemProgram', '', 'System program.'],
  ['dex', '', 'DEX. Must be initialized for QUOTE_MINT.'],
  ['dexVault', '', 'The DEX quote token account stored in the DEX.'],
];
const openData = [['opcode', 'u8', ''], ['mint', 'pubkey', 'The Mainnet token mint.'], ['tier', 'u8', 'Tier id.']];
const curveCreates = [
  mk('curve', 408, 'Launch'),
  mk('shareMint', 82, 'SPL Token'),
  [CALL, 'Token InitializeMint2 of shareMint: 6 decimals, mint authority curve, no freeze authority.', [inv('token.initializeMint2', {mint: 'shareMint'})]],
  mk('escrow', 165, 'SPL Token'),
  [CALL, 'Token InitializeAccount3 of escrow: mint QUOTE_MINT, token owner curve.', [init3('escrow')]],
  mk('feeEscrow', 165, 'SPL Token'),
  [CALL, 'Token InitializeAccount3 of feeEscrow: mint QUOTE_MINT, token owner curve.', [init3('feeEscrow')]],
];
const curveInit = epoch => `Curve: every byte zero (so feeCarry = 0), then magic, phase 0, bump, tier, epoch ${epoch}, mint, shareMint, escrow, feeEscrow, target = TARGET[tier], virtualQuote = 19 x target, virtualShares = 4,000 x target.`;

const tradeAccounts = who => [
  [who, 'S', `The ${who}.`],
  ['curve', 'W', ''],
  ['shareMint', 'W', 'curve.shareMint.'],
  [`${who}Shares`, 'W', `Share token account ${who === 'buyer' ? 'that receives the minted shares' : 'the shares are burned from'}. Checked by the Token program only.`],
  ['quoteMint', '', 'QUOTE_MINT.'],
  ['escrow', 'W', 'curve.escrow.'],
  [`${who}Quote`, 'W', `Quote token account of the ${who}. Checked by the Token program only.`],
  ['feeEscrow', 'W', 'curve.feeEscrow.'],
  ['tokenProgram', '', 'SPL Token.'],
];
const TRADE_BIND = [901, `${TOKEN}; shareMint = curve.shareMint; escrow = curve.escrow; feeEscrow = curve.feeEscrow; quoteMint = QUOTE_MINT.`];
const buyChecks = form => [
  [IID, `Opcode 1 with ${form} accounts and 17 data bytes.`],
  DUP,
  [MRS, 'buyer is a signer.'],
  [901, CURVE_RW],
  TRADE_BIND,
  [900, 'curve.phase = 0 (Open).'],
  [900, 'curve.reserve < curve.target.'],
  [913, 'supply > 0 or curve.reserve = 0, where supply is the share mint supply. A reserve without holders is recovered by ResetEmptyCurve, never bought into.'],
  [902, 'spend > 0, where budget = floor(amount x 10,000 / 10,095) and spend = min(budget, target - reserve).'],
  [903, 'shares > 0 and shares < virtualShares and shares >= minimumShares, where shares = floor(spend x virtualShares / (virtualQuote + spend)).'],
  [902, 'spend + fee <= amount, where fee = ceil(spend x 95 / 10,000).'],
  [904, 'The escrow token balance is at least curve.reserve.'],
  [CALL, 'Token TransferChecked of spend from buyerQuote to escrow, then of fee from buyerQuote to feeEscrow (authority buyer, 6 decimals); Token MintTo of shares to buyerShares (authority curve).', [xfer('buyerQuote', 'escrow', 'buyer', 'quoteMint', null, 'spend'), xfer('buyerQuote', 'feeEscrow', 'buyer', 'quoteMint', null, 'fee'), inv('token.mintTo', {mint: 'shareMint', destination: 'buyerShares', authority: 'curve'}, null, {bind: {amount: 'shares'}})]],
  [904, 'After the transfers: escrow balance = balance before + spend, feeEscrow balance = balance before + fee, share supply = supply before + shares.'],
];
const buyEffects = 'virtualQuote += spend; virtualShares -= shares; reserve += spend.';

const evidenceChecks = [
  [905, 'marketFeed is owned by FEED and is 240 bytes long.'],
  [905, 'marketFeed.discriminator = 0xCDF47E9D6323F122, verificationLevel = 1, exponent = -6.'],
  [905, 'marketFeed.feedId = curve.mint.'],
  [905, '0 < price <= MAX_PRICE, where price = marketFeed.price.'],
  [914, 'GRADUATE_MIN_PRICE <= price <= GRADUATE_MAX_PRICE.'],
  [905, 'marketFeed.conf <= floor(price x 500 / 10,000) (the Adapter and Matcher confidence bounds, both 500 bps).'],
  [906, `Fresh time: ${FRESH('publishTime')}; and postedSlot <= slot. now is Clock.unix_timestamp, slot is Clock.slot, publishTime and postedSlot are the market feed's.`],
  [906, `Fresh signature: ${SLOT_FRESH}, for the market feed's signedSlot.`],
];
const termsChecks = [
  [915, 'fillQuantity > 0, where depth = marketFeed.depthA + marketFeed.depthB, riskBase = min(target, floor(depth x 15 / 100)), inventoryNotional = floor(riskBase / 15), oiNotional = floor(riskBase x 4 / 45), fillNotional = floor(riskBase / 90), and each quantity = floor(notional x 1,000,000 / price).'],
  [915, 'oiQuantity <= 10,000,000,000,000 (UPSTREAM_MAX_OI). No cap is ever clamped.'],
  [915, 'ceil(oiQuantity x price / 1,000,000) <= 100,000,000,000,000 (MAX_GRADUATION_OI_NOTIONAL).'],
];

const POOL_ACCOUNTS = [
  ['curve', 'W', ''],
  ['shareMint', 'W', 'curve.shareMint.'],
  ['market', 'W', 'curve.market.'],
  ['portfolio', 'W', 'curve.portfolio: the Core portfolio that holds the pool, owned by the curve.'],
  ['marketFeed', '', 'curve.marketFeed.'],
  ['rewardAuthority', '', 'PDA rewardAuthority of the curve: the market\'s rewardRecipient.'],
  ['feeEscrow', 'W', 'curve.feeEscrow.'],
  ['dex', 'W', 'DEX.'],
  ['dexVault', 'W', 'The DEX quote token account. Checked by Core.'],
  ['quoteMint', '', 'QUOTE_MINT.'],
  ['tokenProgram', '', 'SPL Token.'],
  ['coreProgram', '', 'CORE_PROGRAM.'],
];
const POOL_BIND = [901, `shareMint = curve.shareMint; market = curve.market; portfolio = curve.portfolio; marketFeed = curve.marketFeed; feeEscrow = curve.feeEscrow; rewardAuthority is the canonical PDA for "rwrd" and the curve key, and its canonical bump equals curve.rewardBump; dex = DEX; quoteMint = QUOTE_MINT; coreProgram and tokenProgram are the compiled ids and executable.`];
const POOL_SHAPE = [901, 'portfolio is owned by the Core program, 976 bytes, magic PFLO, and portfolio.owner = the curve key.'];
const LEGS_FRESH = 'Every leg slot of the portfolio with active != 0 and side != 0 has market = curve.market, lastRefreshSlot = Clock.slot, bankruptMark = 0, entryK = market.kLong (side 1) or market.kShort (side 2), when market.lastOracleSlot = Clock.slot also postOracle = 1, lockedMm >= cachedMm, cachedMm = margin(market.mmBps) and cachedIm = margin(market.imBps), where margin is the upstream margin formula of SPEC 10.2 on the market\'s current mark, open interest and raw totals';
const OPEN_LEG = 'the portfolio has a leg slot with active != 0 and side != 0';
/** Fee settlement: the first step of every instruction that mints, burns or pays pool value (SPEC 9.2). */
const settleChecks = [
  [CALL, 'When the market is live (SPEC 4.5) and accrued > 0, where accrued = market.rewardAccrued: Core ClaimReward of accrued to feeEscrow (cpi core.claimReward). Otherwise accrued counts as 0 below.', [inv('core.claimReward', {destination: 'feeEscrow'}, 'the market is live and accrued > 0', {bind: {amount: 'accrued'}})]],
  [CALL, 'When lpPart > 0, where lpPart = 0 and carry = curve.feeCarry when accrued = 0 or the market status byte is 2 (Resolved); else, in exact arithmetic, total = accrued x 8,000 + curve.feeCarry, lpPart = floor(total / 10,000) and carry = total - lpPart x 10,000: Core DepositCollateral of lpPart from feeEscrow into the portfolio (authority curve; cpi core.depositCollateral).', [inv('core.depositCollateral', {payer: 'curve', source: 'feeEscrow'}, 'lpPart > 0', {bind: {amount: 'lpPart'}})]],
  [904, 'After these CPIs: feeEscrow balance = balance before + accrued - lpPart; portfolio.capital = capital before + lpPart; and, when a claim was made, market.rewardAccrued = 0.'],
];
const SETTLE_EFFECT = 'curve.feeCarry = carry (the remainder of the fee split, below 10,000, carried to the next settlement).';
/** What the pool is worth and whether it may be priced now: ported from the upstream Vault (SPEC 10.2). */
const navChecks = [
  [CALL, 'When the market is live (SPEC 4.5), its status byte is 2 (Resolved) and the portfolio has a leg slot with active != 0 and marketId = curve.marketId: Core ClaimResolved for the portfolio (cpi core.claimResolved). Otherwise no CPI.', [inv('core.claimResolved', {}, 'the market is live and Resolved and the portfolio has the leg slot')]],
  [901, `When ${OPEN_LEG}: the market is live (SPEC 4.5), market.dex = DEX and its status byte is 0, 1 or 2.`],
  [922, `${LEGS_FRESH}.`],
  [905, `When the market is live with status byte 0 (Active) and ${OPEN_LEG}: marketFeed is owned by FEED, 240 bytes, discriminator 0xCDF47E9D6323F122, verificationLevel = 1, exponent = -6, feedId = curve.mint; 0 < price <= MAX_PRICE, where price = marketFeed.price; and marketFeed.conf <= floor(price x 500 / 10,000).`],
  [906, `Under the same condition: ${FRESH('publishTime')}; and postedSlot <= Clock.slot; for the market feed\'s publishTime and postedSlot.`],
  [927, 'Under the same condition: market.markPrice = price.'],
];
const POOL = 'with the pool values of SPEC 10.1, read after the checks above: A = share mint supply, L = curve.lockedShares, T = A + L, F = portfolio.capital, E = F + portfolio.totalLockedMm, I = portfolio.totalIm, residual = the sum of posPnl over the leg slots with active != 0, Q = 0 when I > floor(E / 5), else min(F, E - 5 x I), and reserve = E - Q';
const NO_LEG = 'the portfolio has no leg slot with active != 0 and side != 0';
/** Core WithdrawCollateral in its two account forms: seven accounts for a flat portfolio, eight with the market as trailing account. */
const withdrawInvs = destination => [
  inv('core.withdrawCollateral', {owner: 'curve', destination}, `pay > 0 and ${NO_LEG}`, {bind: {amount: 'pay'}, form: 7}),
  inv('core.withdrawCollateral', {owner: 'curve', destination}, `pay > 0 and ${OPEN_LEG}`, {bind: {amount: 'pay'}, form: 8}),
];

const graduateRows = [
  ...inPhase(1, [
    [IID, 'Opcode 6 with 20 accounts and 1 data byte.'],
    DUP,
    [MRS, 'payer is a signer and writable.'],
    [901, CURVE_RW],
    [900, 'curve.phase is 0 or 1 and curve.reserve = curve.target.'],
    [901, `systemProgram is the System program; ${TOKEN}; coreProgram, adapterProgram and matcherProgram are the compiled ids and executable; quoteMint = QUOTE_MINT; escrow = curve.escrow; shareMint = curve.shareMint; feeEscrow = curve.feeEscrow.`],
    DEX_RULE,
    [913, 'The share mint supply is greater than 0.'],
  ]),
  ...inPhase(2, [...evidenceChecks, ...termsChecks]),
  ...inPhase(3, [
    [901, 'oracleAuthority is PDA oracleAuthority of adapterState under adapterProgram; market, adapterState, portfolio, matcherCtx and releaseEscrow are the PDAs of the curve.'],
  ]),
  ...inPhase(4, [
    mk('market', 464, 'Core'),
    mk('adapterState', 312, 'Adapter'),
    mk('portfolio', 976, 'Core'),
    mk('matcherCtx', '1,856', 'Matcher'),
    mk('releaseEscrow', 165, 'SPL Token'),
    [CALL, 'Token InitializeAccount3 of releaseEscrow: mint QUOTE_MINT, token owner curve.', [init3('releaseEscrow')]],
  ]),
  ...inPhase(5, [[CALL, 'Core CreateMarket (cpi core.createMarket) with initial price = price and maxOi = oiQuantity.', [inv('core.createMarket')]]]),
  ...inPhase(6, [
    [904, 'The feeEscrow token balance is at least bufferSeed = floor(target x 80 / 10,000).'],
    [CALL, 'Core DepositBuffer of bufferSeed from feeEscrow (cpi core.depositBuffer).', [inv('core.depositBuffer', {depositor: 'curve', sourceToken: 'feeEscrow'}, null, {bind: {amount: 'bufferSeed'}})]],
  ]),
  ...inPhase(7, [[CALL, 'Adapter InitAdapter (cpi adapter.initAdapter).', [inv('adapter.initAdapter', {admin: 'payer', feed: 'marketFeed'})]]]),
  ...inPhase(8, [[CALL, 'Core InitPortfolio with the curve as owner (cpi core.initPortfolio).', [inv('core.initPortfolio', {owner: 'curve'})]]]),
  ...inPhase(9, [
    [904, 'funds >= target, where funds is the escrow token balance.'],
    [CALL, 'Core DepositCollateral of funds from escrow into the portfolio (authority curve; cpi core.depositCollateral).', [inv('core.depositCollateral', {payer: 'curve', source: 'escrow'}, null, {bind: {amount: 'funds'}})]],
  ]),
  ...inPhase(10, [[CALL, 'Matcher InitOracleAmm with maxInvQty = inventoryQuantity and maxFillQty = fillQuantity (cpi matcher.initOracleAmm).', [inv('matcher.initOracleAmm', {feed: 'marketFeed'})]]]),
  ...inPhase(11, [[CALL, 'Core SetPortfolioMatcher binding matcherCtx to the portfolio (owner curve; cpi core.setPortfolioMatcher).', [inv('core.setPortfolioMatcher', {owner: 'curve'})]]]),
  ...inPhase(12, [
    [904, 'The escrow token balance is 0; portfolio.capital = funds; portfolio.owner = the curve key; portfolio.matcherCtx = the key of matcherCtx; market.buffer >= bufferSeed; market.rewardRecipient = the reward authority address.'],
  ]),
];
const graduatePhases = [
  {id: 1, name: 'Curve and bindings', onFailure: 'Nothing was written.'},
  {id: 2, name: 'Evidence and terms', note: 'A pure function of (curve.target, marketFeed, Clock): price, depth, lotExp and the three quantity caps.', onFailure: 'Nothing was written.'},
  {id: 3, name: 'Addresses', note: 'Also derives the bumps of the PDAs that sign later and the key and bump of PDA rewardAuthority.', onFailure: 'Nothing was written.'},
  {id: 4, name: 'Create accounts', onFailure: 'The transaction is rolled back.'},
  {id: 5, name: 'Create the market', onFailure: 'The callee\'s error is returned; rolled back.'},
  {id: 6, name: 'Fund the bad-debt buffer', onFailure: '904 or the callee\'s error; rolled back.'},
  {id: 7, name: 'Bind the oracle adapter', onFailure: 'The callee\'s error is returned; rolled back.'},
  {id: 8, name: 'Create the pool portfolio', onFailure: 'The callee\'s error is returned; rolled back.'},
  {id: 9, name: 'Deposit the reserve', note: 'The whole escrow balance is deposited, including quote sent to the escrow outside Buy.', onFailure: '904 or the callee\'s error; rolled back.'},
  {id: 10, name: 'Create the matcher', onFailure: 'The callee\'s error is returned; rolled back.'},
  {id: 11, name: 'Bind the matcher', onFailure: 'The callee\'s error is returned; rolled back.'},
  {id: 12, name: 'Postconditions and commit', note: 'Then the effects.', onFailure: '904; rolled back.'},
];

export const launch = [
  {id: 'launch.open', name: 'Open', opcode: 0, forms: [{accounts: 11, dataLength: 34}],
    summary: 'Opens the first curve (epoch 0) of a mint. Permissionless.',
    accounts: accounts(openAccounts), data: data(openData),
    checks: checks([
      [IID, 'Opcode 0 with 11 accounts and 34 data bytes.'],
      DUP,
      [MRS, 'payer is a signer and writable.'],
      [901, `${TOKEN}; systemProgram is the System program.`],
      [901, 'quoteMint = QUOTE_MINT, owned by SPL Token, 82 bytes, initialized, 6 decimals.'],
      DEX_RULE,
      [901, 'mint is not all zero and is not FEED_QUOTE_MINT (FEED never accepts an observation of either, so such a curve could never graduate).'],
      [920, 'tier is a tier id compiled into this build.'],
      [901, 'mintState is PDA mintState of mint; curve is PDA curve of (mint, 0); shareMint, escrow and feeEscrow are the PDAs of that curve.'],
      mk('mintState', 64, 'Launch'),
      ...curveCreates,
    ]),
    effects: ['Mint state: every byte zero, then magic, bump, currentEpoch 0, mint.', curveInit('0')]},
  {id: 'launch.relaunch', name: 'Relaunch', opcode: 8, forms: [{accounts: 13, dataLength: 34}],
    summary: 'Opens the next curve epoch of a mint after the previous curve has graduated and its market is resolved or closed. Permissionless.',
    accounts: accounts([...openAccounts, ['previousCurve', '', 'PDA curve of (mint, mintState.currentEpoch).'], ['previousMarket', '', 'previousCurve.market.']]),
    data: data(openData),
    checks: checks([
      [IID, 'Opcode 8 with 13 accounts and 34 data bytes.'],
      DUP,
      [MRS, 'payer is a signer and writable.'],
      [901, `${TOKEN}; systemProgram is the System program.`],
      [901, 'quoteMint = QUOTE_MINT, owned by SPL Token, 82 bytes, initialized, 6 decimals.'],
      DEX_RULE,
      [920, 'tier is a tier id compiled into this build.'],
      [901, 'mintState is PDA mintState of mint, writable, owned by Launch, 64 bytes, magic PUMINT01, and mintState.mint = mint.'],
      [900, 'e < 65,535, where e = mintState.currentEpoch.'],
      [901, 'previousCurve is PDA curve of (mint, e), owned by Launch, 408 bytes, magic PUCURVE3.'],
      [921, 'previousCurve.phase = 2 (Graduated).'],
      [901, 'previousMarket = previousCurve.market.'],
      [921, 'previousMarket is closed (SPEC 4.5), or it is live and its status byte is 2 (Resolved).'],
      [901, 'curve is PDA curve of (mint, e + 1); shareMint, escrow and feeEscrow are the PDAs of that curve.'],
      ...curveCreates,
    ]),
    effects: ['Mint state: currentEpoch = e + 1.', curveInit('e + 1')]},
  {id: 'launch.buy', name: 'Buy', opcode: 1, forms: [{accounts: 9, dataLength: 17}],
    summary: 'Buys LP shares on an open curve.',
    accounts: accounts(tradeAccounts('buyer')),
    data: data([['opcode', 'u8', ''], ['amount', 'u64', 'Most quote atoms the buyer pays, fee included.'], ['minimumShares', 'u64', 'Least share atoms accepted.']]),
    checks: checks([...buyChecks(9), [900, 'When the purchase made reserve = target and curve.reopened = 0: now >= 0, where now is Clock.unix_timestamp.']]),
    effects: [buyEffects, 'When reserve = target and curve.reopened = 0: phase = 1 (Frozen), frozenAt = Clock.unix_timestamp. When curve.reopened = 1 the curve stays Open at the target (buys are refused because the reserve is full, sales work) until Graduate.']},
  {id: 'launch.sell', name: 'Sell', opcode: 3, forms: [{accounts: 9, dataLength: 18}],
    summary: 'Sells LP shares back to an open curve.',
    accounts: accounts(tradeAccounts('seller')),
    data: data([['opcode', 'u8', ''], ['shares', 'u64', 'Share atoms to burn.'], ['minimumQuote', 'u64', 'Least net quote atoms accepted.'], ['flags', 'u8', 'Bit 0: accept a net payout of zero.']]),
    checks: checks([
      [IID, 'Opcode 3 with 9 accounts and 18 data bytes.'],
      DUP,
      [MRS, 'seller is a signer.'],
      [901, CURVE_RW],
      TRADE_BIND,
      [901, 'sellerShares is owned by SPL Token and 165 bytes long, and its token owner field is neither the System program nor the incinerator address (the Token program lets anyone burn from such accounts; a burn there entitles nobody to a payment).'],
      [900, 'curve.phase = 0 (Open).'],
      [902, 'shares > 0 and shares <= supply.'],
      [904, 'output <= reserve and output <= virtualQuote, where output = reserve when shares = supply, else floor(shares x virtualQuote / (virtualShares + shares)).'],
      [902, 'flags <= 1.'],
      [911, 'net > 0 or flags bit 0 is set, where fee = 0 when output = 0, else min(ceil(output x 95 / 10,000), output - 1), and net = output - fee.'],
      [903, 'net >= minimumQuote.'],
      [904, 'The escrow token balance is at least curve.reserve.'],
      [CALL, 'Token Burn of shares from sellerShares (authority seller); when net > 0, TransferChecked of net from escrow to sellerQuote; when fee > 0, TransferChecked of fee from escrow to feeEscrow (authority curve, 6 decimals).', [burn('sellerShares', 'seller'), xfer('escrow', 'sellerQuote', 'curve', 'quoteMint', 'net > 0', 'net'), xfer('escrow', 'feeEscrow', 'curve', 'quoteMint', 'fee > 0', 'fee')]],
      [904, 'After the transfers: escrow balance = balance before - output and share supply = supply before - shares.'],
    ]),
    effects: ['reserve -= output; virtualQuote -= output; virtualShares += shares.']},
  {id: 'launch.reopen', name: 'Reopen', opcode: 5, forms: [{accounts: 1, dataLength: 1}],
    summary: 'Reopens a frozen curve 600 s after the freeze. Permissionless; moves no funds.',
    accounts: accounts([['curve', 'W', '']]),
    data: data([['opcode', 'u8', '']]),
    checks: checks([
      [IID, 'Opcode 5 with 1 account and 1 data byte.'],
      [901, CURVE_RW],
      [900, 'curve.phase = 1 (Frozen).'],
      [909, 'now >= curve.frozenAt and now - curve.frozenAt >= 600, where now is Clock.unix_timestamp.'],
    ]),
    effects: ['phase = 0 (Open); reopened = 1; frozenAt = 0.']},
  withPhases({id: 'launch.graduate', name: 'Graduate', opcode: 6, forms: [{accounts: 20, dataLength: 1}],
    summary: 'Migrates a curve at its target into a new market of the unmodified upstream Core, Matcher and Oracle Adapter, with the reserve as the capital of a Core portfolio the curve owns. One instruction. Permissionless.',
    accounts: accounts([
      ['payer', 'WS', 'Pays the rent of the five created accounts. Gains no right.'],
      ['curve', 'W', ''],
      ['systemProgram', '', 'System program.'],
      ['tokenProgram', '', 'SPL Token.'],
      ['coreProgram', '', 'CORE_PROGRAM.'],
      ['adapterProgram', '', 'ADAPTER_PROGRAM.'],
      ['matcherProgram', '', 'MATCHER_PROGRAM.'],
      ['quoteMint', '', 'QUOTE_MINT.'],
      ['escrow', 'W', 'curve.escrow.'],
      ['shareMint', '', 'curve.shareMint.'],
      ['dex', 'W', 'DEX.'],
      ['dexVault', 'W', 'The DEX quote token account stored in the DEX.'],
      ['market', 'W', 'PDA market of the curve.'],
      ['oracleAuthority', '', 'PDA oracleAuthority of adapterState under the Adapter program.'],
      ['adapterState', 'W', 'PDA adapterState of the curve.'],
      ['portfolio', 'W', 'PDA portfolio of the curve.'],
      ['matcherCtx', 'W', 'PDA matcherCtx of the curve.'],
      ['releaseEscrow', 'W', 'PDA releaseEscrow of the curve.'],
      ['marketFeed', '', 'A FEED market feed of curve.mint.'],
      ['feeEscrow', 'W', 'curve.feeEscrow.'],
    ]),
    data: data([['opcode', 'u8', '']]),
    effects: ['phase = 2 (Graduated); frozenAt = 0; graduatedAt = Clock.unix_timestamp; reserve = 0; lotExp = marketFeed.lotExp; rewardBump; market, portfolio, matcherCtx, releaseEscrow, marketFeed (keys); lockedShares = 0, lockEpoch = 0; marketId; migrationPrice = price; migrationDepth = depth; bufferSeed. virtualQuote and virtualShares keep their last values.']},
  graduateRows, graduatePhases),
  {id: 'launch.settleFees', name: 'SettleFees', opcode: 9, forms: [{accounts: 10, dataLength: 1}],
    summary: 'Claims the market\'s accrued reward, deposits the pool\'s part into the pool portfolio and leaves the treasury\'s part in the fee escrow. Permissionless. Deposit, Redeem, SettleLocked and RecoverOrphan do the same as their first step.',
    accounts: accounts([
      ['curve', 'W', ''],
      ['market', 'W', 'curve.market.'],
      ['portfolio', 'W', 'curve.portfolio.'],
      ['rewardAuthority', '', 'PDA rewardAuthority of the curve.'],
      ['feeEscrow', 'W', 'curve.feeEscrow.'],
      ['dex', 'W', 'DEX.'],
      ['dexVault', 'W', 'The DEX quote token account. Checked by Core.'],
      ['quoteMint', '', 'QUOTE_MINT.'],
      ['tokenProgram', '', 'SPL Token.'],
      ['coreProgram', '', 'CORE_PROGRAM.'],
    ]),
    data: data([['opcode', 'u8', '']]),
    checks: checks([
      [IID, 'Opcode 9 with 10 accounts and 1 data byte.'],
      DUP,
      [901, CURVE_RW],
      [900, 'curve.phase = 2 (Graduated).'],
      [901, 'market = curve.market; portfolio = curve.portfolio; feeEscrow = curve.feeEscrow; rewardAuthority is the canonical PDA for "rwrd" and the curve key, and its canonical bump equals curve.rewardBump; dex = DEX; quoteMint = QUOTE_MINT; coreProgram and tokenProgram are the compiled ids and executable.'],
      POOL_SHAPE,
      ...settleChecks,
    ]),
    effects: [SETTLE_EFFECT]},
  {id: 'launch.sweep', name: 'Sweep', opcode: 10, forms: [{accounts: 5, dataLength: 1}],
    summary: 'Moves the treasury\'s money in the fee escrow to a treasury account: before graduation the curve fees above the buffer seed, afterwards the whole balance (the treasury\'s part of settled trading fees). Permissionless.',
    accounts: accounts([
      ['curve', '', ''],
      ['feeEscrow', 'W', 'curve.feeEscrow.'],
      ['quoteMint', '', 'QUOTE_MINT.'],
      ['treasury', 'W', 'A treasury account.'],
      ['tokenProgram', '', 'SPL Token.'],
    ]),
    data: data([['opcode', 'u8', '']]),
    checks: checks([
      [IID, 'Opcode 10 with 5 accounts and 1 data byte.'],
      DUP,
      [901, CURVE_RO],
      [901, `${TOKEN}; quoteMint = QUOTE_MINT; feeEscrow = curve.feeEscrow.`],
      [901, TREASURY],
      [CALL, 'When amount > 0: Token TransferChecked of amount from feeEscrow to treasury (authority curve, 6 decimals). After graduation amount = balance; before, amount = balance - min(balance, floor(target x 80 / 10,000)). When amount = 0 the instruction ends here with success.', [xfer('feeEscrow', 'treasury', 'curve', 'quoteMint', 'amount > 0', 'amount')]],
      [904, 'After the transfer: feeEscrow balance = balance before - amount.'],
    ]),
    effects: ['No field of the curve changes.']},
  {id: 'launch.resetEmptyCurve', name: 'ResetEmptyCurve', opcode: 11, forms: [{accounts: 7, dataLength: 2}],
    summary: 'On a curve that has not graduated and has no share outstanding: sends what is left in the escrow and in the fee escrow to a treasury account, returns the curve to its initial state and sets its tier. Permissionless.',
    accounts: accounts([
      ['curve', 'W', ''],
      ['shareMint', '', 'curve.shareMint.'],
      ['escrow', 'W', 'curve.escrow.'],
      ['quoteMint', '', 'QUOTE_MINT.'],
      ['treasury', 'W', 'A treasury account.'],
      ['tokenProgram', '', 'SPL Token.'],
      ['feeEscrow', 'W', 'curve.feeEscrow.'],
    ]),
    data: data([['opcode', 'u8', ''], ['tier', 'u8', 'Tier id of the reset curve.']]),
    checks: checks([
      [IID, 'Opcode 11 with 7 accounts and 2 data bytes.'],
      DUP,
      [901, CURVE_RW],
      [901, `${TOKEN}; quoteMint = QUOTE_MINT; shareMint = curve.shareMint; escrow = curve.escrow; feeEscrow = curve.feeEscrow.`],
      [900, 'curve.phase is 0 or 1.'],
      [919, 'The share mint supply is 0.'],
      [920, 'tier is a tier id compiled into this build.'],
      [901, TREASURY],
      [CALL, 'When the escrow balance is greater than 0: Token TransferChecked of the whole balance from escrow to treasury (authority curve, 6 decimals).', [xfer('escrow', 'treasury', 'curve', 'quoteMint', 'the escrow balance is greater than 0', 'the escrow balance')]],
      [CALL, 'When the feeEscrow balance is greater than 0: Token TransferChecked of the whole balance from feeEscrow to treasury (authority curve, 6 decimals). With no share outstanding the curve fees collected so far are the treasury\'s, the buffer seed included: later purchases collect the seed again.', [xfer('feeEscrow', 'treasury', 'curve', 'quoteMint', 'the feeEscrow balance is greater than 0', 'the feeEscrow balance')]],
      [904, 'After the transfers the escrow balance and the feeEscrow balance are 0.'],
    ]),
    effects: ['tier = tier; target = TARGET[tier]; virtualQuote = 19 x target; virtualShares = 4,000 x target; reserve = 0; phase = 0 (Open); reopened = 0; frozenAt = 0.']},
  {id: 'launch.deposit', name: 'Deposit', opcode: 12, forms: [{accounts: 15, dataLength: 17}],
    summary: 'Adds quote to the pool of a graduated curve and mints LP shares at the current value per share. Anyone may deposit. Only while the market is Active, after fees are settled and with no profit pending.',
    accounts: accounts([
      ['depositor', 'S', 'Pays the quote.'],
      ...POOL_ACCOUNTS,
      ['depositorQuote', 'W', 'Quote token account the deposit is taken from. Checked by the Token program in Core\'s transfer.'],
      ['depositorShares', 'W', 'Share token account that receives the minted shares. Checked by the Token program only.'],
    ]),
    data: data([['opcode', 'u8', ''], ['amount', 'u64', 'Most quote atoms the depositor pays.'], ['minimumShares', 'u64', 'Least share atoms accepted.']]),
    checks: checks([
      [IID, 'Opcode 12 with 15 accounts and 17 data bytes.'],
      DUP,
      [MRS, 'depositor is a signer.'],
      [901, CURVE_RW],
      [900, 'curve.phase = 2 (Graduated).'],
      POOL_BIND,
      POOL_SHAPE,
      [900, 'The market is live (SPEC 4.5) and its status byte is 0 (Active).'],
      ...settleChecks,
      ...navChecks,
      [927, `When ${OPEN_LEG}: market.lastOracleSlot = Clock.slot (the oracle was updated in this slot).`],
      [912, `residual = 0, ${POOL}.`],
      [928, 'E > 0 and T > 0.'],
      [902, 'amount > 0.'],
      [903, 'minted > 0 and minted >= minimumShares, where minted = floor(amount x T / E).'],
      ['ArithmeticOverflow', 'T + minted <= 18,446,744,073,709,551,615: the pool shares of both classes together stay within 64 bits.'],
      [CALL, 'Core DepositCollateral of cost from depositorQuote into the portfolio (authority depositor; cpi core.depositCollateral), where cost = ceil(minted x E / T), which is at most amount: the depositor pays for the shares minted and not for the rounding; Token MintTo of minted share atoms to depositorShares (authority curve).', [inv('core.depositCollateral', {payer: 'depositor', source: 'depositorQuote'}, null, {bind: {amount: 'cost'}}), inv('token.mintTo', {mint: 'shareMint', destination: 'depositorShares', authority: 'curve'}, null, {bind: {amount: 'minted'}})]],
      [904, 'After the CPIs: portfolio.capital = F + cost and share mint supply = A + minted.'],
    ]),
    effects: [SETTLE_EFFECT]},
  {id: 'launch.redeem', name: 'Redeem', opcode: 7, forms: [{accounts: 17, dataLength: 22}],
    summary: 'Redeems LP shares pro rata: the holder is paid its part of what the pool can pay now, and the rest of the shares become a lock lot of the holder, which keeps its part of gains and losses and is paid, together with all other lots of the lock epoch and in exact proportion, when the pool is flat and the epoch is settled.',
    accounts: accounts([
      ['holder', 'WS', 'The share holder (the owner of holderShares or a delegate within its allowance). Owns the locked position and pays its rent when it is created.'],
      ...POOL_ACCOUNTS,
      ['holderShares', 'W', 'Share token account the shares are burned from.'],
      ['lockLot', 'W', 'PDA lockLot of (curve, holder, curve.lockEpoch, lot). Created when the redemption locks something; not read otherwise.'],
      ['holderQuote', 'W', 'Quote token account that receives the payment: a plain quote token account (SPEC 4.4) of any token owner.'],
      ['systemProgram', '', 'System program.'],
    ]),
    data: data([['opcode', 'u8', ''], ['shares', 'u64', 'Share atoms to redeem.'], ['minimumQuote', 'u64', 'Least quote atoms accepted now.'], ['flags', 'u8', 'Bit 0: accept a payment of zero. Bit 1: forfeit the part of the pool\'s pending profit.'], ['lot', 'u32', 'Number the holder chooses for the lock lot of this redemption; any number not used by this holder in the current lock epoch.']]),
    checks: checks([
      [IID, 'Opcode 7 with 17 accounts and 22 data bytes.'],
      DUP,
      [MRS, 'holder is a signer and writable.'],
      [901, CURVE_RW],
      [900, 'curve.phase = 2 (Graduated).'],
      POOL_BIND,
      POOL_SHAPE,
      [901, 'holderQuote is a plain quote token account (SPEC 4.4); systemProgram is the System program.'],
      [901, 'holderShares is owned by SPL Token and 165 bytes long, and its token owner field is neither the System program nor the incinerator address (the Token program lets anyone burn from such accounts; a burn there entitles nobody to a payment).'],
      [902, 'flags <= 3.'],
      ...settleChecks,
      ...navChecks,
      [902, `shares > 0 and shares <= A, ${POOL}.`],
      [911, 'pay > 0 or flags bit 0 is set, where, in exact arithmetic (the products exceed 64 bits; SPEC 10.4): num = 0 when reserve x T <= L x E, else reserve x T - L x E; den = A x E; lock = 0 when num = 0, lock = shares when num >= den, else ceil(shares x num / den); pay = floor((shares - lock) x E / T).'],
      [912, 'forfeit = 0 or flags bit 1 is set, where forfeit = floor((shares - lock) x residual / T): the pool shares that leave give up less than one atom of pending profit; the shares that become locked keep their part.'],
      [903, 'pay >= minimumQuote.'],
      [900, 'When lock > 0: curve.lockEpoch < 18,446,744,073,709,551,615 (the last epoch number is never used for a lock, so a settlement can always count on).'],
      [901, 'When lock > 0: lockLot is PDA lockLot of (curve, holder, curve.lockEpoch, lot).'],
      [930, 'When lock > 0: lockLot has no data (the holder has not used this lot number in this lock epoch).'],
      ['ArithmeticOverflow', 'When lock > 0: curve.lockedShares + lock <= 18,446,744,073,709,551,615.'],
      [CREATE, 'When lock > 0: create lockLot (104 bytes, owner Launch) by the procedure of SPEC 4.3.', createInvs('lockLot', 'holder')],
      [CALL, 'Token Burn of shares from holderShares (authority holder); when pay > 0, Core WithdrawCollateral of pay to holderQuote (owner curve; cpi core.withdrawCollateral), with seven accounts when the portfolio has no leg with a position and with the market as eighth account when it has one.', [burn('holderShares', 'holder'), ...withdrawInvs('holderQuote')]],
      [904, 'After the CPIs: share mint supply = A - shares; portfolio.capital = F - pay; holderQuote balance = balance before + pay.'],
    ]),
    effects: [SETTLE_EFFECT, 'When lock > 0. Lot: every byte zero, then magic, bump, lot, epoch = curve.lockEpoch, curve, holder, start = curve.lockedShares (before this redemption), shares = lock, collected = 0. Curve: lockedShares += lock.']},
  {id: 'launch.settleLocked', name: 'SettleLocked', opcode: 13, forms: [{accounts: 16, dataLength: 1}],
    summary: 'Settles the current lock epoch once the pool is flat: withdraws the value of all locked shares from the pool into the curve\'s release escrow in one payment, records the epoch\'s share total and quote total, and starts the next epoch. Permissionless. Every lot of the epoch is then paid its exact part by CollectLocked.',
    accounts: accounts([
      ['payer', 'WS', 'Pays the rent of the epoch record. Gains no right.'],
      ...POOL_ACCOUNTS,
      ['releaseEscrow', 'W', 'curve.releaseEscrow.'],
      ['lockEpochEnd', 'W', 'PDA lockEpochEnd of (curve, curve.lockEpoch).'],
      ['systemProgram', '', 'System program.'],
    ]),
    data: data([['opcode', 'u8', '']]),
    checks: checks([
      [IID, 'Opcode 13 with 16 accounts and 1 data byte.'],
      DUP,
      [MRS, 'payer is a signer and writable.'],
      [901, CURVE_RW],
      [900, 'curve.phase = 2 (Graduated).'],
      POOL_BIND,
      POOL_SHAPE,
      [901, 'releaseEscrow = curve.releaseEscrow; systemProgram is the System program; lockEpochEnd is PDA lockEpochEnd of (curve, curve.lockEpoch) and has no data.'],
      ...settleChecks,
      ...navChecks,
      [929, `L > 0, I = 0 and F = E, ${POOL}: the pool holds locked shares and is flat (no initial margin and no locked margin, so the reserve is 0).`],
      [912, 'residual = 0: no profit of the pool is pending (in a Resolved market it was claimed by the check above).'],
      [CALL, 'When pay > 0, where pay = floor(L x E / T): Core WithdrawCollateral of pay to releaseEscrow (owner curve; cpi core.withdrawCollateral), with seven accounts when the portfolio has no leg with a position and with the market as eighth account when it has one.', withdrawInvs('releaseEscrow')],
      [904, 'After the CPI: portfolio.capital = F - pay and releaseEscrow balance = balance before + pay.'],
      [CREATE, 'Create lockEpochEnd (32 bytes, owner Launch) by the procedure of SPEC 4.3.', createInvs('lockEpochEnd', 'payer')],
    ]),
    effects: [SETTLE_EFFECT, 'lockEpochEnd: every byte zero, then magic, epoch = curve.lockEpoch, shares = L, quote = pay. Curve: lockedShares = 0; lockEpoch += 1.']},
  {id: 'launch.collectLocked', name: 'CollectLocked', opcode: 14, forms: [{accounts: 8, dataLength: 1}],
    summary: 'Pays one lock lot of a settled epoch its exact part of the epoch\'s quote, from the curve\'s release escrow to an account the holder names. Possible in every state of the curve and the market after the settlement.',
    accounts: accounts([
      ['holder', 'S', 'lot.holder.'],
      ['curve', '', ''],
      ['lockLot', 'W', 'A lock lot of this curve and holder.'],
      ['lockEpochEnd', '', 'PDA lockEpochEnd of (curve, lot.epoch).'],
      ['releaseEscrow', 'W', 'curve.releaseEscrow.'],
      ['holderQuote', 'W', 'Quote token account that is paid. Checked by the Token program only.'],
      ['quoteMint', '', 'QUOTE_MINT.'],
      ['tokenProgram', '', 'SPL Token.'],
    ]),
    data: data([['opcode', 'u8', '']]),
    checks: checks([
      [IID, 'Opcode 14 with 8 accounts and 1 data byte.'],
      DUP,
      [MRS, 'holder is a signer.'],
      [901, CURVE_RO],
      [901, `lockLot is writable, owned by Launch, 104 bytes, magic PULOT001, with lot.curve = the curve and lot.holder = holder, and it is PDA lockLot of (curve, holder, lot.epoch, lot.lot); releaseEscrow = curve.releaseEscrow; quoteMint = QUOTE_MINT; ${TOKEN}.`],
      [930, 'lot.collected = 0.'],
      [901, 'lockEpochEnd is PDA lockEpochEnd of (curve, lot.epoch).'],
      [929, 'lockEpochEnd has data (the epoch is settled): it is owned by Launch, 32 bytes, magic PULEND01, and its epoch field = lot.epoch.'],
      [904, 'a + lot.shares <= U, where a = lot.start and U = lockEpochEnd.shares.'],
      [CALL, 'When due > 0, where, with P = lockEpochEnd.quote and b = a + lot.shares, in exact arithmetic (the products are below 2^128): due = floor(P x b / U) - floor(P x a / U): Token TransferChecked of due from releaseEscrow to holderQuote (authority curve, 6 decimals).', [xfer('releaseEscrow', 'holderQuote', 'curve', 'quoteMint', 'due > 0', 'due')]],
      [904, 'After the transfer: releaseEscrow balance = balance before - due.'],
    ]),
    effects: ['lot.collected = 1. No field of the curve changes.']},
  {id: 'launch.recoverOrphan', name: 'RecoverOrphan', opcode: 15, forms: [{accounts: 13, dataLength: 1}],
    summary: 'After graduation, when no share is outstanding and no locked share is left in the pool: pays what the pool portfolio can pay now to a treasury account. Permissionless; repeatable as capital is released.',
    accounts: accounts([
      ...POOL_ACCOUNTS,
      ['treasury', 'W', 'A treasury account.'],
    ]),
    data: data([['opcode', 'u8', '']]),
    checks: checks([
      [IID, 'Opcode 15 with 13 accounts and 1 data byte.'],
      DUP,
      [901, CURVE_RW],
      [900, 'curve.phase = 2 (Graduated).'],
      POOL_BIND,
      POOL_SHAPE,
      [901, TREASURY],
      ...settleChecks,
      ...navChecks,
      [919, `T = 0, ${POOL}.`],
      [911, 'pay > 0, where pay = Q.'],
      [CALL, 'Core WithdrawCollateral of pay to treasury (owner curve; cpi core.withdrawCollateral).', withdrawInvs('treasury')],
      [904, 'After the CPI: portfolio.capital = F - pay and treasury balance = balance before + pay.'],
    ]),
    effects: [SETTLE_EFFECT]},
  {id: 'launch.assertPosition', name: 'AssertPosition', opcode: 17, forms: [{accounts: 2, dataLength: 10}],
    summary: 'Fails unless a Core portfolio holds exactly the stated position in a market. Permissionless; reads only; no signer, no CPI, no effect. A wallet-first transaction ends with it, so that it leaves the position at exactly the expected side and quantity or changes nothing but the network fee (SPEC 9.3).',
    accounts: accounts([
      ['portfolio', '', 'The Core portfolio asserted.'],
      ['market', '', 'The Core market asserted.'],
    ]),
    data: data([['opcode', 'u8', ''], ['expectedSide', 'u8', '0 flat, 1 long, 2 short (Core\'s values).'], ['expectedRawBasis', 'u64', 'Expected raw basis of the leg, Core quantity atoms; 0 exactly when expectedSide = 0.']]),
    checks: checks([
      [IID, 'Opcode 17 with 2 accounts and 10 data bytes.'],
      [902, 'expectedSide <= 2; expectedRawBasis = 0 when expectedSide = 0, and expectedRawBasis > 0 otherwise.'],
      [901, 'portfolio is owned by the Core program, 976 bytes, magic PFLO.'],
      [901, 'market is owned by the Core program, 464 bytes, magic MKTP; market.dex = portfolio.dex.'],
      [901, 'Among the eight leg slots of the portfolio (all eight are examined; legCount and slot order are not used) at most one has active != 0 and its market field equal to the key of market. That slot, if any, is the leg.'],
      [926, 'When expectedSide = 0: there is no leg, or the leg has side = 0 and rawBasis = 0 (its posPnl may be above 0). The instruction ends here.'],
      [925, 'When expectedSide != 0: market.oiLong = market.rawBasisLong and market.oiShort = market.rawBasisShort.'],
      [926, 'When expectedSide != 0: there is a leg, leg.side = expectedSide and leg.rawBasis = expectedRawBasis.'],
    ]),
    effects: ['None. The instruction writes no account and makes no CPI.']},
];

// ---------------------------------------------------------------- FEED
export const feed = [
  {id: 'feed.observe', name: 'Observe', opcode: 0, forms: [{accounts: 4, dataLength: 1}],
    summary: 'Writes one signed observation into the record of its pool. Anyone may relay it.',
    accounts: accounts([
      ['payer', 'WS', 'Pays the rent when the record is created.'],
      ['record', 'W', 'PDA record of (venue, mint, pool) of the message.'],
      ['instructionsSysvar', '', 'The Instructions sysvar.'],
      ['systemProgram', '', 'System program.'],
    ]),
    data: data([['opcode', 'u8', '']]),
    checks: checks([
      [1000, 'Exactly 1 data byte; opcode 0 with 4 accounts.'],
      DUPF,
      [1001, 'payer is a signer and writable; record is writable; systemProgram is the System program.'],
      [1002, 'instructionsSysvar is the Instructions sysvar.'],
      [1003, 'The instruction immediately before this one in the transaction is a canonical one-signature Ed25519 check of a 256-byte message (SPEC 7.2).'],
      [1004, 'The public key of that check is PUBLISHER_0.'],
      [1005, 'message.domain = "PERPUP_FEED_OBS2"; message.genesis = GENESIS_HASH; message.program = this program.'],
      [1020, 'message.signer = 0 and the 24 reserved bytes are zero.'],
      [1006, 'message.quoteDecimals = 6; message.mint is not all zero and is not FEED_QUOTE_MINT.'],
      [1007, 'message.venue and message.peerVenue are registered venue ids and differ; message.pool and message.peerPool are not all zero and differ.'],
      [1019, 'LOT_EXP_MIN <= message.lotExp <= LOT_EXP_MAX.'],
      [1009, 'MIN_PRICE <= message.price <= MAX_PRICE.'],
      [1015, 'message.conf <= floor(message.price x 500 / 10,000).'],
      [1018, 'message.depth <= MAX_DEPTH.'],
      [1010, `The message is fresh: ${SLOT_FRESH}; ${FRESH('obsTime')}. now is Clock.unix_timestamp, slot is Clock.slot.`],
      [1008, 'record is PDA record of (message.venue, message.mint, message.pool).'],
      [1008, 'When the record has data: it is owned by this program, 192 bytes, magic PUEVID03, and record.mint, record.pool and record.venue equal the message\'s.'],
      [1006, 'When the record has data: record.baseDecimals = message.baseDecimals.'],
      [1011, 'When the record has data and does not already hold this observation: message.obsTime > record.obsTime, message.obsSlot >= record.obsSlot and message.signedSlot >= record.signedSlot. The record already holds this observation when its peerPool, peerVenue, lotExp, price, conf, depth, obsSlot, obsTime and signedSlot all equal the message\'s; then the instruction ends here with success and writes nothing.'],
      [CREATE, 'When the record has no data: create it (192 bytes, owner this program) by the procedure of SPEC 4.3.', createInvs('record', 'payer')],
    ]),
    effects: ['On creation: every byte zero, then magic, mint, pool, venue, baseDecimals, quoteDecimals, bump.', 'Always: peerPool, peerVenue, lotExp, price, conf, depth, obsSlot, obsTime, signedSlot from the message; signerMask = 1.']},
  {id: 'feed.aggregate', name: 'Aggregate', opcode: 1, forms: [{accounts: 5, dataLength: 1}],
    summary: 'Writes the market feed of a mint and lot scale from the two records of one signed round. Permissionless.',
    accounts: accounts([
      ['payer', 'WS', 'Pays the rent when the market feed is created.'],
      ['marketFeed', 'W', 'PDA marketFeed of (mint, lotExp).'],
      ['recordA', '', 'A record.'],
      ['recordB', '', 'The record of the peer pool.'],
      ['systemProgram', '', 'System program.'],
    ]),
    data: data([['opcode', 'u8', '']]),
    checks: checks([
      [1000, 'Exactly 1 data byte; opcode 1 with 5 accounts.'],
      DUPF,
      [1001, 'payer is a signer and writable; marketFeed is writable; systemProgram is the System program.'],
      [1008, 'recordA and recordB are owned by this program, 192 bytes, magic PUEVID03.'],
      [1008, 'recordA.mint = recordB.mint.'],
      [1012, 'recordA.venue != recordB.venue.'],
      [1014, 'recordA.pool != recordB.pool.'],
      [1006, 'recordA.baseDecimals = recordB.baseDecimals and recordA.quoteDecimals = recordB.quoteDecimals.'],
      [1017, 'Same round: recordA.obsSlot = recordB.obsSlot, recordA.obsTime = recordB.obsTime, recordA.lotExp = recordB.lotExp, recordA.peerPool = recordB.pool, recordA.peerVenue = recordB.venue, recordB.peerPool = recordA.pool, recordB.peerVenue = recordA.venue.'],
      [1010, `Both records are fresh: ${SLOT_FRESH}; ${FRESH('obsTime')}.`],
      [1013, 'hi - lo <= floor(lo x 100 / 10,000), where lo and hi are the smaller and larger of the two prices.'],
      [1008, 'marketFeed is PDA marketFeed of (mint, recordA.lotExp). When it has data: owned by this program, 240 bytes, discriminator 0xCDF47E9D6323F122.'],
      [1015, 'conf <= floor(price x 500 / 10,000), where price = lo + floor((hi - lo) / 2) and conf = max(confA, confB) + ((hi - lo) - floor((hi - lo) / 2)).'],
      [1011, 'When the market feed has data and is not already this aggregate: recordA.obsTime > marketFeed.publishTime and recordA.obsSlot >= marketFeed.obsSlot. It is already this aggregate when its recordA and recordB are these two records in either order and its publishTime = recordA.obsTime; then the instruction ends here with success and writes nothing.'],
      [CREATE, 'When the market feed has no data: create it (240 bytes, owner this program) by the procedure of SPEC 4.3.', createInvs('marketFeed', 'payer')],
    ]),
    effects: ['On creation: every byte zero, then discriminator, writeAuthority = this program, verificationLevel = 1, feedId = mint, exponent = -6, lotExp, bump.', 'On every changing write: prevPublishTime = the old publishTime (0 on creation); price; conf; emaPrice = price; emaConf = conf; publishTime = recordA.obsTime; postedSlot = slot; recordA and recordB (keys, in the order passed); obsSlot; signedSlot = the smaller of the two; depthA; depthB; venueA; venueB.']},
];

const E = (code, name, meaning) => ({code, name, meaning});
export const errorsJson = instructions => ({
  schemaVersion: 1,
  generation: 'g0001',
  note: 'A failed instruction returns Custom(code) or the built-in program error named; nothing it did is kept. ArithmeticOverflow is returned by any formula whose divisor is 0, whose quotient does not fit 64 bits or whose checked addition or subtraction leaves its range (SPEC 3); it can occur in the check that contains the formula and is not listed per check. A non-zero return value of the clock or rent syscall is returned as the error. checkOrder lists, per instruction, the error of every check in the order the checks are made (instructions.json holds the rules). "callee" marks a CPI whose own error is returned unchanged; "create" marks the account creation procedure of SPEC 4.3, which has its own ordered errors.',
  tokens: ['callee', 'create'],
  programs: {
    launch: {
      builtin: [IID, MRS, 'ArithmeticOverflow'],
      codes: [
        E(900, 'badState', 'The curve, mint state or market is in the wrong state for this instruction; or the cluster time is negative where a Buy would store it as the freeze time.'),
        E(901, 'badAccount', 'An account is not the one the curve, the generation or the instruction requires (key, owner, size, magic, token mint, token owner, token shape, program, non-canonical PDA, duplicate, missing writable flag).'),
        E(902, 'badAmount', 'An amount is zero or larger than allowed, the fee and spend exceed the amount sent, an unknown flag value, or an expected side and quantity that do not go together.'),
        E(903, 'slippage', 'The result is below the caller\'s minimum, or a deposit would mint no share.'),
        E(904, 'badAccounting', 'A token balance, a mint supply or an upstream account field is not the expected one after a transfer or CPI, an escrow does not cover what the curve records, or a lot extends beyond its settled share total.'),
        E(905, 'badEvidence', 'The market feed is not a FEED account of this mint in the expected layout, or its price or confidence is out of bounds.'),
        E(906, 'staleEvidence', 'The market feed is not fresh: its publish time is negative, too old or too far ahead of the cluster time, the cluster time is negative, its posted slot lies ahead, or its signed cluster slot lies ahead or is too old.'),
        E(909, 'tooEarly', 'Reopen before 600 seconds of cluster time have passed since the freeze.'),
        E(911, 'dust', 'The payment rounds to zero or nothing is due; in Redeem set flag bit 0 to redeem for nothing on purpose.'),
        E(912, 'residualPending', 'The pool portfolio holds pending profit: a deposit and a settlement of the lock epoch are refused until it is realized (nobody can override that); a redemption that would give up at least one atom of it is refused unless flag bit 1 is set.'),
        E(913, 'noHolders', 'No share is outstanding where holders are required: Graduate with a supply of zero, or Buy into a reserve without holders.'),
        E(914, 'priceOutOfWindow', 'The market feed price is outside the migration window.'),
        E(915, 'capOutOfBounds', 'A quantity cap derived from the tier, the signed depth and the price is zero or above an upstream limit.'),
        E(919, 'holdersExist', 'Shares are outstanding or locked shares are left in the pool; the instruction requires both to be zero.'),
        E(920, 'badTier', 'Unknown tier id, or a tier not compiled into this build.'),
        E(921, 'notResolved', 'The previous curve has not graduated or its market is neither resolved nor closed.'),
        E(922, 'staleLeg', 'A leg of the pool portfolio was not refreshed in this slot after the latest oracle step, carries a bankruptcy mark, does not match the market\'s current index, has less margin locked than cached, has cached margins other than the formula on the market\'s current state, or belongs to another market.'),
        E(925, 'reducedMarket', 'AssertPosition with a non-flat expectation: a side of the market has open interest different from its raw total (reduced by ADL), so a raw basis does not state a quantity.'),
        E(926, 'positionMismatch', 'AssertPosition: the portfolio\'s position in the market is not the expected side and raw basis.'),
        E(927, 'spotMismatch', 'The pool holds a position and the market\'s mark does not equal the market feed price, or (Deposit) the oracle was not updated in this slot.'),
        E(928, 'emptyPool', 'A deposit into a pool with zero equity or without shares.'),
        E(929, 'notSettleable', 'SettleLocked: no locked shares, or the pool is not flat. CollectLocked: the lot\'s lock epoch is not settled yet.'),
        E(930, 'lotUsed', 'Redeem: the holder already used this lot number in the current lock epoch. CollectLocked: the lot was collected.'),
      ],
      retired: [907, 908, 910, 916, 917, 918, 923, 924],
      retiredNote: 'Codes 907 and 908 of the previous generation (venue and agreement checks of the two records in Launch) are not used: FEED alone enforces those rules. Codes 910, 916, 917, 918, 923 and 924 belonged to drafts of this generation that used the upstream Vault and an exit notice; they are not used.',
    },
    feed: {
      builtin: ['ArithmeticOverflow'],
      retired: [1016],
      retiredNote: 'Code 1016 belonged to a draft with a halt by exit notice; it is not used.',
      codes: [
        E(1000, 'badInstruction', 'Unknown opcode, wrong account count or wrong data length.'),
        E(1001, 'badAccounts', 'A duplicate account, a missing signer or writable flag, a wrong System program, or an unexpected rent exemption threshold.'),
        E(1002, 'badSysvar', 'The Instructions sysvar account is not the real one.'),
        E(1003, 'noSignature', 'The previous instruction is not a canonical one-signature Ed25519 check of a 256-byte message.'),
        E(1004, 'badPublisher', 'Signed by a key other than the compiled publisher.'),
        E(1005, 'badDomain', 'Domain tag, genesis hash or program id differ.'),
        E(1006, 'badPair', 'Quote decimals differ, the base mint is zero or the quote mint, or base decimals differ from the record or the peer.'),
        E(1007, 'badVenue', 'A venue is not registered, the two venues are equal, or a pool is zero or equal to its peer.'),
        E(1008, 'badRecord', 'A record or market feed address, owner, size, magic, mint, pool or venue does not match.'),
        E(1009, 'badPrice', 'The price is below MIN_PRICE or above MAX_PRICE.'),
        E(1010, 'stale', 'The signed cluster slot or the observation time is out of bounds.'),
        E(1011, 'replayed', 'Neither the stored observation or aggregate itself nor newer: Observe requires a strictly greater time and a source slot and signing slot that are not smaller; Aggregate a strictly greater time and a source slot that is not smaller.'),
        E(1012, 'sameVenue', 'Both records come from the same venue.'),
        E(1013, 'disagree', 'The two venue prices differ by more than the agreement band.'),
        E(1014, 'samePool', 'Both records name one pool.'),
        E(1015, 'wideConfidence', 'A confidence is above 5 % of its price.'),
        E(1017, 'notSameRound', 'The two records are not the pair the publisher signed for one Mainnet slot and time with one lot exponent.'),
        E(1018, 'badDepth', 'The signed depth is above MAX_DEPTH.'),
        E(1019, 'badLot', 'The lot exponent is out of range.'),
        E(1020, 'badReserved', 'The signer index is not 0 or a reserved byte is set.'),
      ],
    },
  },
  checkOrder: Object.fromEntries(instructions.map(i => [i.id, i.checks.map(c => c.error)])),
});

// ---------------------------------------------------------------- account kinds (how each slot is validated)
const KIND_BY_NAME = {
  payer: 'signer', buyer: 'signer', seller: 'signer', holder: 'signer', depositor: 'signer',
  buyerShares: 'userToken', buyerQuote: 'userToken', sellerShares: 'burnSource', sellerQuote: 'userToken', holderShares: 'burnSource', depositorQuote: 'userToken', depositorShares: 'userToken',
  holderQuote: 'payoutToken',
  lockLot: 'pda', lockEpochEnd: 'pda', releaseEscrow: 'stored',
  quoteMint: 'identity', tokenProgram: 'identity', systemProgram: 'identity', coreProgram: 'identity', adapterProgram: 'identity', matcherProgram: 'identity', dex: 'identity', instructionsSysvar: 'identity',
  treasury: 'treasury',
  dexVault: 'callee',
  curve: 'typed', recordA: 'typed', recordB: 'typed',
  mintState: 'pda', rewardAuthority: 'pda', previousCurve: 'pda', oracleAuthority: 'pda', record: 'pda',
  shareMint: 'stored', escrow: 'stored', feeEscrow: 'stored', market: 'stored', portfolio: 'stored', matcherCtx: 'stored', marketFeed: 'stored', previousMarket: 'stored',
};
const PDA_IN = {
  'launch.open': ['curve', 'shareMint', 'escrow', 'feeEscrow'],
  'launch.relaunch': ['curve', 'shareMint', 'escrow', 'feeEscrow'],
  'launch.graduate': ['market', 'adapterState', 'portfolio', 'matcherCtx', 'releaseEscrow'],
  'feed.aggregate': ['marketFeed'],
};
const TYPED_IN = {'launch.graduate': ['marketFeed'], 'launch.assertPosition': ['portfolio', 'market']};
const BURN_SOURCE_IN = {};
const USER_PAYOUT_IN = {'launch.collectLocked': ['holderQuote']};
const STORED_IN = {'launch.open': ['dexVault'], 'launch.relaunch': ['dexVault'], 'launch.graduate': ['dexVault']};
function kindOf(id, name) {
  if (PDA_IN[id]?.includes(name)) return 'pda';
  if (BURN_SOURCE_IN[id]?.includes(name)) return 'burnSource';
  if (USER_PAYOUT_IN[id]?.includes(name)) return 'userToken';
  if (TYPED_IN[id]?.includes(name)) return 'typed';
  if (STORED_IN[id]?.includes(name)) return 'stored';
  const k = KIND_BY_NAME[name];
  if (!k) throw new Error(`no kind for account ${name} of ${id}`);
  return k;
}
const withKinds = list => list.map(i => ({...i, accounts: i.accounts.map(a => { const {desc, ...rest} = a; return {...rest, kind: kindOf(i.id, a.name), desc}; })}));

export const accountKinds = {
  signer: 'A signer acting for itself. Validated by its signature where a check row says so.',
  userToken: 'A token account chosen by the signer. No local check. As a source the Token program checks its mint and that the signer is its owner or delegate; as a destination it need not belong to the signer and is subject to the Token program\'s ordinary acceptance rules (an initialized, unfrozen account of the mint). The check happens in the Token CPI of the row that uses the slot.',
  burnSource: 'A share token account the signer redeems or sells from. One local check (901): it is owned by SPL Token, 165 bytes long, and its token owner field (offset 32) is neither the System program nor the incinerator address, because the Token program lets anyone burn from such accounts. Mint and authority (owner or delegate within its allowance) are checked by the Token program in the Burn CPI.',
  payoutToken: 'The quote token account a payment goes to: checked by the plain-token-account rule of SPEC 4.4; its token owner is the signer\'s choice.',
  identity: 'A compiled key: a program id (with the executable flag where a row says so), the DEX (with its layout and bindings where a row says so), the quote mint, a sysvar.',
  pda: 'Derive the canonical address with find_program_address and compare it. For rewardAuthority after graduation also compare the derived bump to the stored bump.',
  stored: 'A key compared with a key stored in an account the instruction has already validated: the curve (for previousMarket the previous curve), or the DEX (dexVault in Open, Relaunch and Graduate). ',
  typed: 'An account recognized by owner program, size and magic, and by a back-reference a row names (the curve by its layout; a record or market feed by its mint; in AssertPosition a Core portfolio, and a Core market by the portfolio\'s DEX).',
  treasury: 'A treasury account: SPEC 4.4.',
  callee: 'No local check. The upstream program that consumes the account refuses a wrong one against its own stored state, on the execution paths that make that CPI (and, for an account only its nested call uses, that nested call); on a path that ends before it, the slot has no effect.',
};

export const instructionsJson = {
  schemaVersion: 1,
  generation: 'g0001',
  note: 'accounts are in instruction order; kind says how the slot is validated (accountKinds); optional accounts are present only in the long form. checks are made in the listed order; the first one that fails ends the instruction with its error. A check with error "callee" is a CPI whose own error is returned unchanged; "create" is the account creation procedure of SPEC 4.3. cpi lists the invocations of such a check in order: the contract of cpi.json, the instruction account passed for each of its accounts, and the condition under which it is made. Formulas use the integer conventions of SPEC 3.',
  dispatch: {
    launch: 'The first data byte is the opcode. The opcode and the number of accounts select the form; a combination that is not listed, an empty instruction or a data length other than the form\'s fails with InvalidInstructionData.',
    feed: 'The instruction data is exactly one byte, the opcode. The opcode and the number of accounts select the instruction; anything else fails with 1000.',
  },
  accountKinds,
  sharedChecks: [
    {id: 'settle', note: 'Fee settlement (SPEC 9.2): the first step of every instruction that mints, burns or pays pool value.', rows: settleChecks.map(([error, rule]) => ({error, rule})), in: ['launch.settleFees', 'launch.deposit', 'launch.redeem', 'launch.settleLocked', 'launch.recoverOrphan']},
    {id: 'nav', note: 'Resolved profit, leg freshness and spot alignment (SPEC 10.2): the checks under which the pool may be priced.', rows: navChecks.map(([error, rule]) => ({error, rule})), in: ['launch.deposit', 'launch.redeem', 'launch.settleLocked', 'launch.recoverOrphan']},
  ],
  instructions: withKinds([...launch, ...feed]),
};
