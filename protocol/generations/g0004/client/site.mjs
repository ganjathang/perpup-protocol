// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The coin of a configuration, read from the chain. `site` names the programs and the coin: {register, curve, wrapper,
// core, adapterProgram, matcherProgram, dex, vault, quoteMint, tokenProgram, mint, epoch, terms}; `terms` are {target, curveFee,
// tradingFee}, by which a market of this line is found, and a site of the released line has none. Nothing is built for a site
// that disagrees with the records: a pool names its release, the release its programs and accounts, and the curve its
// pool.
import {decodeAccount} from '../../g0003/client/accounts.mjs';
import {poolContext} from '../../g0003/client/pool-context.mjs';
import {ATA_PROGRAM, SYSTEM_PROGRAM, TOKEN_PROGRAM, configAddress, curveAddresses, poolAddress, poolAddresses, releasedCurveAddresses, releasedPoolAddresses,
  tokenAccountOf} from './addresses.mjs';
import {readMarket, readPortfolio} from './core-accounts.mjs';
import {decodeCurve} from './curve-accounts.mjs';
import {deploymentOf, lineOfDex} from './deployments.mjs';
import {offerKey, termsOf} from './offer.mjs';
import {fields} from './records.mjs';
import {readPrice, readShares} from './pool-accounts.mjs';
import {asFound} from './pool-values.mjs';
import {Incomplete} from './reads.mjs';
import {readMint, readTokenAccount} from './token-accounts.mjs';

export const TOKEN_ACCOUNT_SIZE = 165;
const INITIALIZED = 1;

export {tokenAccountOf};

/** Creates the owner's associated token account where it is missing. */
export function createTokenAccount(owner, mint) {
  const meta = (pubkey, isSigner, isWritable) => ({pubkey, isSigner, isWritable});
  return {programId: ATA_PROGRAM, data: Buffer.from([1]), keys: [meta(owner, true, true), meta(tokenAccountOf(owner, mint), false, true),
    meta(owner, false, false), meta(mint, false, false), meta(SYSTEM_PROGRAM, false, false), meta(TOKEN_PROGRAM, false, false)]};
}

/** An account that is not there holds nothing; one that is there and cannot be read holds no figure at all. */
export function balance(account) {
  if (!account) return 0n;
  const found = readTokenAccount(account);
  if (!found) throw new Error('a token account cannot be read, so no figure is told of it');
  return found.amount;
}
/** Whether tokens of `mint` can be paid to the account for `owner`. */
export function usable(account, owner, mint) {
  const found = account && readTokenAccount(account);
  return Boolean(found) && found.owner === owner && found.mint === mint && found.state === INITIALIZED;
}

/** Why the Wrapper would not take shares out of this account, or null: it takes none that another may move or close. */
export function heldBack(account) {
  if (account.data[108] !== INITIALIZED) return 'the token account is frozen';
  if (account.data.readUInt32LE(72) !== 0) return 'the token account has a delegate: revoke it first (spl-token revoke)';
  return account.data.readUInt32LE(129) !== 0 ? 'the token account has a close authority: remove it first' : null;
}

/** The wallet's token accounts of one mint that hold something, its associated one or not. */
export async function tokenAccounts(node, owner, mint, listed) {
  return (listed ?? await walletTokens(node, owner)).flatMap(account => {
    const amount = balance(account);
    return amount > 0n && readTokenAccount(account).mint === mint ? [{address: account.address, amount, account}] : [];
  });
}

export const walletTokens = (node, owner) => node.list(TOKEN_PROGRAM, TOKEN_ACCOUNT_SIZE, 32, owner);

function agree(what, chain, config) {
  if (chain !== config) throw new Error(`the configuration disagrees with the chain: ${what} is ${chain}, not ${config}`);
}
const need = (value, what) => {
  if (!value) throw new Error(`the configuration disagrees with the chain: there is no ${what}`);
  return value;
};

export function readRelease(site, account) {
  agree('the owner of the release', need(account, 'release').owner, site.register);
  return decodeAccount('release', account.data);
}

export function releaseMismatch(site, release) {
  return [['wrapper', release.wrapper, site.wrapper], ['core', release.component0, site.core],
    ['adapterProgram', release.component1, site.adapterProgram], ['matcherProgram', release.component2, site.matcherProgram],
    ['quoteMint', release.quoteMint, site.quoteMint], ['tokenProgram', release.tokenProgram, site.tokenProgram],
    ['vault', release.vault, site.vault], ['dex', release.preState, site.dex]].find(([, chain, config]) => chain !== config);
}

/** The release of a pool, checked against the site. */
async function releaseOf(site, node, address) {
  const [account] = await node.load([address]);
  const release = readRelease(site, account);
  const mismatch = releaseMismatch(site, release);
  if (mismatch) agree(...mismatch);
  return release;
}

function checkCurve(site, curve, poolKey, pool) {
  for (const [what, chain, config] of [['mint', curve.mint, site.mint], ['epoch', curve.epoch, site.epoch], ['the curve\'s pool', curve.pool, poolKey],
    ['the curve\'s share mint', curve.shareMint, pool.shareMint], ['the curve\'s release', curve.release, pool.release],
    ['the curve\'s market', curve.market, pool.market], ['the pool\'s mint', pool.mint, site.mint], ['the pool\'s epoch', pool.epoch, site.epoch]]) {
    agree(what, chain, config);
  }
}

const PHASE_GRADUATED = 2;

/**
 * The DEX of the site, which the chain has and Core owns, with the site's quote mint and vault; the answer is its line.
 * Both lines keep those two at the same places.
 */
export async function checkDex(site, node) {
  const deployment = deploymentOf(site);
  const [account] = await node.load([site.dex]);
  agree('the owner of the DEX', need(account, 'account at the dex address').owner, site.core);
  const line = lineOfDex(deployment, account);
  const {quoteMint, vaultPda} = fields({quoteMint: ['key', 8], vaultPda: ['key', 40]}, account.data);
  agree('quoteMint', quoteMint, site.quoteMint);
  agree('vault', vaultPda, site.vault);
  return line;
}

/** The offer of a site of this line, or null for one of the released line, whose curves belong to the coin alone. */
export const offerOfSite = site => (site.terms ? offerKey({coin: site.mint, ...termsOf(site.terms)}) : null);
function curveKeyOf(site) {
  if (site.layout === 'g0004' && !site.terms) throw new Error('select a market of this coin before reading its curve');
  return site.terms ? curveAddresses(site.curve, offerOfSite(site), site.epoch).curve
    : releasedCurveAddresses(site.curve, site.mint, site.epoch).curve;
}
const poolKeyOf = (site, curveKey) => site.terms ? poolAddress(site.wrapper, curveKey, site.epoch)
  : releasedPoolAddresses(site.wrapper, site.adapterProgram, site.mint, site.epoch).pool;
function curveOf(site, key, account) {
  need(account?.owner === site.curve, site.terms
    ? 'curve of this mint, these terms and this epoch under the curve program (wrong cluster, mint, terms or epoch?)'
    : 'curve of this mint and epoch under the curve program (wrong cluster, mint or epoch? a market of this line needs its terms)');
  const curve = {key, ...(site.terms ? decodeCurve(account.data) : decodeAccount('curve', account.data))};
  agree('mint', curve.mint, site.mint);
  agree('epoch', curve.epoch, site.epoch);
  if (site.terms) agree('offer', curve.offer, offerOfSite(site));
  return curve;
}

/**
 * The coin's curve alone, for the instructions that name nothing else of the deployment, with what its prices are computed
 * from in the same answer of the node: the account of its share mint, the Register's config and, where `sharesAt(shareMint)`
 * names one, the holder's share account.
 */
export async function readCurveMoney(site, node, sharesAt) {
  const key = curveKeyOf(site);
  const [first] = await node.load([key]);
  const {shareMint} = curveOf(site, key, first);
  const [account, mint, config, holder] = await node.load([key, shareMint, configAddress(site.register), ...(sharesAt ? [sharesAt(shareMint)] : [])]);
  const curve = curveOf(site, key, account);
  if (curve.shareMint !== shareMint) throw new Incomplete('the curve got another share mint while it was read');
  return {curve, mint, config, holder};
}
export const readCurve = async (site, node) => (await readCurveMoney(site, node)).curve;

/** What a pool record names for good. */
const LINKS = ['mint', 'epoch', 'curve', 'number', 'release', 'market', 'marketId', 'portfolio', 'shareMint', 'price'];

/**
 * What the figures of a pool are computed from, `c` being its context with the `record` read before, and the accounts at
 * `addresses`, all of one answer of the node.
 */
export async function readInputs(site, node, c, addresses = []) {
  const [recordAccount, market, portfolio, shareMint, price, ...others] = await node.load([c.pool, c.market, c.portfolio, c.shareMint, c.price, ...addresses]);
  const record = readShares(recordAccount, site.wrapper);
  if (!record || LINKS.some(name => record[name] !== c.record[name])) throw new Incomplete('the pool changed while it was read');
  return {inputs: {pool: record, dex: c.dex, shareSupply: need(shareMint && readMint(shareMint), 'share mint').supply,
    market: readMarket(market, c.core), portfolio: readPortfolio(portfolio, c.core), price: price && readPrice(price)}, price, others};
}

/**
 * The coin's curve and, once its market has started, its pool with every account an instruction on it names. `older`
 * says whether the deployment is of the released line, also while the coin has no pool. `takesDex(line)` says whether
 * the instruction to be built names the DEX, `line` being that of the pool, or null while there is none: only then is
 * the DEX read and checked. Status can ask for the bound release instead of a pool when its deployment differs.
 */
export async function readSite(site, node, takesDex = () => true, {allowOtherRelease = false} = {}) {
  const curveKey = curveKeyOf(site);
  const poolKey = poolKeyOf(site, curveKey);
  const [curveAccount, poolAccount] = await node.load([curveKey, poolKey]);
  const curve = curveOf(site, curveKey, curveAccount);
  const older = site.terms ? null : readReleasedPool(poolAccount, site.wrapper);
  if (older) {
    if (takesDex('released') && await checkDex(site, node) !== 'released') throw new Error('the pool is of the released line and the DEX is not');
    checkCurve(site, curve, poolKey, older);
    const release = await releaseOf(site, node, older.release);
    return {curve, pool: null, older: true, released: {record: older, key: poolKey, context: poolContext(release, poolKey, older)}};
  }
  const pool = site.terms ? readShares(poolAccount, site.wrapper) : null;
  const bound = allowOtherRelease && site.terms && curve.release !== SYSTEM_PROGRAM
    ? readRelease(site, (await node.load([curve.release]))[0]) : null;
  if (bound && releaseMismatch(site, bound)) return {curve, otherRelease: bound};
  if (!pool) {
    need(curve.phase < PHASE_GRADUATED, 'pool under the wrapper, although the market of this coin has started');
    const line = takesDex(null) ? await checkDex(site, node) : null;
    // A full curve names the release that its market would start with.
    if (!bound && curve.release !== SYSTEM_PROGRAM) await releaseOf(site, node, curve.release);
    return {curve, pool: null, older: line === 'released'};
  }
  if (takesDex('current') && await checkDex(site, node) !== 'current') throw new Error('the pool is of this line and the DEX is not');
  checkCurve(site, curve, poolKey, pool);
  const release = bound ?? await releaseOf(site, node, pool.release);
  const at = poolAddresses(site.wrapper, site.adapterProgram, curveKey, site.epoch, pool.number);
  agree("the pool's curve", pool.curve, curveKey);
  agree("the pool's market", pool.market, at.market);
  const c = {wrapper: release.wrapper, pool: poolKey, shareMint: pool.shareMint, market: pool.market, portfolio: pool.portfolio, price: pool.price,
    rewardRecipient: at.rewardRecipient, feeEscrow: pool.feeEscrow, releaseEscrow: pool.releaseEscrow,
    depositEscrow: pool.depositEscrow, shareEscrow: pool.shareEscrow, matcherContext: pool.matcherContext, dex: release.preState, vault: release.vault,
    quoteMint: release.quoteMint, tokenProgram: release.tokenProgram, core: release.component0,
    adapterProgram: site.adapterProgram, adapterState: at.adapterState, oracleAuthority: at.oracleAuthority};
  // Figures are computed from accounts of one answer, so the record is read again beside those that it names.
  const {inputs, price} = await readInputs(site, node, {...c, record: pool});
  return {curve, pool: {...c, record: inputs.pool, inputs, found: asFound(inputs, inputs.market), raw: {price}}};
}

/** The pool record of the released line, or null when the account is none. */
export function readReleasedPool(account, wrapper) {
  if (account?.owner !== wrapper || account.data.subarray(0, 8).toString('latin1') !== 'PUPOOL02') return null;
  return decodeAccount('pool', account.data);
}
