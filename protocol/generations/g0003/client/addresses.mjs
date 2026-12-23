// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Addresses of the derivation table, section 4 of the contract.
import {findProgramAddress} from '../../../../client/lib/solana.mjs';
import {pack} from './bytes.mjs';

export const SYSTEM_PROGRAM = '11111111111111111111111111111111';
export const TOKEN_PROGRAM = 'TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA';
export const LOADER_V3 = 'BPFLoaderUpgradeab1e11111111111111111111111';
export const LOOKUP_TABLE_PROGRAM = 'AddressLookupTab1e1111111111111111111111111';
export const COMPUTE_BUDGET_PROGRAM = 'ComputeBudget111111111111111111111111111111';
export const ED25519_PROGRAM = 'Ed25519SigVerify111111111111111111111111111';
export const INSTRUCTIONS_SYSVAR = 'Sysvar1nstructions1111111111111111111111111';
export const CLOCK_SYSVAR = 'SysvarC1ock11111111111111111111111111111111';

const derive = (program, tag, ...fields) => findProgramAddress([Buffer.from(tag), ...fields.map(field => pack(field))], program);

export const programDataAddress = program => findProgramAddress([pack(['key', program])], LOADER_V3).address;

export const configAddress = register => derive(register, 'rcfg').address;
export const releaseAddress = (register, sequence) => derive(register, 'rels', ['u64', sequence]).address;
export const mintSlotAddress = (register, mint) => derive(register, 'mnts', ['key', mint]).address;
export const marketInstanceAddress = (register, mint, epoch) => derive(register, 'mkti', ['key', mint], ['u16', epoch]).address;

const SEEDS = {
  config: () => ['rcfg'], release: r => ['rels', ['u64', r.sequence]], mintSlot: r => ['mnts', ['key', r.mint]], curve: r => ['curv', ['key', r.mint], ['u16', r.epoch]],
  marketInstance: r => ['mkti', ['key', r.mint], ['u16', r.epoch]], pool: r => ['curv', ['key', r.mint], ['u16', r.epoch]],
  lpRequest: r => ['lprq', ['key', r.pool], ['key', r.user], ['u32', r.nonce]], lot: r => ['lot_', ['key', r.pool], ['key', r.holder], ['u32', r.number]],
  mintRef: r => ['mfix', ['key', r.mint]], price: r => ['mfed', ['key', r.feedId], ['i8', r.unit]]};
/** `{address, bump}` of the account of a kind with this content; a program that searches it tries 256 - bump times. */
export const addressOf = (kind, record, program) => derive(program, ...SEEDS[kind](record));
/** Whether `key` and the stored bump are those of the content of a decoded account, as the programs check it. */
export function isOwnAddress(kind, record, key, program) {
  const {address, bump} = addressOf(kind, record, program);
  return address === key && bump === record.bump;
}

/** A curve and its two escrows. */
export function curveAddresses(curveProgram, mint, epoch) {
  const curve = derive(curveProgram, 'curv', ['key', mint], ['u16', epoch]).address;
  const own = tag => derive(curveProgram, tag, ['key', curve]).address;
  return {curve, escrow: own('escr'), feeEscrow: own('fesc')};
}
export const shareMintAddress = (curveProgram, curve, resetNonce) => derive(curveProgram, 'shar', ['key', curve], ['u16', resetNonce]).address;

const OBSERVATION_TAG = 0x7665;
/** The venue is the upper half of the tag. A null mask selects the layout without a signer mask. */
export function observationPda(feed, venue, mint, pool, signerMask = 1) {
  const seeds = [pack(['u16', OBSERVATION_TAG], ['u16', venue]), pack(['key', mint]), pack(['key', pool])];
  if (signerMask !== null) {
    if (!Number.isInteger(signerMask) || signerMask < 1 || signerMask > 128 || (signerMask & (signerMask - 1)) !== 0) {
      throw new Error('an observation signer mask must have one bit set');
    }
    seeds.push(pack(['u8', signerMask]));
  }
  return findProgramAddress(seeds, feed);
}
export const observationAddress = (...args) => observationPda(...args).address;
export const mintRefAddress = (feed, mint) => derive(feed, 'mfix', ['key', mint]).address;
export const priceAddress = (feed, mint, unit) => derive(feed, 'mfed', ['key', mint], ['i8', unit]).address;

/**
 * The twelve addresses a graduation searches, in the order of section 9.1, with their bumps and the
 * number of bumps the Verifier tries to find them again. They depend on mint, epoch, Wrapper and
 * Adapter only, so the count is known before a curve opens.
 */
export function poolAddresses(wrapper, adapterProgram, mint, epoch) {
  const pool = derive(wrapper, 'curv', ['key', mint], ['u16', epoch]);
  const own = tag => derive(wrapper, tag, ['key', pool.address]);
  const adapterState = own('adpt');
  const found = {
    pool, reserveReceiver: own('escr'), market: own('mrkt'), adapterState, oracleAuthority: derive(adapterProgram, 'orac', ['key', adapterState.address]),
    rewardRecipient: own('rwrd'), portfolio: own('pfl_'), matcherContext: derive(wrapper, 'mctx', ['key', pool.address], ['u32', 0]),
    depositEscrow: own('desc'), shareEscrow: own('sesc'), releaseEscrow: own('resc'), feeEscrow: own('fesc'),
  };
  const bumps = Object.values(found).map(({bump}) => bump);
  return {
    ...Object.fromEntries(Object.entries(found).map(([name, {address}]) => [name, address])),
    bumps, triedBumps: bumps.reduce((sum, bump) => sum + 256 - bump, 0),
  };
}

export const poolAddress = (wrapper, mint, epoch) => derive(wrapper, ...SEEDS.pool({mint, epoch})).address;
/**
 * What a Wrapper creates after the graduation. A lot has its address in every lock epoch, so its number stays taken until
 * the lot is closed (`lots.mjs`); the epoch it is paid in is the word `epoch` of its record.
 */
export const lpRequestAddress = (wrapper, pool, user, nonce) => derive(wrapper, ...SEEDS.lpRequest({pool, user, nonce})).address;
export const lotAddress = (wrapper, pool, holder, number) => derive(wrapper, ...SEEDS.lot({pool, holder, number})).address;
export const epochEndAddress = (wrapper, pool, epoch) => derive(wrapper, 'lend', ['key', pool], ['u64', epoch]).address;
export const matcherContextAddress = (wrapper, pool, version) => derive(wrapper, 'mctx', ['key', pool], ['u32', version]).address;
export const rewardRecipientAddress = (wrapper, pool) => derive(wrapper, 'rwrd', ['key', pool]).address;
export const oracleAuthorityAddress = (adapterProgram, adapterState) => derive(adapterProgram, 'orac', ['key', adapterState]).address;
