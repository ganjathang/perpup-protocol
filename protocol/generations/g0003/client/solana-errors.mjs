// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The errors of a transaction in the JSON form of the RPC interface: the variants of
// solana-transaction-error 3.4.0 and solana-instruction-error 2.5.0, which the harness pins. An error
// of a later version is not known here, and a packet that ended with it stays open.
const PLAIN_INSTRUCTION_ERRORS = new Set(`
  GenericError InvalidArgument InvalidInstructionData InvalidAccountData AccountDataTooSmall InsufficientFunds IncorrectProgramId
  MissingRequiredSignature AccountAlreadyInitialized UninitializedAccount UnbalancedInstruction ModifiedProgramId ExternalAccountLamportSpend
  ExternalAccountDataModified ReadonlyLamportChange ReadonlyDataModified DuplicateAccountIndex ExecutableModified RentEpochModified
  NotEnoughAccountKeys AccountDataSizeChanged AccountNotExecutable AccountBorrowFailed AccountBorrowOutstanding DuplicateAccountOutOfSync InvalidError
  ExecutableDataModified ExecutableLamportChange ExecutableAccountNotRentExempt UnsupportedProgramId CallDepth MissingAccount ReentrancyNotAllowed
  MaxSeedLengthExceeded InvalidSeeds InvalidRealloc ComputationalBudgetExceeded PrivilegeEscalation ProgramEnvironmentSetupFailure
  ProgramFailedToComplete ProgramFailedToCompile Immutable IncorrectAuthority BorshIoError AccountNotRentExempt InvalidAccountOwner ArithmeticOverflow
  UnsupportedSysvar IllegalOwner MaxAccountsDataAllocationsExceeded MaxAccountsExceeded MaxInstructionTraceLengthExceeded
  BuiltinProgramsMustConsumeComputeUnits`.trim().split(/\s+/));
const PLAIN_TRANSACTION_ERRORS = new Set(`
  AccountInUse AccountLoadedTwice AccountNotFound ProgramAccountNotFound InsufficientFundsForFee InvalidAccountForFee AlreadyProcessed
  BlockhashNotFound CallChainTooDeep MissingSignatureForFee InvalidAccountIndex SignatureFailure InvalidProgramForExecution SanitizeFailure
  ClusterMaintenance AccountBorrowOutstanding WouldExceedMaxBlockCostLimit UnsupportedVersion InvalidWritableAccount WouldExceedMaxAccountCostLimit
  WouldExceedAccountDataBlockLimit TooManyAccountLocks AddressLookupTableNotFound InvalidAddressLookupTableOwner InvalidAddressLookupTableData
  InvalidAddressLookupTableIndex InvalidRentPayingAccount WouldExceedMaxVoteCostLimit WouldExceedAccountDataTotalLimit
  MaxLoadedAccountsDataSizeExceeded InvalidLoadedAccountsDataSizeLimit ResanitizationNeeded UnbalancedTransaction ProgramCacheHitMaxLimit
  CommitCancelled`.trim().split(/\s+/));

const isObject = value => value !== null && typeof value === 'object' && !Array.isArray(value);
const isUint = bits => value => Number.isInteger(value) && value >= 0 && value < 2 ** bits;
const isIndex = isUint(8);
const hasAccountIndex = value => isObject(value) && Object.keys(value).join() === 'account_index' && isIndex(value.account_index);

/** The variants that carry a value, with the check of it. */
const INSTRUCTION_ERRORS = {Custom: isUint(32)};
const TRANSACTION_ERRORS = {
  InstructionError: value => Array.isArray(value) && value.length === 2 && isIndex(value[0]) && isOneOf(PLAIN_INSTRUCTION_ERRORS, INSTRUCTION_ERRORS, value[1]),
  DuplicateInstruction: isIndex, InsufficientFundsForRent: hasAccountIndex, ProgramExecutionTemporarilyRestricted: hasAccountIndex,
};

function isOneOf(plain, carrying, value) {
  if (!isObject(value)) return plain.has(value);
  const [name, ...more] = Object.keys(value);
  return more.length === 0 && Object.hasOwn(carrying, name) && carrying[name](value[name]);
}

export const isTransactionError = err => isOneOf(PLAIN_TRANSACTION_ERRORS, TRANSACTION_ERRORS, err);
