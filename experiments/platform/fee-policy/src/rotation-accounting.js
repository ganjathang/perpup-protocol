// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
export function rotationAccounting() {
  // Generation 2 Graduate.lean:398,550–559 starts at version 0 and allocates
  // a new 1,856-byte context at each successive version.
  // protocol/generations/curve-first-1/release/deploy-lib.mjs:57 uses this rent formula.
  const contextDataBytes = 1856;
  const storageOverheadBytes = 128;
  const lamportsPerByteYear = 3480n;
  const exemptionYears = 2;
  const rentPerContextLamports =
    BigInt(contextDataBytes + storageOverheadBytes) * lamportsPerByteYear * BigInt(exemptionYears);

  const rotations = Array.from({ length: 100 }, (_, index) => {
    const newContextVersion = index + 1;
    return {
      priorContextVersion: index,
      newContextVersion,
      contextDataBytes,
      rentFundedLamports: rentPerContextLamports,
      modeledRentReclaimedLamports: 0n,
      cumulativeRotationRentLamports: BigInt(newContextVersion) * rentPerContextLamports,
      totalFundedContextRentLamports: BigInt(newContextVersion + 1) * rentPerContextLamports,
    };
  });

  return {
    rentAssumption: {
      verifiedOnChain: false,
      formula: '(contextDataBytes + storageOverheadBytes) * lamportsPerByteYear * exemptionYears',
      storageOverheadBytes,
      lamportsPerByteYear,
      exemptionYears,
      retainsRetiredContexts: true,
    },
    initialContext: { version: 0, contextDataBytes, rentFundedLamports: rentPerContextLamports },
    rotations,
    totals: {
      rotationContexts: rotations.length,
      rotationDataBytes: rotations.length * contextDataBytes,
      rotationRentLamports: rotations.at(-1).cumulativeRotationRentLamports,
      contextsIncludingInitial: rotations.length + 1,
      dataBytesIncludingInitial: (rotations.length + 1) * contextDataBytes,
      rentLamportsIncludingInitial: rotations.at(-1).totalFundedContextRentLamports,
    },
  };
}
