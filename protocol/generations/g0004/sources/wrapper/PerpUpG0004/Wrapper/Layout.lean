/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Error codes, account layouts and address tags of the Wrapper. Constants only. The offsets of Core's
  records are compared with upstream's own definitions in ../../../proofs/LayoutProof.lean.
-/
import LeanSVM

open LeanSVM

namespace PerpUpG0004.Wrapper

/-! ### Error codes. Numbers shared with the released Wrapper mean the same. -/
abbrev errCurve : UInt64 := 1400
abbrev errReceived : UInt64 := 1401
abbrev errIdentity : UInt64 := 1402
abbrev errMalformed : UInt64 := 1403
abbrev errPosition : UInt64 := 1405
abbrev errAddress : UInt64 := 1408
abbrev errRelease : UInt64 := 1409
abbrev errCoreResult : UInt64 := 1410
abbrev errAccounts : UInt64 := 1411
abbrev errUnfunded : UInt64 := 1416
abbrev errEvidence : UInt64 := 1433
abbrev errOverflow : UInt64 := 1448
/-- The reserved market is not one this graduation can use. -/
abbrev errReservation : UInt64 := 1450
/-- The reserved ceiling is above the current one or below the share the policy asks. -/
abbrev errCeiling : UInt64 := 1451
/-- The evidence and the pool's cash give the matcher no capacity. -/
abbrev errCapacity : UInt64 := 1452

/-! ### Address tags -/
abbrev poolTag : UInt32 := 0x76727563          -- "curv"
abbrev marketTag : UInt32 := 0x746b726d        -- "mrkt"
abbrev adapterTag : UInt32 := 0x74706461       -- "adpt"
abbrev oracleTag : UInt32 := 0x6361726f        -- "orac"
abbrev rewardTag : UInt32 := 0x64727772        -- "rwrd"
abbrev portfolioTag : UInt32 := 0x5f6c6670     -- "pfl_"
abbrev matcherTag : UInt32 := 0x7874636d       -- "mctx"
abbrev reserveTag : UInt32 := 0x72637365       -- "escr"
abbrev feeEscrowTag : UInt32 := 0x63736566     -- "fesc"
abbrev releaseEscrowTag : UInt32 := 0x63736572 -- "resc"
abbrev depositEscrowTag : UInt32 := 0x63736564 -- "desc"
abbrev shareEscrowTag : UInt32 := 0x63736573   -- "sesc"

/-! ### The pool record. The fields the released record has keep their offsets; the share accounting
    of a later slice has the words from 496 and from 608 on, which are zero here. -/
abbrev poolMagic : UInt64 := 0x33304c4f4f505550 -- "PUPOOL03"
abbrev poolSize : UInt64 := 640
namespace Pool
  abbrev bump           : UInt64 := 8
  abbrev rewardBump     : UInt64 := 9
  abbrev unit           : UInt64 := 10
  abbrev epoch          : UInt64 := 12
  abbrev mint           : UInt64 := 16
  abbrev curve          : UInt64 := 48
  abbrev shareMint      : UInt64 := 80
  abbrev market         : UInt64 := 112
  abbrev portfolio      : UInt64 := 144
  abbrev matcherCtx     : UInt64 := 176
  abbrev adapter        : UInt64 := 208
  abbrev feed           : UInt64 := 240
  -- 272, 32 bytes: zero
  abbrev feeEscrow      : UInt64 := 304
  abbrev releaseEscrow  : UInt64 := 336
  abbrev depositEscrow  : UInt64 := 368
  abbrev shareEscrow    : UInt64 := 400
  abbrev release        : UInt64 := 432
  abbrev marketId       : UInt64 := 464
  abbrev migrationPrice : UInt64 := 472
  abbrev migrationDepth : UInt64 := 480
  abbrev reservation    : UInt64 := 488
  abbrev depthRisk      : UInt64 := 528
  abbrev graduatedSlot  : UInt64 := 600
  abbrev baseCapacity   : UInt64 := 632
end Pool

/-! ### Fields read from other programs' accounts -/
abbrev curveMagic : UInt64 := 0x3945565255435550 -- "PUCURVE9"
abbrev curveSize : UInt64 := 688
namespace Crv
  abbrev epoch      : UInt64 := 12
  abbrev mint       : UInt64 := 16
  abbrev shareMint  : UInt64 := 48
  abbrev target        : UInt64 := 176
  abbrev reserve       : UInt64 := 200
  abbrev tradingFeeBps : UInt64 := 216
  abbrev bufferPaid    : UInt64 := 304
  abbrev release       : UInt64 := 376
  abbrev pot           : UInt64 := 608
  abbrev poolPart      : UInt64 := 616
  abbrev capitalPaid   : UInt64 := 640
  abbrev leverage      : UInt64 := 648
  abbrev priceKey      : UInt64 := 656
end Crv
abbrev releaseSize : UInt64 := 544
abbrev releaseWrapper : UInt64 := 64
abbrev priceSize : UInt64 := 304
abbrev priceMagic : UInt64 := 0xcdf47e9d6323f122
namespace Price
  abbrev feedId     : UInt64 := 41
  abbrev price      : UInt64 := 73
  abbrev signedSlot : UInt64 := 208
  abbrev unit       : UInt64 := 232
  abbrev settled    : UInt64 := 296
end Price

abbrev tokenSize : UInt64 := 165
abbrev tokenAmount : UInt64 := 64

/-! ### Accounts of Core, Adapter and the matcher -/
abbrev marketSize : UInt64 := 456
abbrev marketMagic : UInt32 := 0x50544b4d -- "MKTP"
namespace Mkt
  abbrev status          : UInt64 := 4
  abbrev marketId        : UInt64 := 8
  abbrev dex             : UInt64 := 16
  abbrev rewardRecipient : UInt64 := 80
  abbrev maxOi           : UInt64 := 248
  abbrev markPrice       : UInt64 := 280
  abbrev lastOracleSlot  : UInt64 := 288
  abbrev buffer          : UInt64 := 392
end Mkt
abbrev adapterSize : UInt64 := 464
abbrev portfolioSize : UInt64 := 904
namespace Pfl
  abbrev owner   : UInt64 := 40
  abbrev matcher : UInt64 := 72
  abbrev capital : UInt64 := 104
end Pfl
abbrev matcherSize : UInt64 := 232

end PerpUpG0004.Wrapper
