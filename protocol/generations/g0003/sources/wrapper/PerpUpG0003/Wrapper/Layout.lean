/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Error codes, account layouts and address tags of the Wrapper (INTERFACE.md sections 4, 5.4, 10
  and 15.5). Constants only.
-/
import LeanSVM

open LeanSVM

namespace PerpUpG0003.Wrapper

/-! ### Error codes (15.5) used by Identity and GraduateV1 -/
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

/-! ### Address tags (4) -/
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

/-! ### PoolV1 (5.4) -/
abbrev poolMagic : UInt64 := 0x32304c4f4f505550 -- "PUPOOL02"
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
  abbrev mintRef        : UInt64 := 272
  abbrev feeEscrow      : UInt64 := 304
  abbrev releaseEscrow  : UInt64 := 336
  abbrev depositEscrow  : UInt64 := 368
  abbrev shareEscrow    : UInt64 := 400
  abbrev release        : UInt64 := 432
  abbrev marketId       : UInt64 := 464
  abbrev migrationPrice : UInt64 := 472
  abbrev migrationDepth : UInt64 := 480
  abbrev bufferSeed     : UInt64 := 488
  abbrev lastRiskBase   : UInt64 := 528
  abbrev graduatedSlot  : UInt64 := 600
end Pool

/-! ### Fields read from other programs' accounts -/
abbrev curveMagic : UInt64 := 0x3745565255435550 -- "PUCURVE7"
abbrev curveSize : UInt64 := 576
namespace Crv
  abbrev epoch      : UInt64 := 12
  abbrev mint       : UInt64 := 16
  abbrev shareMint  : UInt64 := 48
  abbrev reserve    : UInt64 := 200
  abbrev bufferPaid : UInt64 := 304
  abbrev release    : UInt64 := 376
end Crv
abbrev releaseSize : UInt64 := 544
abbrev releaseWrapper : UInt64 := 64
abbrev priceSize : UInt64 := 304
namespace Price
  abbrev price  : UInt64 := 73
  abbrev depthA : UInt64 := 216
  abbrev depthB : UInt64 := 224
  abbrev unit   : UInt64 := 232
end Price

abbrev tokenSize : UInt64 := 165
abbrev tokenAmount : UInt64 := 64

/-! ### Accounts of Core, Adapter and Matcher at the pin -/
abbrev marketSize : UInt64 := 464
namespace Mkt
  abbrev marketId        : UInt64 := 8
  abbrev rewardRecipient : UInt64 := 312
  abbrev buffer          : UInt64 := 400
end Mkt
abbrev adapterSize : UInt64 := 312
abbrev portfolioSize : UInt64 := 976
namespace Pfl
  abbrev owner   : UInt64 := 56
  abbrev capital : UInt64 := 88
  abbrev matcher : UInt64 := 112
end Pfl
abbrev matcherSize : UInt64 := 1856

end PerpUpG0003.Wrapper
