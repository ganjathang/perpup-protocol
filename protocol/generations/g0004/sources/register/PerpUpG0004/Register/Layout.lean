/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Error codes, account layouts, compiled bounds and address tags of the Register
  (INTERFACE.md of the released line, sections 2.1, 4, 5.1, 6 and 15.3), and the flag of an emptied
  market. Constants only.
-/
import LeanSVM

open LeanSVM

namespace PerpUpG0004.Register

/-! ### Error codes (15.3) -/
abbrev errMalformed : UInt64 := 1200
abbrev errNotOperator : UInt64 := 1201
abbrev errConfig : UInt64 := 1202
abbrev errHeadDiffers : UInt64 := 1203
abbrev errSequenceOverflow : UInt64 := 1204
abbrev errReleaseAddress : UInt64 := 1205
abbrev errProgramAccount : UInt64 := 1206
abbrev errProgramData : UInt64 := 1207
abbrev errUpgradeAuthority : UInt64 := 1208
abbrev errWrapperIsPlatform : UInt64 := 1209
abbrev errHandoverIface : UInt64 := 1210
abbrev errVerifierIface : UInt64 := 1211
abbrev errQuoteMint : UInt64 := 1213
abbrev errCurveSigner : UInt64 := 1214
abbrev errEpoch : UInt64 := 1216
abbrev errSlotHeld : UInt64 := 1217
abbrev errLastMarketLive : UInt64 := 1218
abbrev errNotSlotHolder : UInt64 := 1219
abbrev errNotActivated : UInt64 := 1220
abbrev errMarketAddress : UInt64 := 1221
abbrev errMarketExists : UInt64 := 1222
abbrev errFeeRange : UInt64 := 1223
abbrev errEpochOverflow : UInt64 := 1226
abbrev errStaleParams : UInt64 := 1227
abbrev errTokenProgram : UInt64 := 1229
abbrev errVault : UInt64 := 1230
abbrev errNotBootstrap : UInt64 := 1232
abbrev errConfigExists : UInt64 := 1233
abbrev errReleaseBinding : UInt64 := 1247
abbrev errEmptyExecutable : UInt64 := 1249
abbrev errCommittedOverflow : UInt64 := 1250
abbrev errZeroOperator : UInt64 := 1251
abbrev errSlot : UInt64 := 1252
abbrev errNoOperatorProposal : UInt64 := 1254
abbrev errNotProposedOperator : UInt64 := 1255
abbrev errNotPendingRelease : UInt64 := 1256
abbrev errNoticeRunning : UInt64 := 1257
abbrev errReleasePending : UInt64 := 1258
abbrev errMarketRecord : UInt64 := 1260
abbrev errAlreadyResolved : UInt64 := 1261
abbrev errNoticeRange : UInt64 := 1263
abbrev errTargetRange : UInt64 := 1264
abbrev errExpiryRange : UInt64 := 1265
abbrev errComponentCount : UInt64 := 1266
abbrev errSameOperator : UInt64 := 1268
abbrev errEvidenceOffsets : UInt64 := 1269
abbrev errLastMarketAccount : UInt64 := 1270
abbrev errReservedEpoch : UInt64 := 1271
abbrev errMarketBinding : UInt64 := 1272
abbrev errParamsOverflow : UInt64 := 1274
abbrev errTimeOverflow : UInt64 := 1275
abbrev errReleaseRecord : UInt64 := 1276
abbrev errUnfunded : UInt64 := 1277
abbrev errAlreadyEmptied : UInt64 := 1278
/-! 1253 and 1279 belonged to the retired opcodes 11 and 12 and are not used again. -/

/-! ### Compiled bounds (2.1) -/
-- NOTICE_MIN_SECONDS depends on the cluster: generate.mjs writes it to Ids.lean.
abbrev NOTICE_MAX_SECONDS : UInt64 := 2592000
abbrev CURVE_FEE_MIN_BPS : UInt64 := 80
abbrev CURVE_FEE_MAX_BPS : UInt64 := 110
abbrev TARGET_MIN : UInt64 := 1000000
abbrev TARGET_MAX : UInt64 := 1000000000000
abbrev OPERATOR_PROPOSAL_MAX_SECONDS : UInt64 := 604800
abbrev MAX_COMPONENTS : UInt64 := 4
abbrev IFACE_V1 : UInt16 := 1

/-! ### Address tags (4) -/
abbrev configTag : UInt32 := 0x67666372   -- "rcfg"
abbrev releaseTag : UInt32 := 0x736c6572  -- "rels"
abbrev slotTag : UInt32 := 0x73746e6d     -- "mnts"
abbrev marketTag : UInt32 := 0x69746b6d   -- "mkti"
abbrev curveTag : UInt32 := 0x76727563    -- "curv"

/-! ### Commitment domains -/
abbrev manifestDomain : UInt64 := 0x3130494e414d5550 -- "PUMANI01"
abbrev wrapperDomain : UInt64 := 0x3230504152575550  -- "PUWRAP02"

/-! ### ConfigV1 -/
abbrev configMagic : UInt64 := 0x3346434745525550 -- "PUREGCF3"
abbrev configSize : UInt64 := 256
namespace Cfg
  abbrev bump            : UInt64 := 8
  abbrev proposalSet     : UInt64 := 9
  abbrev operator        : UInt64 := 16
  abbrev pendingOperator : UInt64 := 48
  abbrev proposalExpiry  : UInt64 := 80
  abbrev head            : UInt64 := 88
  abbrev headVersion     : UInt64 := 120
  abbrev nextSequence    : UInt64 := 128
  abbrev pendingRelease  : UInt64 := 136
  abbrev paramsVersion   : UInt64 := 168
  abbrev curveTarget     : UInt64 := 176
  abbrev curveFeeBps     : UInt64 := 184
  abbrev noticeSeconds   : UInt64 := 192
end Cfg

/-! ### ReleaseV1 -/
abbrev releaseMagic : UInt64 := 0x3430304c45525550 -- "PUREL004"
abbrev releaseSize : UInt64 := 544
abbrev statusPending : UInt8 := 1
abbrev statusActivated : UInt8 := 2
abbrev statusCancelled : UInt8 := 3
namespace Rel
  abbrev sequence        : UInt64 := 8
  abbrev handoverIface   : UInt64 := 16
  abbrev bump            : UInt64 := 24
  abbrev status          : UInt64 := 25
  abbrev componentCount  : UInt64 := 26
  abbrev evidenceMinSize : UInt64 := 28
  abbrev predecessor     : UInt64 := 32
  abbrev wrapper         : UInt64 := 64
  abbrev verifier        : UInt64 := 96
  abbrev feedProgram     : UInt64 := 128
  abbrev quoteMint       : UInt64 := 160
  abbrev tokenProgram    : UInt64 := 192
  abbrev vault           : UInt64 := 224
  abbrev preState        : UInt64 := 256
  abbrev components      : UInt64 := 288
  abbrev policy          : UInt64 := 416
  abbrev manifest        : UInt64 := 448
  abbrev qualification   : UInt64 := 480
  abbrev schemaId        : UInt64 := 512
  abbrev proposedAt      : UInt64 := 520
  abbrev eligibleAt      : UInt64 := 528
  abbrev activatedSlot   : UInt64 := 536
end Rel

/-! ### MintSlotV1 -/
abbrev slotMagic : UInt64 := 0x33544f4c534d5550 -- "PUMSLOT3"
abbrev slotSize : UInt64 := 160
namespace Slot
  abbrev bump           : UInt64 := 8
  abbrev instanceBump   : UInt64 := 9
  abbrev lastEpoch      : UInt64 := 10
  abbrev committed      : UInt64 := 12
  abbrev mint           : UInt64 := 16
  abbrev fundingCurve   : UInt64 := 48
  abbrev lastInstance   : UInt64 := 80
  -- 112 to 143 are reserved: zero when the slot is created, never read or written.
  abbrev lastReleaseSeq : UInt64 := 144
end Slot

/-! ### CurveV1 of the Curve: what a succession reads -/
abbrev curveMagic : UInt64 := 0x3745565255435550 -- "PUCURVE7"
abbrev curveSize : UInt64 := 576
namespace Crv
  abbrev boundVersion : UInt64 := 496
end Crv

/-! ### MarketInstanceV1 -/
abbrev marketMagic : UInt64 := 0x333049544b4d5550 -- "PUMKTI03"
abbrev marketSize : UInt64 := 320
namespace Mkt
  abbrev bump          : UInt64 := 8
  abbrev resolved      : UInt64 := 9
  abbrev epoch         : UInt64 := 10
  abbrev emptied       : UInt64 := 12
  abbrev mint          : UInt64 := 16
  abbrev release       : UInt64 := 48
  abbrev market        : UInt64 := 80
  abbrev aux           : UInt64 := 112
  abbrev pool          : UInt64 := 144
  abbrev shareMint     : UInt64 := 176
  abbrev evidence      : UInt64 := 208
  abbrev curve         : UInt64 := 240
  abbrev releaseSeq    : UInt64 := 272
  abbrev committedSlot : UInt64 := 280
  abbrev resolvedSlot  : UInt64 := 288
  abbrev unitId        : UInt64 := 296
end Mkt

/-! ### External account formats -/
abbrev programAccountSize : UInt64 := 36
abbrev programDataHeader : UInt64 := 45
abbrev tokenAccountSize : UInt64 := 165

end PerpUpG0004.Register
