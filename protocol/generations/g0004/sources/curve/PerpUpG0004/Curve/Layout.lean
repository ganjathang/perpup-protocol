/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Error codes, account layouts, compiled constants and address tags of the Curve
  (INTERFACE.md sections 2.1, 4, 5.2, 7 and 15.2). Constants only.
-/
import LeanSVM

open LeanSVM

namespace PerpUpG0004.Curve

/-! ### Error codes (15.2) -/
abbrev errConfig : UInt64 := 1100
abbrev errRelease : UInt64 := 1101
abbrev errNotBound : UInt64 := 1102
abbrev errBoundVersion : UInt64 := 1103
abbrev errBoundSequence : UInt64 := 1104
abbrev errHandoverIface : UInt64 := 1105
abbrev errVerifierIface : UInt64 := 1106
abbrev errReleaseQuote : UInt64 := 1108
abbrev errNotPool : UInt64 := 1109
abbrev errPoolUnsigned : UInt64 := 1110
abbrev errReserveReceiver : UInt64 := 1111
abbrev errBufferReceiver : UInt64 := 1112
abbrev errNextInstruction : UInt64 := 1113
abbrev errNotTopLevel : UInt64 := 1114
abbrev errNotLast : UInt64 := 1115
abbrev errInstructions : UInt64 := 1116
abbrev errNotHandover : UInt64 := 1117
abbrev errNotFull : UInt64 := 1118
abbrev errPreState : UInt64 := 1119
abbrev errVault : UInt64 := 1120
abbrev errEvidence : UInt64 := 1121
abbrev errSupplyShort : UInt64 := 1122
abbrev errEvidenceTime : UInt64 := 1126
abbrev errEvidenceSlot : UInt64 := 1128
abbrev errReserveShort : UInt64 := 1136
abbrev errFeesShort : UInt64 := 1137
abbrev errReserveMoved : UInt64 := 1138
abbrev errBufferMoved : UInt64 := 1139
abbrev errHandoverAuthority : UInt64 := 1140
abbrev errHandoverSupply : UInt64 := 1141
abbrev errReleaseChanged : UInt64 := 1142
abbrev errVerifierProgram : UInt64 := 1143
abbrev errFinalSupply : UInt64 := 1144
abbrev errFinalAuthority : UInt64 := 1145
abbrev errFreezeAuthority : UInt64 := 1146
abbrev errFinalEscrow : UInt64 := 1147
abbrev errVaultGrowth : UInt64 := 1148
abbrev errReceiverOpen : UInt64 := 1149
abbrev errRegisterProgram : UInt64 := 1150
abbrev errPoolDiffers : UInt64 := 1151
abbrev errMalformed : UInt64 := 1152
abbrev errEvidenceChanged : UInt64 := 1154
abbrev errBuyRelease : UInt64 := 1157
abbrev errBuyEpoch : UInt64 := 1160
abbrev errSweepHandover : UInt64 := 1162
abbrev errRentPayer : UInt64 := 1163
abbrev errTreasury : UInt64 := 1164
abbrev errOpeningTerms : UInt64 := 1165
abbrev errReceiverDiffers : UInt64 := 1166
abbrev errBuyConfig : UInt64 := 1167
abbrev errCurveToken : UInt64 := 1168
abbrev errBuySpend : UInt64 := 1169
abbrev errNoHolders : UInt64 := 1171
abbrev errBuyPhase : UInt64 := 1172
abbrev errBuyZero : UInt64 := 1173
abbrev errBuyShares : UInt64 := 1174
abbrev errUserToken : UInt64 := 1175
abbrev errSellPhase : UInt64 := 1176
abbrev errSellShares : UInt64 := 1177
abbrev errSellMinimum : UInt64 := 1178
abbrev errSellZero : UInt64 := 1179
abbrev errNotFrozen : UInt64 := 1180
abbrev errReopenEarly : UInt64 := 1181
abbrev errResetPhase : UInt64 := 1182
/-- The price account of an opening is not a finished record of the price program for the coin. -/
abbrev errSource : UInt64 := 1183
/-- Of the price program's record: its length and where it names the coin that it prices. -/
abbrev sourceSize : UInt64 := 304
abbrev sourceCoin : UInt64 := 41
/-- Where the price program's record names the unit of its price. -/
abbrev sourceUnit : UInt64 := 232
/-- Of Core's market and portfolio accounts: length and first four bytes. -/
abbrev coreMarketSize : UInt64 := 456
abbrev coreMarketMagic : UInt32 := 0x50544b4d -- "MKTP"
abbrev corePortfolioSize : UInt64 := 904
abbrev corePortfolioMagic : UInt32 := 0x4f4c4650 -- "PFLO"
abbrev errLedger : UInt64 := 1189
abbrev errOverflow : UInt64 := 1190
abbrev errCurve : UInt64 := 1191
abbrev errTail : UInt64 := 1192
abbrev errResetSupply : UInt64 := 1193
abbrev errForbiddenMint : UInt64 := 1194
abbrev errUnfunded : UInt64 := 1197
abbrev errOvertaken : UInt64 := 1198
/-- The market or portfolio account of a finalisation is not Core's. -/
abbrev errFinalMarket : UInt64 := 1195
/-! 1158, 1170 and 1199 are retired and not used again. -/

/-! ### Compiled constants (2.1) -/
abbrev BPS : UInt64 := 10000
abbrev CURVE_FEE_MIN_BPS : UInt16 := 80
abbrev CURVE_FEE_MAX_BPS : UInt16 := 9999
abbrev TRADING_FEE_MIN_BPS : UInt16 := 10
abbrev TRADING_FEE_MAX_BPS : UInt16 := 1000
/-- One whole unit of the quote token. A target is a whole number of them. -/
abbrev QUOTE_UNIT : UInt64 := 1000000
/-- Two units: the pool of a smaller curve could not hold the least margin that Core asks of a position with the fee of taking
    it over (`Policy.LP_RESERVE_LEAST`). -/
abbrev TARGET_MIN : UInt64 := 2000000
abbrev TARGET_MAX : UInt64 := 1000000000000
abbrev BUFFER_SEED_BPS : UInt64 := 80
abbrev VIRTUAL_QUOTE_MULT : UInt64 := 9
abbrev VIRTUAL_SHARES_MULT : UInt64 := 2000
/-- The kinds of a curve, chosen by the opener: a bonding curve, or a fair launch at one price, with neither pot nor entry. -/
abbrev kindCurve : UInt8 := 0
abbrev kindFair : UInt8 := 1
/-- The shares that a fair launch mints for one atom. -/
abbrev FAIR_SHARES : UInt64 := 200
/-- The protocol gets one part in this many of a fee that the buffer leaves. -/
abbrev PROTOCOL_PARTS : UInt64 := 5
/-- Most of the opening price that the pot may hold per issued share. It bounds what an entry adds to a purchase. -/
abbrev POT_CAP_BPS : UInt64 := 2000
abbrev REOPEN_DELAY_SECONDS : UInt64 := 600
abbrev EVIDENCE_MAX_AGE_SECONDS : UInt64 := 60
abbrev EVIDENCE_MAX_FUTURE_SECONDS : UInt64 := 30
abbrev EVIDENCE_MAX_AGE_SLOTS : UInt64 := 286
abbrev TOKEN_DECIMALS : UInt8 := 6
abbrev IFACE_V1 : UInt16 := 1
abbrev ACCEPT_ZERO : UInt8 := 1
/-- Longest account tail of a finalisation (section 7.9). The compiler needs one path per length. -/
abbrev MAX_TAIL : UInt64 := 16

/-! ### Address tags (4) -/
abbrev configTag : UInt32 := 0x67666372       -- "rcfg"
abbrev curveTag : UInt32 := 0x76727563        -- "curv"
abbrev shareTag : UInt32 := 0x72616873        -- "shar"
abbrev escrowTag : UInt32 := 0x72637365       -- "escr"
abbrev feeEscrowTag : UInt32 := 0x63736566    -- "fesc"

/-- The first eight bytes of what an offer is the digest of. -/
abbrev offerDomain : UInt64 := 0x32524546464f5550 -- "PUOFFER2"
abbrev evidenceDomain : UInt64 := 0x3230305645475550 -- "PUGEV002"

/-! ### The curve record. `offer` is the digest of the coin and the six terms, which stand here in clear, and with `epoch`
    it gives the address.

    The fee escrow owes `buffer + pot + poolPart + protocol + ownerlessHeld`; `carry` counts fifths of a
    unit and is no money. `feeAccrued` counts the fees charged, without the entries that buyers pay into the pot.
    `capitalPaid` is what the reserve receiver was paid at the handover, `bufferPaid` what the buffer receiver was paid. -/
abbrev curveMagic : UInt64 := 0x3945565255435550 -- "PUCURVE9"
abbrev curveSize : UInt64 := 688
abbrev phaseOpen : UInt8 := 0
abbrev phaseFrozen : UInt8 := 1
abbrev phaseGraduated : UInt8 := 2
abbrev phaseHandover : UInt8 := 3
namespace Crv
  abbrev phase             : UInt64 := 8
  abbrev bump              : UInt64 := 9
  abbrev reopened          : UInt64 := 10
  abbrev overtaken         : UInt64 := 11
  abbrev epoch             : UInt64 := 12
  abbrev kind              : UInt64 := 14
  abbrev mint              : UInt64 := 16
  abbrev shareMint         : UInt64 := 48
  abbrev escrow            : UInt64 := 80
  abbrev feeEscrow         : UInt64 := 112
  abbrev payer             : UInt64 := 144
  abbrev target            : UInt64 := 176
  abbrev virtualQuote      : UInt64 := 184
  abbrev virtualShares     : UInt64 := 192
  abbrev reserve           : UInt64 := 200
  abbrev feeBps            : UInt64 := 208
  abbrev tradingFeeBps     : UInt64 := 216
  abbrev openedAt          : UInt64 := 224
  abbrev frozenAt          : UInt64 := 232
  abbrev graduatedAt       : UInt64 := 240
  abbrev feeAccrued        : UInt64 := 248
  abbrev ownerlessAccrued  : UInt64 := 256
  abbrev buffer            : UInt64 := 264
  abbrev ownerlessHeld     : UInt64 := 272
  abbrev paidFees          : UInt64 := 280
  abbrev paidOwnerless     : UInt64 := 288
  abbrev paidDonations     : UInt64 := 296
  abbrev bufferPaid        : UInt64 := 304
  abbrev reserveReceiver   : UInt64 := 312
  abbrev pool              : UInt64 := 344
  abbrev release           : UInt64 := 376
  abbrev evidence          : UInt64 := 408
  abbrev preState          : UInt64 := 440
  abbrev vaultBefore       : UInt64 := 472
  abbrev supply            : UInt64 := 480
  abbrev escrowAfter       : UInt64 := 488
  abbrev headVersion       : UInt64 := 496
  abbrev market            : UInt64 := 504
  abbrev bufferReceiver    : UInt64 := 544
  abbrev offer             : UInt64 := 576
  abbrev pot               : UInt64 := 608
  abbrev poolPart          : UInt64 := 616
  abbrev protocol          : UInt64 := 624
  abbrev carry             : UInt64 := 632
  abbrev capitalPaid       : UInt64 := 640
  abbrev leverage          : UInt64 := 648
  abbrev priceKey          : UInt64 := 656
end Crv

/-! ### Register records the Curve reads (5.1) -/
abbrev configMagic : UInt64 := 0x3346434745525550 -- "PUREGCF3"
abbrev configSize : UInt64 := 256
namespace Cfg
  abbrev bump          : UInt64 := 8
  abbrev head          : UInt64 := 88
  abbrev headVersion   : UInt64 := 120
end Cfg

abbrev releaseMagic : UInt64 := 0x3430304c45525550 -- "PUREL004"
abbrev releaseSize : UInt64 := 544
namespace Rel
  abbrev sequence        : UInt64 := 8
  abbrev handoverIface   : UInt64 := 16
  abbrev verifierIface   : UInt64 := 18
  abbrev timeOffset      : UInt64 := 20
  abbrev slotOffset      : UInt64 := 22
  abbrev evidenceMinSize : UInt64 := 28
  abbrev wrapper         : UInt64 := 64
  abbrev verifier        : UInt64 := 96
  abbrev feedProgram     : UInt64 := 128
  abbrev quoteMint       : UInt64 := 160
  abbrev vault           : UInt64 := 224
  abbrev preState        : UInt64 := 256
end Rel

/-! ### External account formats -/
abbrev tokenSize : UInt64 := 165
abbrev mintSize : UInt64 := 82
namespace Tok
  abbrev owner          : UInt64 := 32
  abbrev amount         : UInt64 := 64
  abbrev delegate       : UInt64 := 72
  abbrev state          : UInt64 := 108
  abbrev closeAuthority : UInt64 := 129
end Tok
namespace Mint
  abbrev authorityTag    : UInt64 := 0
  abbrev authority       : UInt64 := 4
  abbrev supply          : UInt64 := 36
  abbrev initialized     : UInt64 := 45
  abbrev freezeTag       : UInt64 := 46
end Mint

end PerpUpG0004.Curve
