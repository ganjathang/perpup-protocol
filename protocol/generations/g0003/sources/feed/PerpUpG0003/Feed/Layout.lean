/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Error codes, account and message layouts, limits and address tags of the FEED
  (INTERFACE.md sections 3, 4, 5.3, 8 and 15.1). Constants only. Every other program, client and
  fixture takes its FEED offsets from this file; `generate.mjs` exports them.
-/
import LeanSVM

open LeanSVM

namespace PerpUpG0003.Feed

/-! ### Error codes (15.1) -/
abbrev errMalformed : UInt64 := 1000
abbrev errAccounts : UInt64 := 1001
abbrev errSysvar : UInt64 := 1002
abbrev errNoSignature : UInt64 := 1003
abbrev errPublisher : UInt64 := 1004
abbrev errDomain : UInt64 := 1005
abbrev errPair : UInt64 := 1006
abbrev errVenue : UInt64 := 1007
abbrev errRecord : UInt64 := 1008
abbrev errPrice : UInt64 := 1009
abbrev errStale : UInt64 := 1010
abbrev errNotNewer : UInt64 := 1011
abbrev errSameVenue : UInt64 := 1012
abbrev errDisagree : UInt64 := 1013
abbrev errSamePool : UInt64 := 1014
abbrev errConfidence : UInt64 := 1015
abbrev errNotSameRound : UInt64 := 1017
abbrev errDepth : UInt64 := 1018
abbrev errUnit : UInt64 := 1019
abbrev errReserved : UInt64 := 1020
abbrev errWsolReference : UInt64 := 1023
abbrev errAddress : UInt64 := 1024
abbrev errReference : UInt64 := 1025
abbrev errExists : UInt64 := 1026
abbrev errSourceSlot : UInt64 := 1028
abbrev errLayoutVersion : UInt64 := 1031
abbrev errPublishFiner : UInt64 := 1034
abbrev errPublishDomain : UInt64 := 1035
abbrev errPredecessor : UInt64 := 1036
abbrev errTwoHopWsol : UInt64 := 1037
abbrev errDigest : UInt64 := 1039
abbrev errUnfunded : UInt64 := 1040
abbrev errSigners : UInt64 := 1041
abbrev errReports : UInt64 := 1042

/-! ### Limits (3.1, 8.2 to 8.4). Units are compared as `byte XOR 128`. -/
abbrev QUOTE_DECIMALS : UInt8 := 6
abbrev UNIT_LOWEST : UInt8 := 119 -- -9
abbrev UNIT_HIGHEST : UInt8 := 146 -- 18
abbrev MAX_AGE_SECONDS : UInt64 := 60
abbrev MAX_AHEAD_SECONDS : UInt64 := 30
abbrev MAX_DEPTH : UInt64 := 100000000000000000
abbrev MAX_REF_SLOT_DISTANCE : UInt64 := 2
abbrev FLAG_TWO_HOP : UInt8 := 1

/-! ### Address tags (4) -/
abbrev recordTag : UInt32 := 0x7665 -- plus venue * 65536
abbrev mintRefTag : UInt32 := 0x7869666d -- "mfix"
abbrev priceTag : UInt32 := 0x6465666d -- "mfed"

/-! ### Signed message, 256 bytes (8.2) -/
abbrev DOMAIN_0 : UInt64 := 0x465f505550524550
abbrev DOMAIN_1 : UInt64 := 0x3453424f5f444545 -- "PERPUP_FEED_OBS4"
namespace Msg
  abbrev genesis : UInt64 := 16
  abbrev program : UInt64 := 48
  abbrev mint : UInt64 := 80
  abbrev pool : UInt64 := 112
  abbrev peerPool : UInt64 := 144
  abbrev venue : UInt64 := 176
  abbrev peerVenue : UInt64 := 178
  abbrev baseDecimals : UInt64 := 180
  abbrev quoteDecimals : UInt64 := 181
  abbrev unit : UInt64 := 182
  abbrev flags : UInt64 := 183
  abbrev price : UInt64 := 184
  abbrev conf : UInt64 := 192
  abbrev depth : UInt64 := 200
  abbrev obsSlot : UInt64 := 208
  abbrev obsTime : UInt64 := 216
  abbrev signedSlot : UInt64 := 224
  abbrev pairDigest : UInt64 := 232
end Msg

/-! ### ObservationV3 (5.3) -/
abbrev recordMagic : UInt64 := 0x3630444956455550 -- "PUEVID06"
abbrev recordSize : UInt64 := 192
namespace Rec
  abbrev mint : UInt64 := 8
  abbrev pool : UInt64 := 40
  abbrev peerPool : UInt64 := 72
  abbrev venue : UInt64 := 104
  abbrev peerVenue : UInt64 := 106
  abbrev baseDecimals : UInt64 := 108
  abbrev quoteDecimals : UInt64 := 109
  abbrev unit : UInt64 := 110
  abbrev bump : UInt64 := 111
  abbrev price : UInt64 := 112
  abbrev conf : UInt64 := 120
  abbrev depth : UInt64 := 128
  abbrev obsSlot : UInt64 := 136
  abbrev obsTime : UInt64 := 144
  abbrev signedSlot : UInt64 := 152
  abbrev signerMask : UInt64 := 160
  abbrev flags : UInt64 := 161
  abbrev pairDigest : UInt64 := 168
end Rec

/-! ### MintRefV1 (5.3) -/
abbrev mintRefMagic : UInt64 := 0x32304645524d5550 -- "PUMREF02"
abbrev mintRefSize : UInt64 := 224
namespace Ref
  abbrev bump : UInt64 := 8
  abbrev hasHistory : UInt64 := 9
  abbrev refUnit : UInt64 := 10
  abbrev selValid : UInt64 := 11
  abbrev selUnit : UInt64 := 12
  abbrev armed : UInt64 := 13
  abbrev candUnit : UInt64 := 14
  abbrev flags : UInt64 := 15
  abbrev mint : UInt64 := 16
  abbrev refPrice : UInt64 := 48
  abbrev refConf : UInt64 := 56
  abbrev refTime : UInt64 := 64
  abbrev refPostedSlot : UInt64 := 72
  abbrev refObsSlot : UInt64 := 80
  abbrev refSignedSlot : UInt64 := 88
  abbrev depthA : UInt64 := 96
  abbrev depthB : UInt64 := 104
  abbrev refDigest : UInt64 := 112
  abbrev armedAt : UInt64 := 136
  abbrev candPrice : UInt64 := 144
  abbrev candTime : UInt64 := 152
  abbrev candDigest : UInt64 := 160
  abbrev venueA : UInt64 := 184
  abbrev venueB : UInt64 := 186
  abbrev candSignedSlot : UInt64 := 188
  abbrev armedRefTime : UInt64 := 196
  abbrev candPostedSlot : UInt64 := 204
  abbrev reserved : UInt64 := 212
end Ref

/-! ### PriceV3 (5.3): the first 133 bytes are the Pyth V2 price update the Adapter reads. -/
abbrev priceDiscriminator : UInt64 := 0xcdf47e9d6323f122
abbrev priceSize : UInt64 := 304
abbrev priceLayoutVersion : UInt16 := 3
abbrev EXPONENT_E6 : UInt32 := 0xfffffffa -- -6
namespace Price
  abbrev authority : UInt64 := 8
  abbrev verification : UInt64 := 40
  abbrev feedId : UInt64 := 41
  abbrev price : UInt64 := 73
  abbrev conf : UInt64 := 81
  abbrev exponent : UInt64 := 89
  abbrev publishTime : UInt64 := 93
  abbrev previousPublishTime : UInt64 := 101
  abbrev emaPrice : UInt64 := 109
  abbrev emaConf : UInt64 := 117
  abbrev postedSlot : UInt64 := 125
  abbrev mintRef : UInt64 := 136
  abbrev reservedA : UInt64 := 168
  abbrev obsSlot : UInt64 := 200
  abbrev signedSlot : UInt64 := 208
  abbrev depthA : UInt64 := 216
  abbrev depthB : UInt64 := 224
  abbrev unit : UInt64 := 232
  abbrev bump : UInt64 := 233
  abbrev venueA : UInt64 := 234
  abbrev venueB : UInt64 := 236
  abbrev flags : UInt64 := 238
  abbrev reservedB : UInt64 := 239
  abbrev digest : UInt64 := 264
  abbrev layoutVersion : UInt64 := 288
  abbrev reservedC : UInt64 := 290
end Price

end PerpUpG0003.Feed
