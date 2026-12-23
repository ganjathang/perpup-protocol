/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Pure arithmetic and decisions of the FEED (INTERFACE.md sections 8.3, 8.4 and 8.6). The program
  computes with these definitions and `proofs/FeedModel.lean` proves its theorems about them.
  Units are `byte XOR 128`, so -9 is 119 and 18 is 146.
-/
namespace PerpUpG0003.Feed

/-- Greatest age of a signed slot; from sources/slots.mjs. -/
abbrev MAX_AGE_SLOTS : UInt64 := 286

/-- `10^k` for `k <= 8`. A larger `k` gives `10^8`; every caller has bounded `k` before. -/
@[inline] def pow10 (k : UInt64) : UInt64 :=
  if k == 0 then 1 else if k == 1 then 10 else if k == 2 then 100 else if k == 3 then 1000
  else if k == 4 then 10000 else if k == 5 then 100000 else if k == 6 then 1000000
  else if k == 7 then 10000000 else 100000000

@[inline] def inBand (p : UInt64) : Bool := 10000 <= p && p < 100000000

@[inline] def distance (a b : UInt64) : UInt64 := max a b - min a b

/-! ### Publishers (8.2, 8.3). A signer is one bit; 0 is no publisher. -/

/-- The bit of the compiled key that signed. Slots from `count` on are empty and match nothing. -/
@[inline] def signerBit (count : UInt64) (first second third : Bool) : UInt64 :=
  if first then 1 else if second && count >= 2 then 2 else if third && count >= 3 then 4 else 0

/-- Both records of a report come from one signer. -/
@[inline] def oneSigner (a b : UInt64) : Bool := a != 0 && a == b

/-- Two reports by different signers. `a`, `b` are the signers of the first, `c`, `d` of the second. -/
@[inline] def twoSigners (a b c d : UInt64) : Bool := oneSigner a b && oneSigner c d && a != c

/-! ### One round from two venues (8.3, steps 6 to 9) -/

@[inline] def satSub (a b : UInt64) : UInt64 := if a > b then a - b else 0

@[inline] def venuesAgree (pa pb : UInt64) : Bool := distance pa pb <= min pa pb * 100 / 10000

@[inline] def meanOf (pa pb : UInt64) : UInt64 := min pa pb + distance pa pb / 2

@[inline] def widenedConf (pa pb ca cb : UInt64) : UInt64 :=
  max ca cb + (distance pa pb - distance pa pb / 2)

/-- Whether `floor(price * r / 10^6)` lies below the upper edge of the band. Then every product of
    the conversion fits 64 bits. `r` is a WSOL price and not zero. -/
@[inline] def convertible (price r : UInt64) : Bool := price <= 99999999999999 / r

@[inline] def convertPrice (price r : UInt64) : UInt64 := price * r / 1000000

@[inline] def convertUpper (price conf r dr : UInt64) : UInt64 :=
  ((price + conf) * (r + dr) + 999999) / 1000000

@[inline] def convertLower (price conf r dr : UInt64) : UInt64 :=
  satSub price conf * satSub r dr / 1000000

@[inline] def convertConf (price conf r dr : UInt64) : UInt64 :=
  max (convertUpper price conf r dr - convertPrice price r) (convertPrice price r - convertLower price conf r dr)

/-- Whether whole quote units per WSOL alone keep the converted depth inside its bound. -/
@[inline] def depthConvertible (depth low : UInt64) : Bool :=
  low < 1000000 || depth <= 100000000000000000 / (low / 1000000)

/-- `floor(depth * low / 10^6)`, split so that no product exceeds 64 bits. -/
@[inline] def convertDepth (depth low : UInt64) : UInt64 :=
  depth * (low / 1000000) + depth / 1000000 * (low % 1000000) + depth % 1000000 * (low % 1000000) / 1000000

/-! ### Comparison across units (8.4) -/

@[inline] def allowance (dt : UInt64) : UInt64 := min 3500 (500 + 50 * min dt 1000)

/-- A price at `unit`, expressed in the coarser of `unit` and `other`. -/
@[inline] def atCoarser (price unit other : UInt64) : UInt64 :=
  if other > unit then price * pow10 (other - unit) else price

@[inline] def inside (p u p0 u0 dt : UInt64) : Bool :=
  distance u u0 <= 4 &&
    distance (atCoarser p u u0) (atCoarser p0 u0 u) * 10000 <= atCoarser p0 u0 u * allowance dt

@[inline] def agrees (p u pc uc : UInt64) : Bool :=
  distance u uc <= 4 &&
    distance (atCoarser p u uc) (atCoarser pc uc u) * 10000 <= min (atCoarser p u uc) (atCoarser pc uc u) * 100

/-- Age at most `limit`; a value ahead of `now` counts as fresh. -/
@[inline] def notOlder (now t limit : UInt64) : Bool := t >= now || now - t <= limit

/-- The arming is live (step 0). -/
@[inline] def armingLive (armed now armedAt armedRefTime refTime : UInt64) : Bool :=
  armed == 1 && armedAt <= now && now - armedAt < 1200 && armedRefTime == refTime

/-- The candidate can be confirmed as far as time and slots go (row 8). The order of the two times is
    known before they are subtracted: the local clock may have gone back since the arming. -/
@[inline] def ripe (now armedAt candTime slot candSignedSlot : UInt64) : Bool :=
  armedAt <= now && now - armedAt >= 300 && notOlder now candTime 60 && notOlder slot candSignedSlot MAX_AGE_SLOTS

/-- The first matching row of the table in 8.4. -/
@[inline] def firstRow (noReference same notNewer live sameAsCandidate notNewerThanCandidate isInside confirms : Bool) : UInt64 :=
  if noReference then 1
  else if same then 2
  else if notNewer then 3
  else if live && sameAsCandidate then 4
  else if live && notNewerThanCandidate then 5
  else if isInside then 6
  else if !live then 7
  else if confirms then 8
  else 9

/-! ### Unit selection (8.6). A selection is a unit, 0 stands for none. -/

@[inline] def eligible (p : UInt64) : Bool := 10000000 <= p && p < 1000000000

@[inline] def retains (price unit selection : UInt64) : Bool :=
  selection != 0 && unit <= selection && selection - unit <= 4 && eligible (price * pow10 (selection - unit))

/-- Smallest `k` with `price * 10^k >= 30,000,000`, for a price of the band. -/
@[inline] def chosenStep (price : UInt64) : UInt64 :=
  if price >= 30000000 then 0 else if price >= 3000000 then 1 else if price >= 300000 then 2
  else if price >= 30000 then 3 else 4

@[inline] def choose (price unit : UInt64) : UInt64 :=
  if unit + chosenStep price <= 146 then unit + chosenStep price
  else if eligible (price * pow10 (146 - unit)) then 146 else 0

@[inline] def selectUnit (price unit selection : UInt64) : UInt64 :=
  if retains price unit selection then selection else choose price unit

/-! ### Publication (8.3) -/

@[inline] def publishable (price d : UInt64) : Bool := d <= 8 && price <= 1000000000000 / pow10 d

end PerpUpG0003.Feed
