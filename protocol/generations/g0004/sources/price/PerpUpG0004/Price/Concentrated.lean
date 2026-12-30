-- SPDX-License-Identifier: Apache-2.0
-- SPDX-FileCopyrightText: 2026 The PerpUp Authors
import LeanSVM
import LeanSVM.Verify.DslArithU128
import PerpUpG0004.Price.Layout
import PerpUpG0004.Price.Math

/-!
# The price of a pool with concentrated liquidity

Such a pool stores its price, not two reserves: Orca Whirlpool, Raydium CLMM and Meteora DAMM v2 the square root, Meteora
DLMM the active bin's price itself, each as a `u128` with 64 binary places. The price is the raw amount of the second
token for one raw unit of the first.

Both functions give it as a ratio of two words, which stand where the two reserves of another pool do: `first` for the
first token's side, `second` for the second's. **They are no amounts.** Only their ratio means something, so a reserve
figure must not come from them.

One of the two numbers is a power of two. The other has 52 to 54 significant bits and is rounded down: `second` where
the price is at least 1, `first` below. The error is below `2^-51` of the price on the whole range.

The sides are kept below `2^54` for a price from `2^-52` to `2^52`: `lookHop` multiplies a side by the hop's price, and
that product has to fit a word.
-/
set_option autoImplicit false

namespace PerpUpG0004.Price.Concentrated

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query

/-- The price is `second / first`. -/
structure Ratio where
  (first second : UInt64)

/-- The zero bits above the highest one of a word that is not 0. -/
@[noinline] def lead (x : UInt64) : UInt64 :=
  let a : UInt64 := if x < 0x100000000 then 32 else 0
  let x := x <<< a
  let b : UInt64 := if x < 0x1000000000000 then 16 else 0
  let x := x <<< b
  let c : UInt64 := if x < 0x100000000000000 then 8 else 0
  let x := x <<< c
  let d : UInt64 := if x < 0x1000000000000000 then 4 else 0
  let x := x <<< d
  let e : UInt64 := if x < 0x4000000000000000 then 2 else 0
  let x := x <<< e
  let f : UInt64 := if x < 0x8000000000000000 then 1 else 0
  a + b + c + d + e + f

/-- The 64 bits of `top * 2^64 + low` from its highest one on, `z` being `lead top`. The second shift is split, since one
    by 64 does nothing. -/
@[inline] def leading (top low z : UInt64) : UInt64 := (top <<< z) ||| ((low >>> 1) >>> (63 - z))

/-- The bits that a side gives up for room above it. -/
abbrev ROOM : UInt64 := 10

/-- The side that is no power of two: `m` itself, and for a price below 1 the inverse `2^126 / m`, rounded down, less what
    a mantissa `m` that was rounded down can make too much of it. `2^63 - 1` keeps the quotient within a word for
    `m = 2^62`. One division for both, since the compiler takes no branch here. -/
@[inline] def side (m : UInt64) (below : Bool) : Query.Scalar UInt64 := do
  let q ← Query.Scalar.mulDiv (pick below 0x8000000000000000 m) (pick below 0x7FFFFFFFFFFFFFFF 1) (pick below m 1)
  return q - pick below 13 0

/-- The ratio `m / 2^e`, for `m` from `2^62` and `e` up to 126. -/
@[inline] def ratioOf (m e : UInt64) : Query.Scalar Ratio := do
  let below := e >= 64
  let x := pick below (126 - e) e
  let cut := pick (x < ROOM) x ROOM
  let power := (1 : UInt64) <<< (x - cut)
  let whole ← side m below
  let other := whole >>> cut
  return ⟨pick below other power, pick below power other⟩

/-- **From a square-root price** `hi * 2^64 + lo`, 64 binary places. Refused outside `2^32` to `2^96 - 1`, which holds the
    range of all three exchanges, 4,295,048,016 to 79,226,673,521,066,979,257,578,248,091. -/
@[inline] def ratioOfRoot (hi lo : UInt64) : Query.Scalar Ratio := do
  let big := hi > 0
  Query.Scalar.require (both (pick big hi 0 < 0x100000000) (pick big 0x100000000 lo >= 0x100000000)) errPrice
  let top := pick big hi lo
  let z := lead top
  let s := leading top (pick big lo 0) z
  let m ← Query.Scalar.mulHi s s
  ratioOf m (pick big (z + z - 64) (z + z + 64))

/-- **From a bin's price** `hi * 2^64 + lo`, 64 binary places. Every value is served but 0, which is no price, and 1,
    whose inverse `2^64` is no word. -/
@[inline] def ratioOfBin (hi lo : UInt64) : Query.Scalar Ratio := do
  let big := hi > 0
  Query.Scalar.require (pick big 2 lo >= 2) errPrice
  let top := pick big hi lo
  let z := lead top
  ratioOf (leading top (pick big lo 0) z) (pick big z (z + 64))

/-! ### The depth at the current price -/

/-- A value of 128 bits that is not 0, as `m * 2^e`: `m` from `2^63`, rounded down, and `e` a two's complement. -/
structure Scaled where
  (m e : UInt64)

@[inline] def scaled (hi lo : UInt64) : Scaled :=
  let big := hi > 0
  let top := pick big hi lo
  let z := lead top
  ⟨leading top (pick big lo 0) z, pick big 64 0 - z⟩

/-- `m * 2^e` as a word: rounded down, and the largest word where it is none. -/
@[inline] def word (m e : UInt64) : UInt64 :=
  let down := 0 - e
  let small := pick (down < 64) (m >>> down) 0
  let large := pick (e < 64) (pick ((m >>> (63 - e)) >>> 1 == 0) (m <<< e) 0xFFFFFFFFFFFFFFFF) 0xFFFFFFFFFFFFFFFF
  pick (e >= 0x8000000000000000) small large

/-- The quote that the price would move through from here if the active liquidity `l` reached on: of the first token
`l / root`, of the second `l * root`, the root with 64 binary places. Both are rounded down. -/
structure Depth where
  (first second : UInt64)

@[inline] def depthOf (l root : Scaled) : Query.Scalar Depth := do
  let second ← Query.Scalar.mulHi l.m root.m
  -- the root's mantissa rounded up, so that the quotient is not above the exact one
  let up := pick (root.m == 0xFFFFFFFFFFFFFFFF) root.m (root.m + 1)
  let first ← Query.Scalar.mulDiv l.m 0x8000000000000000 up
  return ⟨word first (l.e - root.e + 1), word second (l.e + root.e)⟩

end PerpUpG0004.Price.Concentrated
