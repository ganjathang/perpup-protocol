-- SPDX-License-Identifier: Apache-2.0
-- SPDX-FileCopyrightText: 2026 The PerpUp Authors
import PerpUpG0004.PriceFields
import PerpUpG0004.PriceSources

/-!
# What an accepted `Init` was, and what the new account holds

The instruction data, the new account, the source and its mints, the parameters that passed the check, and the words of
the new account.
-/
set_option autoImplicit false

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.TypedRecord
open LeanSVM.Verify.DslLifecycle (applyWordsBytes)

namespace PerpUpG0004.PriceInit
open PerpUpG0004.Price PerpUpG0004.PriceRuns PerpUpG0004.PriceStep PerpUpG0004.PriceSources PerpUpG0004.PriceFields

/-! ### The data and the source -/

/-- The data of `Init` and `InitHop`: 24 bytes, of which bytes 4 to 7 are zero. `unit` is byte 1, `venue` byte 2 and
`hopVenue` byte 3, and `params` are the two words behind, within the bounds that `paramsFit` names. -/
structure Asked (ix : ByteArray) (unit venue hopVenue : UInt64) (params : Params) : Prop where
  size : UInt64.ofNat ix.size = 24
  rest : byteArrayReadU64 ix 0 >>> 32 = 0
  unit_is : unit = (byteArrayReadU64 ix 0 >>> 8) &&& 0xFF
  venue_is : venue = (byteArrayReadU64 ix 0 >>> 16) &&& 0xFF
  hopVenue_is : hopVenue = (byteArrayReadU64 ix 0 >>> 24) &&& 0xFF
  timing : params.timing = byteArrayReadU64 ix 8
  counts : params.counts = byteArrayReadU64 ix 16
  fit : paramsFit params = true

theorem initData_ok {n : Nat} {x : Inputs (Fin n)} {head : Head} {params : Params}
    (h : (initData (n := n)).eval x = .ok (head, params)) : Asked x.ix head.unit head.venue head.hopVenue params := by
  unfold initData at h
  query_ok [Query.arg] at h
  obtain ⟨size, rest, fit, same⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
  exact ⟨size, rest, rfl, rfl, rfl, rfl, rfl, fit⟩

/-- Where the data of a pool of a venue names its two mints and their decimals: "coin" and "pc" of an AMM v4 pool,
tokens 0 and 1 of a CPMM pool. -/
def firstMint (venue : UInt64) (pool : ByteArray) : Pubkey :=
  byteArrayReadPubkey pool (if venue = Venue.raydiumCpmm then 168 else 400)
def secondMint (venue : UInt64) (pool : ByteArray) : Pubkey :=
  byteArrayReadPubkey pool (if venue = Venue.raydiumCpmm then 200 else 432)
def firstDec (venue : UInt64) (pool : ByteArray) : UInt64 :=
  if venue = Venue.raydiumCpmm then (byteArrayRead pool 331).toUInt64 else byteArrayReadU64 pool 32
def secondDec (venue : UInt64) (pool : ByteArray) : UInt64 :=
  if venue = Venue.raydiumCpmm then (byteArrayRead pool 332).toUInt64 else byteArrayReadU64 pool 40

/-- The two mints `c0` and `c1` of a pool, with the decimals `d0` and `d1`, are `base` and `quote`. `flag` is 1 if `base`
is the second, and 0 if it is the first. -/
def Pair (c0 c1 : Pubkey) (d0 d1 : UInt64) (base quote : Pubkey) (flag dec quoteDec : UInt64) : Prop :=
  (flag = 0 ∧ c0 = base ∧ c1 = quote ∧ d0 = dec ∧ d1 = quoteDec) ∨
  (flag = 1 ∧ c1 = base ∧ c0 = quote ∧ d1 = dec ∧ d0 = quoteDec)

/-- The pool data of a venue names `base` and `quote` as its two mints, with their decimals. `flag` is 1 if `base` is on
the pc side, and 0 if it is on the coin side. -/
def Sides (venue : UInt64) (pool : ByteArray) (base quote : Pubkey) (flag dec quoteDec : UInt64) : Prop :=
  Pair (firstMint venue pool) (secondMint venue pool) (firstDec venue pool) (secondDec venue pool) base quote flag dec
    quoteDec

theorem sides {c0 c1 base quote : Pubkey} {d0 d1 quoteDec : UInt64}
    (pair : base = c0 ∧ c1 = quote ∨ base = c1 ∧ c0 = quote)
    (other : pick (decide (base = c1)) d0 d1 = quoteDec) :
    Pair c0 c1 d0 d1 base quote (pick (decide (base = c1)) 1 0) (pick (decide (base = c1)) d1 d0) quoteDec := by
  by_cases pc : base = c1
  · rw [decide_eq_true pc] at other ⊢
    refine .inr ⟨rfl, pc.symm, ?_, rfl, other⟩
    rcases pair with ⟨coin, quote_⟩ | ⟨_, quote_⟩
    · rw [← coin, pc, quote_]
    · exact quote_
  · rw [decide_eq_false pc] at other ⊢
    rcases pair with ⟨coin, quote_⟩ | ⟨pc', _⟩
    · exact .inl ⟨rfl, coin.symm, quote_, rfl, other⟩
    · exact absurd pc' pc

/-- The places that the program picks by the venue are those of `firstMint` to `secondDec`. -/
theorem firstMint_picked (venue : UInt64) (pool : ByteArray) :
    byteArrayReadPubkey pool (pick (venue == Venue.raydiumCpmm) Cpmm.mint0 Pool.coinMint).toNat =
      firstMint venue pool := by
  unfold firstMint
  by_cases is : venue = Venue.raydiumCpmm
  · rw [show (venue == Venue.raydiumCpmm) = true from beq_iff_eq.mpr is, ite_eq_left is]
    rfl
  · rw [show (venue == Venue.raydiumCpmm) = false from beq_eq_false_iff_ne.mpr is, ite_eq_right is]
    rfl

theorem secondMint_picked (venue : UInt64) (pool : ByteArray) :
    byteArrayReadPubkey pool (pick (venue == Venue.raydiumCpmm) Cpmm.mint1 Pool.pcMint).toNat =
      secondMint venue pool := by
  unfold secondMint
  by_cases is : venue = Venue.raydiumCpmm
  · rw [show (venue == Venue.raydiumCpmm) = true from beq_iff_eq.mpr is, ite_eq_left is]
    rfl
  · rw [show (venue == Venue.raydiumCpmm) = false from beq_eq_false_iff_ne.mpr is, ite_eq_right is]
    rfl

theorem decimalsOf_ok {n l : Nat} {x : Inputs (Fin n)} {venue : UInt64} {pool : Fin n} {d : UInt64 × UInt64}
    (h : (decimalsOf (l := l) (venue == Venue.raydiumCpmm) pool).eval x = .ok d) :
    d = (firstDec venue (x.acct pool).data, secondDec venue (x.acct pool).data) := by
  unfold decimalsOf at h
  query_ok [] at h
  rw [← h]
  unfold firstDec secondDec
  by_cases is : venue = Venue.raydiumCpmm
  · rw [show (venue == Venue.raydiumCpmm) = true from beq_iff_eq.mpr is, ite_eq_left is, ite_eq_left is]
    rfl
  · rw [show (venue == Venue.raydiumCpmm) = false from beq_eq_false_iff_ne.mpr is, ite_eq_right is, ite_eq_right is]
    rfl

/-- The base mint at `Init`: of SPL Token and 82 bytes, or, beside a CPMM pool, of Token-2022. -/
def BaseMint {n : Nat} (x : Inputs (Fin n)) (venue : UInt64) (mint : Fin n) : Prop :=
  (x.acct mint).owner = Ids.TOKEN ∧ UInt64.ofNat (x.acct mint).data.size = 82 ∨
  venue = Venue.raydiumCpmm ∧ (x.acct mint).owner = Ids.TOKEN_2022 ∧ Shaped x mint 82 1

/-- A base mint beside a CPMM pool is of the token program that the pool names for its side. -/
def OfSide {n : Nat} (x : Inputs (Fin n)) (venue : UInt64) (pool mint : Fin n) : Prop :=
  venue = Venue.raydiumCpmm → (x.acct mint).owner = byteArrayReadPubkey (x.acct pool).data
    (if x.key mint = byteArrayReadPubkey (x.acct pool).data 200 then 264 else 232)

/-! ### The extensions of a base mint -/

/-- The types of the entries of a Token-2022 mint from byte `pos` on, at most `fuel` of them. An entry is a `u16` type, a
`u16` length and that many bytes; fewer than 4 bytes or type 0 end them. -/
def mintEntries (d : ByteArray) : Nat → UInt64 → List UInt64
  | 0, _ => []
  | fuel + 1, pos =>
    let head : UInt64 := (byteArrayReadU32 d pos.toNat).toUInt64
    if pos ≤ d.size.toUInt64 - 4 ∧ head &&& 0xFFFF ≠ 0 then
      (head &&& 0xFFFF) :: mintEntries d fuel (pos + (4 : UInt64) + (head >>> (16 : UInt64)))
    else []

/-- What a step of the program's walk gives. -/
def stepOf (d : ByteArray) (pos : UInt64) : UInt64 :=
  let head : UInt64 := (byteArrayReadU32 d pos.toNat).toUInt64
  if pos ≤ d.size.toUInt64 - 4 ∧ head &&& 0xFFFF ≠ 0 then
    if head &&& 0xFFFF = 12 then PASSED else pos + (4 : UInt64) + (head >>> (16 : UInt64))
  else pos

def stepsOf (d : ByteArray) : Nat → UInt64 → UInt64
  | 0, pos => pos
  | k + 1, pos => stepsOf d k (stepOf d pos)

theorem stepsOf_passed (d : ByteArray) (past : ¬ PASSED ≤ d.size.toUInt64 - 4) (k : Nat) :
    stepsOf d k PASSED = PASSED := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have : stepOf d PASSED = PASSED := by simp only [stepOf, past, false_and, ite_false]
    rw [stepsOf, this, ih]

/-- A walk that ends at a place which one more step does not leave has passed every entry, at most `k`, none of them a
`PermanentDelegate`. -/
theorem walk_complete (d : ByteArray) (past : ¬ PASSED ≤ d.size.toUInt64 - 4) (k : Nat) (pos : UInt64)
    (alive : stepsOf d k pos ≠ PASSED) (still : stepOf d (stepsOf d k pos) = stepsOf d k pos) (fuel : Nat) :
    12 ∉ mintEntries d fuel pos ∧ (mintEntries d fuel pos).length ≤ k := by
  induction k generalizing pos fuel with
  | zero =>
    simp only [stepsOf] at alive still
    cases fuel with
    | zero => simp [mintEntries]
    | succ fuel =>
      simp only [mintEntries]
      split
      · rename_i live
        exfalso
        simp only [stepOf, ite_eq_left live] at still
        split at still
        · exact alive still.symm
        · have len : ((byteArrayReadU32 d pos.toNat).toUInt64 >>> 16).toNat < 2 ^ 48 := by
            rw [UInt64.toNat_shiftRight]
            have := (byteArrayReadU32 d pos.toNat).toNat_lt
            simp [Nat.shiftRight_eq_div_pow]
            omega
          have := congrArg UInt64.toNat still
          simp only [UInt64.toNat_add, UInt64.reduceToNat] at this
          have := pos.toNat_lt
          omega
      · simp
  | succ k ih =>
    cases fuel with
    | zero => simp [mintEntries]
    | succ fuel =>
      simp only [mintEntries]
      split
      · rename_i live
        rw [stepsOf] at alive still
        by_cases delegate : (byteArrayReadU32 d pos.toNat).toUInt64 &&& 0xFFFF = 12
        · have : stepOf d pos = PASSED := by rw [stepOf]; simp only [ite_eq_left live, ite_eq_left delegate]
          exact absurd (by rw [this, stepsOf_passed d past]) alive
        · have next : stepOf d pos = pos + (4 : UInt64) + ((byteArrayReadU32 d pos.toNat).toUInt64 >>> (16 : UInt64)) := by
            rw [stepOf]; simp only [ite_eq_left live, ite_eq_right delegate]
          rw [next] at alive still
          obtain ⟨absent, short⟩ := ih _ alive still fuel
          refine ⟨?_, by simpa using short⟩
          simp only [List.mem_cons, not_or]
          exact ⟨fun h => delegate h.symm, absent⟩
      · simp

theorem walkStep_ok {n l : Nat} {x : Inputs (Fin n)} {mint : Fin n} {pos r : UInt64}
    (h : (walkStep (l := l) mint (x.acct mint).data.size.toUInt64 pos).eval x = .ok r) :
    r = stepOf (x.acct mint).data pos := by
  unfold walkStep at h
  query_ok [Query.tag, pick] at h
  change Except.ok _ = Except.ok r at h
  obtain rfl := Except.ok.inj h
  unfold stepOf
  by_cases fits : pos ≤ (x.acct mint).data.size.toUInt64 - 4 <;>
    simp [fits, Ext.permanentDelegate] <;> split <;> simp_all

theorem walk4_ok {n l : Nat} {x : Inputs (Fin n)} {mint : Fin n} {pos r : UInt64}
    (h : (walk4 (l := l) mint (x.acct mint).data.size.toUInt64 pos).eval x = .ok r) :
    r = stepsOf (x.acct mint).data 4 pos := by
  unfold walk4 at h
  query_ok [Query.size] at h
  obtain ⟨a, ha, b, hb, c, hc, hr⟩ := h
  rw [walkStep_ok hr, walkStep_ok hc, walkStep_ok hb, walkStep_ok ha]
  rfl

/-- No entry of the mint is a `PermanentDelegate`, and it has at most 8. -/
def NoDelegate (d : ByteArray) : Prop := ∀ fuel, 12 ∉ mintEntries d fuel 166 ∧ (mintEntries d fuel 166).length ≤ 8

/-- **No permanent delegate** behind an accepted walk. -/
theorem checkNoDelegate_ok {n l : Nat} {x : Inputs (Fin n)} {mint : Fin n} {u : Unit}
    (h : (checkNoDelegate (l := l) mint).eval x = .ok u)
    (past : ¬ PASSED ≤ (x.acct mint).data.size.toUInt64 - 4) : NoDelegate (x.acct mint).data := by
  intro fuel
  unfold checkNoDelegate at h
  query_ok [Query.size] at h
  obtain ⟨v, hv, w, hw, more, hmore, ok⟩ := h
  have first := walk4_ok hv
  have second := walk4_ok hw
  have last := walkStep_ok hmore
  have eight : w = stepsOf (x.acct mint).data 8 166 := by rw [second, first]; rfl
  have checked : w ≠ PASSED ∧ more = w := by simpa using ok
  refine walk_complete _ past 8 166 ?_ ?_ fuel
  · rw [← eight]; exact checked.1
  · rw [← eight, ← last]; exact checked.2

theorem checkBaseMint_ok {n l : Nat} {x : Inputs (Fin n)} {venue : UInt64} {mint : Fin n} {u : Unit}
    (h : (checkBaseMint (l := l) (venue == Venue.raydiumCpmm) mint).eval x = .ok u) :
    BaseMint x venue mint ∧ byteArrayRead (x.acct mint).data 45 = 1 ∧ NoDelegate (x.acct mint).data := by
  unfold checkBaseMint at h
  query_ok [keyEqConst, checkShape, Query.size] at h
  obtain ⟨which, shape, state, walked⟩ := h
  have past : ¬ PASSED ≤ (x.acct mint).data.size.toUInt64 - 4 := by
    intro le
    change PASSED ≤ UInt64.ofNat (x.acct mint).data.size - 4 at le
    have three : UInt64.ofNat (x.acct mint).data.size = 3 := by
      generalize UInt64.ofNat (x.acct mint).data.size = size at le
      have top : size - 4 = PASSED := UInt64.le_antisymm (UInt64.le_iff_toNat_le.mpr (by
        have := (size - 4).toNat_lt
        have : PASSED.toNat = 18446744073709551615 := by decide
        omega)) le
      have := congrArg (· + 4) top
      rw [show (3 : UInt64) = PASSED + 4 by decide]
      simpa using this
    simp only [three] at shape
    rcases shape with size | longer
    · exact absurd size (by decide)
    · exact absurd longer.1.2 (by decide)
  refine ⟨?_, state, checkNoDelegate_ok walked past⟩
  rcases which with classic | ⟨cpmm, new⟩
  · refine .inl ⟨classic, shape.elim id fun longer => absurd (classic.symm.trans longer.1.1) (by decide)⟩
  · exact .inr ⟨by simpa using cpmm, new, shape.imp id fun longer =>
      ⟨longer.1.1, longer.1.2, by simpa [pick, longer.1.2, Ext.typeAt] using longer.2⟩⟩

/-- What the accounts of `Init` are: a pool of the venue that the data names, with
its own vaults and LP mint, whose two mints are the base mint, account `mint`, and `quote`. `b` names them and holds the
parameters. -/
structure FirstPool {n : Nat} (x : Inputs (Fin (n + 7))) (baseMint : Fin (n + 7)) (time : UInt64) (quote : Pubkey)
    (quoteDec flag : UInt64) (b : Bound) (p : PoolSeen) : Prop where
  asked : Asked x.ix b.unitByte b.venue b.hopVenue b.params
  pool : LegIs x b.venue 1 2 3 4 time p
  poolA : b.poolA = x.key 1
  mint : b.mint = x.key baseMint
  mintProgram : BaseMint x b.venue baseMint
  mintState : byteArrayRead (x.acct baseMint).data 45 = 1
  noDelegate : NoDelegate (x.acct baseMint).data
  ofSide : OfSide x b.venue 1 baseMint
  sides : Sides b.venue (x.acct 1).data (x.key baseMint) quote flag b.dec quoteDec
  decimals : (byteArrayRead (x.acct baseMint).data 44).toUInt64 = b.dec
  exponent : exponentFits b.dec (biasedWord b.unitByte) = true

theorem readInit_ok {x : Inputs (Fin 7)} {b : Bound} {p : PoolSeen} {time : UInt64}
    (h : (readInit time).eval x = .ok (b, p)) :
    FirstPool (n := 0) x 6 time Ids.USDC 6 b.flags b p ∧ b.kind = 0 ∧ b.poolB = ⟨0, 0, 0, 0⟩ ∧ b.hopVenue = 0 := by
  unfold readInit at h
  rw [Query.query_bind] at h
  obtain ⟨⟨head, params⟩, data, h⟩ := h
  query_ok [keyEqConst, pubkeyFieldEqConst, readKey] at h
  obtain ⟨one, q, pool, pair, baseMint, owned, d, decs, other, dec, fits, same⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
  obtain ⟨program, state, free⟩ := checkBaseMint_ok baseMint
  obtain rfl := decimalsOf_ok decs
  simp only [firstMint_picked, secondMint_picked] at pair other dec fits ⊢
  have asked := initData_ok data
  rw [one] at asked
  have ofSide : OfSide x head.venue 1 6 := by
    intro is
    rcases owned with other | same
    · simp [is] at other
    · simp only [is, pick, BEq.rfl, ite_true] at same
      by_cases pc : x.key 6 = byteArrayReadPubkey (x.acct 1).data 200
      · rw [ite_eq_left pc]; simpa [pc, Cpmm.mint1, Cpmm.program1] using same
      · rw [ite_eq_right pc]; simpa [pc, Cpmm.mint1, Cpmm.program0] using same
  refine ⟨⟨asked, readVenue_ok pool, by trivial, by trivial, program, state, free, ofSide, ?_, dec, fits⟩, by trivial, by trivial, by trivial⟩
  exact sides pair other

theorem flag_up (c : Bool) : pick c 2 0 = pick c 1 0 <<< 1 := by
  cases c
  all_goals rfl

theorem readInitHop_ok {x : Inputs (Fin 11)} {b : Bound} {p q : PoolSeen} {time : UInt64}
    (h : (readInitHop time).eval x = .ok (b, p, q)) :
    ∃ first hop, FirstPool (n := 4) x 10 time Ids.WSOL 9 first b p ∧ LegIs x b.hopVenue 5 6 7 8 time q ∧
      Sides b.hopVenue (x.acct 5).data Ids.WSOL Ids.USDC hop 9 6 ∧ b.flags = first ||| (hop <<< 1) ∧ b.kind = 1 ∧
      b.poolB = x.key 5 ∧ x.key 10 ≠ Ids.USDC ∧ x.key 10 ≠ Ids.WSOL := by
  unfold readInitHop at h
  rw [Query.query_bind] at h
  obtain ⟨⟨head, params⟩, data, h⟩ := h
  query_ok [keyEqConst, pubkeyFieldEqConst, readKey] at h
  obtain ⟨p', pool, q', hopPool, pair, ⟨notUsdc, notSol⟩, hopPair, baseMint, owned, d, decs, other, e, hopDecs,
    ⟨hopDec, hopOther⟩, dec, fits, same⟩ := h
  obtain ⟨rfl, both⟩ := Prod.mk.inj same
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj both
  obtain ⟨program, state, free⟩ := checkBaseMint_ok baseMint
  obtain rfl := decimalsOf_ok decs
  obtain rfl := decimalsOf_ok hopDecs
  simp only [firstMint_picked, secondMint_picked] at pair hopPair other hopDec hopOther dec fits ⊢
  have turn (k : Pubkey) : decide (Ids.WSOL = k) = decide (k = Ids.WSOL) := decide_eq_decide.mpr eq_comm
  have hop := sides (base := Ids.WSOL) (quote := Ids.USDC) (quoteDec := 6)
    (d0 := firstDec head.hopVenue (x.acct 5).data) (d1 := secondDec head.hopVenue (x.acct 5).data)
    (hopPair.imp (fun h => ⟨h.1.symm, h.2⟩) (fun h => ⟨h.1.symm, h.2⟩)) (turn _ ▸ hopOther)
  rw [turn, show pick (decide (secondMint head.hopVenue (x.acct 5).data = Ids.WSOL))
    (secondDec head.hopVenue (x.acct 5).data) (firstDec head.hopVenue (x.acct 5).data) = 9 from hopDec] at hop
  have ofSide : OfSide x head.venue 1 10 := by
    intro is
    rcases owned with other | same
    · simp [is] at other
    · simp only [is, pick, BEq.rfl, ite_true] at same
      by_cases pc : x.key 10 = byteArrayReadPubkey (x.acct 1).data 200
      · rw [ite_eq_left pc]; simpa [pc, Cpmm.mint1, Cpmm.program1] using same
      · rw [ite_eq_right pc]; simpa [pc, Cpmm.mint1, Cpmm.program0] using same
  refine ⟨_, _, ⟨initData_ok data, readVenue_ok pool, by trivial, by trivial, program, state, free, ofSide, sides pair other, dec, fits⟩,
    readVenue_ok hopPool, hop, ?_, by trivial, by trivial, by simpa using notUsdc, by simpa using notSol⟩
  · exact congrArg (_ ||| ·) (flag_up _)

/-- What an accepted `InitPyth` read: 56 bytes of data; an account of the Pyth receiver, fully verified; and one of the
two pairs of mint, account and feed that are compiled in. -/
structure PythAsked (x : Inputs (Fin 2)) (b : PythBound) : Prop where
  size : UInt64.ofNat x.ix.size = 56
  rest : byteArrayReadU64 x.ix 0 >>> 16 = 0
  unit_is : b.unitByte = (byteArrayReadU64 x.ix 0 >>> 8) &&& 0xFF
  unit_fits : unitFits (biasedWord b.unitByte) = true
  mint_is : b.mint = byteArrayReadPubkey x.ix 8
  age_is : b.maxAge = byteArrayReadU64 x.ix 40
  age_fits : 1 ≤ b.maxAge ∧ b.maxAge ≤ 86400
  limit_is : b.confLimit = byteArrayReadU64 x.ix 48
  limit_fits : b.confLimit ≤ 10000
  owner : (x.acct 1).owner = Ids.PYTH_RECEIVER
  update : byteArrayReadU64 (x.acct 1).data 0 = priceDiscriminator
  level : byteArrayRead (x.acct 1).data 40 = 1
  account_is : b.account = x.key 1
  feed_is : b.feed = byteArrayReadPubkey (x.acct 1).data 41
  source : b.mint = Ids.WSOL ∧ b.account = Ids.SOL_ACCOUNT ∧ b.feed = Ids.SOL_FEED ∨
    b.mint = Ids.JUP ∧ b.account = Ids.JUP_ACCOUNT ∧ b.feed = Ids.JUP_FEED

theorem readInitPyth_ok {x : Inputs (Fin 2)} {b : PythBound} (h : readInitPyth.eval x = .ok b) : PythAsked x b := by
  unfold readInitPyth readInitPyth.readFeed at h
  query_ok [Query.arg, argPubkey, keyEqConst, readKey] at h
  obtain ⟨size, rest, ⟨⟨⟨unit, least_⟩, most⟩, limit⟩, owner, update, level, source, rfl⟩ := h
  exact ⟨size, rest, rfl, unit, rfl, rfl, ⟨least_, most⟩, rfl, limit, owner, update, level, rfl, rfl,
    source.imp (fun h => ⟨h.1.1, h.1.2, h.2⟩) (fun h => ⟨h.1.1, h.1.2, h.2⟩)⟩

/-! ### What the words leave in the data -/

theorem cut (fs : Contract.Words) (i : Nat) (w : UInt64 × UInt64) (here : (fs.drop i).head? = some w) :
    fs = fs.take i ++ w :: fs.drop (i + 1) := by
  conv => lhs; rw [← List.take_append_drop i fs]
  congr 1
  cases h : fs.drop i with
  | nil => rw [h] at here; exact nomatch here
  | cons w rest =>
    rw [h] at here
    obtain rfl := Option.some.inj here
    rw [← List.drop_drop, h]
    rfl

/-- The word at place `i` of the list is what a reader finds at its offset, if no later word covers it. -/
theorem word_at (a : ByteArray) (fs : Contract.Words) (i : Nat) (o : Nat) (v : UInt64)
    (here : (fs.drop i).head? = some (UInt64.ofNat o, v)) (small : o + 8 ≤ a.size) (low : o < 2 ^ 64)
    (apart : ((fs.drop (i + 1)).all fun w => decide (w.1.toNat + 8 ≤ o ∨ o + 8 ≤ w.1.toNat)) = true) :
    byteArrayReadU64 (applyWordsBytes a fs) o = v := by
  have at_ : (UInt64.ofNat o).toNat = o := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt low]
  rw [cut fs i _ here, DslLifecycle.applyWordsBytes_append, applyWordsBytes_cons,
    read64_miss _ _ _ fun w member => of_decide_eq_true (List.all_eq_true.mp apart w member), at_,
    read64_in _ _ _ (by rw [DslLifecycle.applyWordsBytes_size]; exact small)]

/-- What stands in a place that no word covers is what stood there. -/
theorem word_kept (a : ByteArray) (fs : Contract.Words) (o : Nat)
    (apart : (fs.all fun w => decide (w.1.toNat + 8 ≤ o ∨ o + 8 ≤ w.1.toNat)) = true) :
    byteArrayReadU64 (applyWordsBytes a fs) o = byteArrayReadU64 a o :=
  read64_miss _ _ _ fun w member => of_decide_eq_true (List.all_eq_true.mp apart w member)

/-- The publish time behind the exponent: its low half is the zero half of the exponent's word. -/
theorem time_after (a : ByteArray) (fs : Contract.Words) (i : Nat)
    (here : (fs.drop i).head? = some (89, 0xfffffffa)) (size : 97 ≤ a.size)
    (apart : ((fs.drop (i + 1)).all fun w => decide (w.1.toNat + 8 ≤ 93 ∨ 97 ≤ w.1.toNat)) = true)
    (high : (fs.all fun w => decide (w.1.toNat + 8 ≤ 97 ∨ 101 ≤ w.1.toNat)) = true) :
    byteArrayReadU64 (applyWordsBytes a fs) 93 = (byteArrayReadU32 a 97).toUInt64 <<< 32 := by
  have low : byteArrayReadU32 (applyWordsBytes a fs) 93 = 0 := by
    rw [cut fs i _ here, DslLifecycle.applyWordsBytes_append, applyWordsBytes_cons,
      read32_miss _ _ _ fun w member => of_decide_eq_true (List.all_eq_true.mp apart w member),
      read32_in _ _ _ _ ⟨by decide, by decide, by rw [DslLifecycle.applyWordsBytes_size]; exact size⟩]
    decide
  have top : byteArrayReadU32 (applyWordsBytes a fs) 97 = byteArrayReadU32 a 97 :=
    read32_miss _ _ _ fun w member => of_decide_eq_true (List.all_eq_true.mp high w member)
  unfold byteArrayReadU64
  rw [low, top]
  exact UInt64.zero_or

/-- The words of a new pool account, one by one. -/
theorem init_words (slot time : UInt64) (b : Bound) : (initWrites slot time b).words =
    ([(0, priceDiscriminator), (8, b.kind ||| (b.flags <<< 8) ||| (b.dec <<< 16)), (16, b.look.spot),
      (24, b.look.spot), (32, slot), (224, slot <<< 16), (40, 1), (41, b.mint.w0), (49, b.mint.w1), (57, b.mint.w2), (65, b.mint.w3),
      (89, 0xfffffffa), (101, time), (109, b.params.timing), (117, b.params.counts),
      (136, b.poolA.w0), (144, b.poolA.w1), (152, b.poolA.w2), (160, b.poolA.w3),
      (168, b.poolB.w0), (176, b.poolB.w1), (184, b.poolB.w2), (192, b.poolB.w3),
      (232, withVenues b.unitByte b.venue b.hopVenue), (256, b.look.reserve), (264, b.look.hopReserve), (272, b.look.burnedBps),
      (288, 3), (216, b.look.spot)] : Contract.Words) := rfl

/-- The words of a new pool account as a look reads them. `price` to `signedSlot`, `gap`, `span`, `calm` and `settled`
are not written, but for the low half of `publishTime`, which the exponent's word clears: they are what the new account
held, which is zero (`PriceBound.lean`). -/
theorem state_after_init (a : ByteArray) (size : a.size = 304) (slot time : UInt64) (b : Bound) :
    stateOf (applyWordsBytes a (initWrites slot time b).words) =
      { stateOf a with
        state := b.kind ||| (b.flags <<< 8) ||| (b.dec <<< 16)
        mark := b.look.spot, pending := b.look.spot, pendingSlot := slot, pendingTime := time
        timing := b.params.timing, counts := b.params.counts, unitWord := withVenues b.unitByte b.venue b.hopVenue
        publishTime := (byteArrayReadU32 a 97).toUInt64 <<< 32 } := by
  rw [init_words]
  unfold stateOf
  rw [State.mk.injEq]
  exact ⟨word_at a _ 1 8 _ rfl (by omega) (by decide) rfl,
    word_at a _ 2 16 _ rfl (by omega) (by decide) rfl,
    word_at a _ 3 24 _ rfl (by omega) (by decide) rfl,
    word_at a _ 4 32 _ rfl (by omega) (by decide) rfl,
    word_at a _ 12 101 _ rfl (by omega) (by decide) rfl,
    word_at a _ 13 109 _ rfl (by omega) (by decide) rfl,
    word_at a _ 14 117 _ rfl (by omega) (by decide) rfl,
    word_at a _ 23 232 _ rfl (by omega) (by decide) rfl,
    word_kept a _ 73 rfl,
    word_kept a _ 81 rfl,
    time_after a _ 11 rfl (by omega) rfl rfl,
    word_kept a _ 125 rfl,
    word_kept a _ 200 rfl,
    word_kept a _ 208 rfl,
    word_kept a _ 240 rfl,
    word_kept a _ 248 rfl,
    word_kept a _ 280 rfl,
    word_kept a _ 296 rfl⟩

end PerpUpG0004.PriceInit
