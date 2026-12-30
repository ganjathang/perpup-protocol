-- SPDX-License-Identifier: Apache-2.0
-- SPDX-FileCopyrightText: 2026 The PerpUp Authors
import LeanSVM.Verify.HistoryStays
import LeanSVM.Verify.EveryOwned
import PerpUpG0004.PriceInit

/-!
# `Init` binds the source, the unit and the parameters for good

`init_binds`, `initHop_binds` and `initPyth_binds`: what the new account names. `names_stay`: it names the same in every
later chain, whatever instructions of whatever programs run between.
-/
set_option autoImplicit false

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.TypedRecord
open LeanSVM.Verify.DslLifecycle (applyWordsBytes)

namespace PerpUpG0004.PriceBound
open PerpUpG0004.Price PerpUpG0004.PriceRuns PerpUpG0004.PriceStep PerpUpG0004.PriceSources PerpUpG0004.PriceFields
open PerpUpG0004.PriceInit

/-- Everything that a price account names: its kind, the sides of its pools, the decimals of the base mint, the unit,
the two words of parameters, the base mint and the two sources. With them stand the discriminator, the verification
level 1, the exponent -6 and the layout version. -/
structure Names (data : ByteArray) (kind flags dec : UInt8) (unit : UInt64) (params : Params)
    (mint sourceA sourceB : Pubkey) : Prop where
  size : data.size = 304
  marker : byteArrayReadU64 data 0 = priceDiscriminator
  kind : byteArrayRead data 8 = kind
  flags : byteArrayRead data 9 = flags
  dec : byteArrayRead data 10 = dec
  level : byteArrayRead data 40 = 1
  mint : byteArrayReadPubkey data 41 = mint
  exponent : byteArrayReadU32 data 89 = 0xfffffffa
  timing : byteArrayReadU64 data 109 = params.timing
  counts : byteArrayReadU64 data 117 = params.counts
  sourceA : byteArrayReadPubkey data 136 = sourceA
  sourceB : byteArrayReadPubkey data 168 = sourceB
  unit : byteArrayReadU64 data 232 = unit
  layout : byteArrayReadU64 data 288 = 3

theorem read32_same {old new : ByteArray} (o : Nat) (h : ∀ j, o ≤ j → j < o + 4 →
    byteArrayRead new j = byteArrayRead old j) : byteArrayReadU32 new o = byteArrayReadU32 old o := by
  unfold byteArrayReadU32
  rw [h o (by omega) (by omega), h (o + 1) (by omega) (by omega), h (o + 2) (by omega) (by omega),
    h (o + 3) (by omega) (by omega)]

theorem read64_same {old new : ByteArray} (o : Nat) (h : ∀ j, o ≤ j → j < o + 8 →
    byteArrayRead new j = byteArrayRead old j) : byteArrayReadU64 new o = byteArrayReadU64 old o := by
  unfold byteArrayReadU64
  rw [read32_same o fun j lo hi => h j lo (by omega), read32_same (o + 4) fun j lo hi => h j (by omega) (by omega)]

theorem readKey_same {old new : ByteArray} (o : Nat) (h : ∀ j, o ≤ j → j < o + 32 →
    byteArrayRead new j = byteArrayRead old j) : byteArrayReadPubkey new o = byteArrayReadPubkey old o := by
  unfold byteArrayReadPubkey
  rw [read64_same o fun j lo hi => h j lo (by omega), read64_same (o + 8) fun j lo hi => h j (by omega) (by omega),
    read64_same (o + 16) fun j lo hi => h j (by omega) (by omega),
    read64_same (o + 24) fun j lo hi => h j (by omega) (by omega)]

/-- Data with the same bytes in the fixed places names the same. -/
theorem Names.same {old new : ByteArray} {kind flags dec : UInt8} {unit : UInt64} {params : Params}
    {mint sourceA sourceB : Pubkey} (same : SameFixed old new)
    (h : Names old kind flags dec unit params mint sourceA sourceB) :
    Names new kind flags dec unit params mint sourceA sourceB := by
  have at_ (j : Nat) (f : Fixed j) := same.2 j f
  unfold Fixed at at_
  exact ⟨same.1.trans h.size,
    (read64_same 0 fun j _ _ => at_ j (by omega)).trans h.marker,
    (at_ 8 (by omega)).trans h.kind, (at_ 9 (by omega)).trans h.flags, (at_ 10 (by omega)).trans h.dec,
    (at_ 40 (by omega)).trans h.level,
    (readKey_same 41 fun j _ _ => at_ j (by omega)).trans h.mint,
    (read32_same 89 fun j _ _ => at_ j (by omega)).trans h.exponent,
    (read64_same 109 fun j _ _ => at_ j (by omega)).trans h.timing,
    (read64_same 117 fun j _ _ => at_ j (by omega)).trans h.counts,
    (readKey_same 136 fun j _ _ => at_ j (by omega)).trans h.sourceA,
    (readKey_same 168 fun j _ _ => at_ j (by omega)).trans h.sourceB,
    (read64_same 232 fun j _ _ => at_ j (by omega)).trans h.unit,
    (read64_same 288 fun j _ _ => at_ j (by omega)).trans h.layout⟩

/-- The byte `k` of the word at place `i` of the list, if no later word covers it. -/
theorem byte_at (a : ByteArray) (fs : Contract.Words) (i : Nat) (o k : Nat) (v : UInt64) (inside_ : k < 8)
    (here : (fs.drop i).head? = some (UInt64.ofNat o, v)) (small : o + 8 ≤ a.size) (low : o < 2 ^ 64)
    (apart : ((fs.drop (i + 1)).all fun w => decide (w.1.toNat + 8 ≤ o + k ∨ o + k + 1 ≤ w.1.toNat)) = true) :
    byteArrayRead (applyWordsBytes a fs) (o + k) = (v >>> UInt64.ofNat (8 * k)).toUInt8 := by
  have at_ : (UInt64.ofNat o).toNat = o := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt low]
  rw [cut fs i _ here, DslLifecycle.applyWordsBytes_append, applyWordsBytes_cons,
    read8_miss _ _ _ fun w member => of_decide_eq_true (List.all_eq_true.mp apart w member), at_,
    read8_in _ _ _ _ ⟨by omega, by omega, by rw [DslLifecycle.applyWordsBytes_size]; exact small⟩,
    Nat.add_sub_cancel_left]

/-! ### What a new account names -/

theorem head_kind (kind flags dec : UInt64) :
    ((kind ||| (flags <<< 8) ||| (dec <<< 16)) >>> UInt64.ofNat (8 * 0)).toUInt8 = kind.toUInt8 := by
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp

theorem head_flags (kind flags dec : UInt64) (small : kind = 0 ∨ kind = 1) :
    ((kind ||| (flags <<< 8) ||| (dec <<< 16)) >>> UInt64.ofNat (8 * 1)).toUInt8 = flags.toUInt8 := by
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases small with rfl | rfl
  all_goals
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp

theorem head_dec (kind flags dec : UInt64) (small : kind = 0 ∨ kind = 1)
    (few : flags = 0 ∨ flags = 1 ∨ flags = 2 ∨ flags = 3) :
    ((kind ||| (flags <<< 8) ||| (dec <<< 16)) >>> UInt64.ofNat (8 * 2)).toUInt8 = dec.toUInt8 := by
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases small with rfl | rfl
  all_goals
    rcases few with rfl | rfl | rfl | rfl
    all_goals
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp

/-- The exponent is the low half of the word that `Init` writes at 89. -/
theorem exponent_at (a : ByteArray) (fs : Contract.Words) (i : Nat)
    (here : (fs.drop i).head? = some (89, 0xfffffffa)) (size : 97 ≤ a.size)
    (apart : ((fs.drop (i + 1)).all fun w => decide (w.1.toNat + 8 ≤ 89 ∨ 93 ≤ w.1.toNat)) = true) :
    byteArrayReadU32 (applyWordsBytes a fs) 89 = 0xfffffffa := by
  rw [cut fs i _ here, DslLifecycle.applyWordsBytes_append, applyWordsBytes_cons,
    read32_miss _ _ _ fun w member => of_decide_eq_true (List.all_eq_true.mp apart w member),
    read32_in _ _ _ _ ⟨by decide, by decide, by rw [DslLifecycle.applyWordsBytes_size]; exact size⟩]
  decide

theorem init_names (a : ByteArray) (size : a.size = 304) (slot time : UInt64) (b : Bound)
    (small : b.kind = 0 ∨ b.kind = 1) (few : b.flags = 0 ∨ b.flags = 1 ∨ b.flags = 2 ∨ b.flags = 3) :
    Names (applyWordsBytes a (initWrites slot time b).words) b.kind.toUInt8 b.flags.toUInt8 b.dec.toUInt8
      (withVenues b.unitByte b.venue b.hopVenue b.depth b.hopDepth) b.params b.mint b.poolA b.poolB := by
  rw [init_words]
  exact ⟨(DslLifecycle.applyWordsBytes_size _ _).trans size,
    word_at a _ 0 0 _ rfl (by omega) (by decide) rfl,
    (byte_at a _ 1 8 0 _ (by decide) rfl (by omega) (by decide) rfl).trans (head_kind _ _ _),
    (byte_at a _ 1 8 1 _ (by decide) rfl (by omega) (by decide) rfl).trans (head_flags _ _ _ small),
    (byte_at a _ 1 8 2 _ (by decide) rfl (by omega) (by decide) rfl).trans (head_dec _ _ _ small few),
    (byte_at a _ 6 40 0 _ (by decide) rfl (by omega) (by decide) rfl).trans (by decide),
    pubkey_of_words (word_at a _ 7 41 _ rfl (by omega) (by decide) rfl)
      (word_at a _ 8 49 _ rfl (by omega) (by decide) rfl) (word_at a _ 9 57 _ rfl (by omega) (by decide) rfl)
      (word_at a _ 10 65 _ rfl (by omega) (by decide) rfl),
    exponent_at a _ 11 rfl (by omega) rfl,
    word_at a _ 13 109 _ rfl (by omega) (by decide) rfl,
    word_at a _ 14 117 _ rfl (by omega) (by decide) rfl,
    pubkey_of_words (word_at a _ 15 136 _ rfl (by omega) (by decide) rfl)
      (word_at a _ 16 144 _ rfl (by omega) (by decide) rfl) (word_at a _ 17 152 _ rfl (by omega) (by decide) rfl)
      (word_at a _ 18 160 _ rfl (by omega) (by decide) rfl),
    pubkey_of_words (word_at a _ 19 168 _ rfl (by omega) (by decide) rfl)
      (word_at a _ 20 176 _ rfl (by omega) (by decide) rfl) (word_at a _ 21 184 _ rfl (by omega) (by decide) rfl)
      (word_at a _ 22 192 _ rfl (by omega) (by decide) rfl),
    word_at a _ 23 232 _ rfl (by omega) (by decide) rfl,
    word_at a _ 27 288 _ rfl (by omega) (by decide) rfl⟩

theorem init_names_with (a : ByteArray) (size : a.size = 304) (slot time : UInt64) (b : Bound) (x : Looked)
    {kind : UInt64} {mint poolA poolB : Pubkey} (kind_is : b.kind = kind) (mint_is : b.mint = mint)
    (first : b.poolA = poolA) (second : b.poolB = poolB) (small : kind = 0 ∨ kind = 1)
    (few : b.flags = 0 ∨ b.flags = 1 ∨ b.flags = 2 ∨ b.flags = 3) :
    Names (applyWordsBytes a (initWrites slot time { b with look := x }).words) kind.toUInt8 b.flags.toUInt8
      b.dec.toUInt8 (withVenues b.unitByte b.venue b.hopVenue b.depth b.hopDepth) b.params mint poolA poolB := by
  subst kind_is mint_is first second
  exact init_names a size slot time { b with look := x } small few

/-- The data of account `i` after the call. -/
def newData {op : UInt8} {n : Nat} (d : Attempt entry op n) (i : Fin n) : ByteArray :=
  (d.after.acctOrEmpty (d.key i)).data

theorem newData_is {op : UInt8} {n : Nat} {len : UInt64} {α β : Type} {d : Attempt entry op (n + 1)}
    {H : Handler 1 (Fin (n + 1)) len α β} {v : α} {new : β} (a : Accepted d H v new) :
    newData d 0 = applyWordsBytes (dataOf d 0) (H.fields 0 v d.c.slot new).words := by
  unfold newData
  rw [a.after, a.data]
  rfl

theorem init_fields (slot time : UInt64) (v : Bound × PoolSeen) (now : UInt64) (b : Bound) :
    (initHandler slot time).fields 0 v now b = initWrites slot time b := rfl
theorem initHop_fields (slot time : UInt64) (v : Bound × PoolSeen × PoolSeen) (now : UInt64) (b : Bound) :
    (initHopHandler slot time).fields 0 v now b = initWrites slot time b := rfl
theorem initPyth_fields (v : PythBound) (now : UInt64) (b : PythBound) :
    initPythHandler.fields 0 v now b = initPythHandler.fields 0 b 0 b := rfl

/-- The account that an `Init` opens signed the transaction, and its first four bytes were zero: it was no price account
of this program. -/
theorem fresh_of {op : UInt8} {n : Nat} {d : Attempt entry op n} {i : Fin n}
    (sat : (freshSpec (n := n)).Sat d.inputs i) :
    d.inputs.signer i = true ∧ byteArrayReadU32 (dataOf d i) 0 = 0 := by
  have tag : (freshSpec (n := n)).tag = some (0, 0) := rfl
  have read := sat.tag 0 0 tag
  rw [data_is, UInt64.toNat_zero] at read
  exact ⟨sat.signer rfl, read⟩

theorem init_new (d : Attempt entry 0 7) (b : Bound) (p : PoolSeen) (new : Bound)
    (a : Accepted d (initHandler d.c.slot d.c.unixTimestamp) (b, p) new) :
    ∃ x, (lookPool p b.flags (exponentOf b.dec (biasedWord b.unitByte))).eval = .ok x ∧ priceFits x.spot = true ∧
      deepPool p b.flags (withVenues 0 0 0 b.depth b.hopDepth) = true ∧ new = { b with look := x } ∧
      newData d 0 = applyWordsBytes (dataOf d 0) (initWrites d.c.slot d.c.unixTimestamp new).words := by
  have data := newData_is a
  rw [init_fields] at data
  have computed := a.computed
  change ((lookPool p _ _).bind fun x => (Scalar.require _ _).bind fun _ => (Scalar.require _ _).bind fun _ =>
    Scalar.pure _).eval = _ at computed
  obtain ⟨x, look, computed⟩ := Scalar.eval_ok_bind.mp computed
  obtain ⟨_, enough, computed⟩ := Scalar.eval_ok_bind.mp computed
  obtain ⟨_, fits, computed⟩ := Scalar.eval_ok_bind.mp computed
  exact ⟨x, look, Scalar.eval_ok_require.mp fits, Scalar.eval_ok_require.mp enough, (Except.ok.inj computed).symm,
    data⟩

/-- `Init`: the new account names the pool that was passed, which is a pool of the base mint and USDC, and the unit and
the parameters of the data. `x` is the first look at the pool, and `M`. Its price is within the range. -/
theorem init_binds (d : Attempt entry 0 7) (ok : d.ok) : ∃ b p x,
    (d.inputs.signer 0 = true ∧ byteArrayReadU32 (dataOf d 0) 0 = 0) ∧ b.kind = 0 ∧
    FirstPool (n := 0) d.inputs 6 d.c.unixTimestamp Ids.USDC 6 b.flags b p ∧
    (lookPool p b.flags (exponentOf b.dec (biasedWord b.unitByte))).eval = .ok x ∧ priceFits x.spot = true ∧
    newData d 0 = applyWordsBytes (dataOf d 0) (initWrites d.c.slot d.c.unixTimestamp { b with look := x }).words ∧
    b.hopVenue = 0 ∧ Names (newData d 0) kindPool b.flags.toUInt8 b.dec.toUInt8
      (withVenues b.unitByte b.venue 0 b.depth 0) b.params (d.key 6) (d.key 1) ⟨0, 0, 0, 0⟩ := by
  obtain ⟨⟨b, p⟩, new, a⟩ := init_accepted d ok
  have first : (0, freshSpec) ∈ (initHandler d.c.slot d.c.unixTimestamp).specs := List.Mem.head _
  have fresh := fresh_of (i := 0) (a.specs _ first)
  obtain ⟨pool, kind, none, single, hopNone⟩ := readInit_ok a.read
  obtain ⟨x, look, fits, _, rfl, data⟩ := init_new d b p new a
  refine ⟨b, p, x, fresh, kind, pool, look, fits, data, single, ?_⟩
  rw [data]
  have names := init_names_with (dataOf d 0) a.size d.c.slot d.c.unixTimestamp b x kind pool.mint pool.poolA none
    (.inl rfl) (pool.sides.flagged.imp_right .inl)
  rw [show withVenues b.unitByte b.venue b.hopVenue b.depth b.hopDepth = withVenues b.unitByte b.venue 0 b.depth 0 by
    rw [single, hopNone]] at names
  exact names

theorem initHop_new (d : Attempt entry 1 11) (b : Bound) (p q : PoolSeen) (new : Bound)
    (a : Accepted d (initHopHandler d.c.slot d.c.unixTimestamp) (b, p, q) new) :
    ∃ x, (lookHop p q b.flags (exponentOf b.dec (biasedWord b.unitByte))).eval = .ok x ∧ priceFits x.spot = true ∧
      deepHop p q b.flags (withVenues 0 0 0 b.depth b.hopDepth) = true ∧ new = { b with look := x } ∧
      newData d 0 = applyWordsBytes (dataOf d 0) (initWrites d.c.slot d.c.unixTimestamp new).words := by
  have data := newData_is a
  rw [initHop_fields] at data
  have computed := a.computed
  change ((lookHop p q _ _).bind fun x => (Scalar.require _ _).bind fun _ => (Scalar.require _ _).bind fun _ =>
    Scalar.pure _).eval = _ at computed
  obtain ⟨x, look, computed⟩ := Scalar.eval_ok_bind.mp computed
  obtain ⟨_, enough, computed⟩ := Scalar.eval_ok_bind.mp computed
  obtain ⟨_, fits, computed⟩ := Scalar.eval_ok_bind.mp computed
  exact ⟨x, look, Scalar.eval_ok_require.mp fits, Scalar.eval_ok_require.mp enough, (Except.ok.inj computed).symm,
    data⟩

theorem hop_flags {first hop flags : UInt64} (one : first = 0 ∨ first = 1) (two : hop = 0 ∨ hop = 1)
    (is : flags = first ||| (hop <<< 1)) : flags = 0 ∨ flags = 1 ∨ flags = 2 ∨ flags = 3 := by
  rw [is]
  rcases one with h | h
  all_goals
    rcases two with k | k
    all_goals
      rw [h, k]
      decide

/-- **An accepted `Init` passed the minimum** that it wrote: the pool's quote is at least `2^depth`, or `depth` is 0. -/
theorem init_deep (d : Attempt entry 0 7) (ok : d.ok) : ∃ b p,
    FirstPool (n := 0) d.inputs 6 d.c.unixTimestamp Ids.USDC 6 b.flags b p ∧
    deepPool p b.flags (withVenues 0 0 0 b.depth b.hopDepth) = true := by
  obtain ⟨⟨b, p⟩, new, a⟩ := init_accepted d ok
  obtain ⟨_, _, _, enough, _, _⟩ := init_new d b p new a
  exact ⟨b, p, (readInit_ok a.read).1, enough⟩

/-- The same for both pools of `InitHop`. The flags say which side of each pool was its quote, and with that which of
its two depths was compared. -/
theorem initHop_deep (d : Attempt entry 1 11) (ok : d.ok) : ∃ b p q first hop,
    FirstPool (n := 4) d.inputs 10 d.c.unixTimestamp Ids.WSOL 9 first b p ∧
    LegIs d.inputs b.hopVenue 5 6 7 8 d.c.unixTimestamp q ∧
    Sides b.hopVenue (dataOf d 5) Ids.WSOL Ids.USDC hop 9 6 ∧ b.flags = first ||| (hop <<< 1) ∧
    deepHop p q b.flags (withVenues 0 0 0 b.depth b.hopDepth) = true := by
  obtain ⟨⟨b, p, q⟩, new, a⟩ := initHop_accepted d ok
  obtain ⟨_, _, _, enough, _, _⟩ := initHop_new d b p q new a
  obtain ⟨first, hop, pool, hopPool, hopSides, flags, _⟩ := readInitHop_ok a.read
  exact ⟨b, p, q, first, hop, pool, hopPool, hopSides, flags, enough⟩

/-- `InitHop`: the same for two pools, the first of the base mint and wSOL, the second of wSOL and USDC. -/
theorem initHop_binds (d : Attempt entry 1 11) (ok : d.ok) : ∃ b p q x first hop,
    (d.inputs.signer 0 = true ∧ byteArrayReadU32 (dataOf d 0) 0 = 0) ∧ b.kind = 1 ∧
    FirstPool (n := 4) d.inputs 10 d.c.unixTimestamp Ids.WSOL 9 first b p ∧
    LegIs d.inputs b.hopVenue 5 6 7 8 d.c.unixTimestamp q ∧ Sides b.hopVenue (dataOf d 5) Ids.WSOL Ids.USDC hop 9 6 ∧
    b.flags = first ||| (hop <<< 1) ∧ d.key 10 ≠ Ids.USDC ∧ d.key 10 ≠ Ids.WSOL ∧
    (lookHop p q b.flags (exponentOf b.dec (biasedWord b.unitByte))).eval = .ok x ∧ priceFits x.spot = true ∧
    newData d 0 = applyWordsBytes (dataOf d 0) (initWrites d.c.slot d.c.unixTimestamp { b with look := x }).words ∧
    Names (newData d 0) kindHop b.flags.toUInt8 b.dec.toUInt8 (withVenues b.unitByte b.venue b.hopVenue b.depth b.hopDepth) b.params
      (d.key 10) (d.key 1) (d.key 5) ∧ HopListed b.hopVenue (d.key 5) := by
  obtain ⟨⟨b, p, q⟩, new, a⟩ := initHop_accepted d ok
  have fresh_ : (0, freshSpec) ∈ (initHopHandler d.c.slot d.c.unixTimestamp).specs := List.Mem.head _
  have fresh := fresh_of (i := 0) (a.specs _ fresh_)
  obtain ⟨first, hop, pool, hopPool, hopSides, flags, kind, second, notUsdc, notSol, listed⟩ := readInitHop_ok a.read
  obtain ⟨x, look, fits, _, rfl, data⟩ := initHop_new d b p q new a
  have few := hop_flags pool.sides.flagged hopSides.flagged flags
  refine ⟨b, p, q, x, first, hop, fresh, kind, pool, hopPool, hopSides, flags, notUsdc, notSol, look,
    fits, data, ?_, listed⟩
  rw [data]
  exact init_names_with (dataOf d 0) a.size d.c.slot d.c.unixTimestamp b x kind pool.mint pool.poolA second
    (.inr rfl) few

/-- `InitPyth`: the new account names the Pyth account and the feed of its mint, which are compiled in, and the unit, the
age limit and the confidence limit of the data. -/
theorem initPyth_binds (d : Attempt entry 4 2) (ok : d.ok) : ∃ b,
    (d.inputs.signer 0 = true ∧ byteArrayReadU32 (dataOf d 0) 0 = 0) ∧ PythAsked d.inputs b ∧
    newData d 0 = applyWordsBytes (dataOf d 0) (initPythHandler.fields 0 b 0 b).words ∧
    Names (newData d 0) kindPyth 0 0 b.unitByte ⟨b.maxAge, b.confLimit⟩ b.mint b.account b.feed := by
  obtain ⟨b, new, a⟩ := initPyth_accepted d ok
  have first : (0, freshSpec) ∈ initPythHandler.specs := List.Mem.head _
  have fresh := fresh_of (i := 0) (a.specs _ first)
  obtain rfl : b = new := Except.ok.inj a.computed
  have data := newData_is a
  rw [initPyth_fields] at data
  refine ⟨b, fresh, readInitPyth_ok a.read, data, ?_⟩
  have words : (initPythHandler.fields 0 b 0 b).words =
      ([(0, priceDiscriminator), (8, 2), (40, 1), (41, b.mint.w0), (49, b.mint.w1), (57, b.mint.w2), (65, b.mint.w3),
        (89, 0xfffffffa), (136, b.account.w0), (144, b.account.w1), (152, b.account.w2), (160, b.account.w3),
        (168, b.feed.w0), (176, b.feed.w1), (184, b.feed.w2), (192, b.feed.w3), (232, b.unitByte), (109, b.maxAge),
        (117, b.confLimit), (288, 3)] : Contract.Words) := rfl
  have size : (dataOf d 0).size = 304 := a.size
  rw [data]
  change Names (applyWordsBytes _ (initPythHandler.fields 0 b 0 b).words) _ _ _ _ _ _ _ _
  rw [words]
  generalize dataOf d 0 = o at size
  exact ⟨(DslLifecycle.applyWordsBytes_size _ _).trans size,
    word_at o _ 0 0 _ rfl (by omega) (by decide) rfl,
    (byte_at o _ 1 8 0 _ (by decide) rfl (by omega) (by decide) rfl).trans (by decide),
    (byte_at o _ 1 8 1 _ (by decide) rfl (by omega) (by decide) rfl).trans (by decide),
    (byte_at o _ 1 8 2 _ (by decide) rfl (by omega) (by decide) rfl).trans (by decide),
    (byte_at o _ 2 40 0 _ (by decide) rfl (by omega) (by decide) rfl).trans (by decide),
    pubkey_of_words (word_at o _ 3 41 _ rfl (by omega) (by decide) rfl)
      (word_at o _ 4 49 _ rfl (by omega) (by decide) rfl) (word_at o _ 5 57 _ rfl (by omega) (by decide) rfl)
      (word_at o _ 6 65 _ rfl (by omega) (by decide) rfl),
    exponent_at o _ 7 rfl (by omega) rfl,
    word_at o _ 17 109 _ rfl (by omega) (by decide) rfl,
    word_at o _ 18 117 _ rfl (by omega) (by decide) rfl,
    pubkey_of_words (word_at o _ 8 136 _ rfl (by omega) (by decide) rfl)
      (word_at o _ 9 144 _ rfl (by omega) (by decide) rfl) (word_at o _ 10 152 _ rfl (by omega) (by decide) rfl)
      (word_at o _ 11 160 _ rfl (by omega) (by decide) rfl),
    pubkey_of_words (word_at o _ 12 168 _ rfl (by omega) (by decide) rfl)
      (word_at o _ 13 176 _ rfl (by omega) (by decide) rfl) (word_at o _ 14 184 _ rfl (by omega) (by decide) rfl)
      (word_at o _ 15 192 _ rfl (by omega) (by decide) rfl),
    word_at o _ 16 232 _ rfl (by omega) (by decide) rfl,
    word_at o _ 19 288 _ rfl (by omega) (by decide) rfl⟩

/-! ### Over any history -/

/-- What one instruction in `slot` makes of the data of an account of this program: nothing, a new pool or Pyth account out of
one that begins with four zero bytes, a look at a pool account, or a new price of a Pyth account. -/
inductive Became (slot : UInt64) (old : ByteArray) : ByteArray → Prop
  | same : Became slot old old
  | opened (time : UInt64) (b : Bound) : old.size = 304 → byteArrayReadU32 old 0 = 0 →
      (b.kind = 0 ∨ b.kind = 1) → (b.flags = 0 ∨ b.flags = 1 ∨ b.flags = 2 ∨ b.flags = 3) →
      exponentFits b.dec (biasedWord b.unitByte) = true → paramsFit b.params = true → priceFits b.look.spot = true →
      Became slot old (applyWordsBytes old (initWrites slot time b).words)
  | openedPyth (b : PythBound) : old.size = 304 → byteArrayReadU32 old 0 = 0 →
      unitFits (biasedWord b.unitByte) = true → b.maxAge ≤ 86400 → b.confLimit ≤ 10000 →
      Names (applyWordsBytes old (initPythHandler.fields 0 b 0 b).words) kindPyth 0 0 b.unitByte
        ⟨b.maxAge, b.confLimit⟩ b.mint b.account b.feed →
      Became slot old (applyWordsBytes old (initPythHandler.fields 0 b 0 b).words)
  | looked (x : Looked) (time : UInt64) (r : Price.Step) (most low high : UInt64) : old.size = 304 →
      byteArrayReadU64 old 0 = priceDiscriminator → (byteArrayRead old 8 = 0 ∨ byteArrayRead old 8 = 1) →
      Looks (stateOf old) x slot time r most low high → Became slot old (applyWordsBytes old (stepWrites r).words)
  | priced (s : PythSeen) (time : UInt64) (r : PythStep) : old.size = 304 →
      byteArrayReadU64 old 0 = priceDiscriminator → byteArrayRead old 8 = 2 →
      (pythStep s slot time).eval = .ok r → Became slot old (applyWordsBytes old (pythWords r))

/-- What a call leaves: the slot, and of every account its owner and its lamports. `Became` says what happened to the
data. -/
def Leaves (c c' : Chain) (k : Pubkey) : Prop :=
  c'.slot = c.slot ∧ c'.acctOrEmpty k = { c.acctOrEmpty k with data := (c'.acctOrEmpty k).data } ∧
    Became c.slot (c.acctOrEmpty k).data (c'.acctOrEmpty k).data

theorem slot_kept {op : UInt8} {n : Nat} (d : Attempt entry op n) : d.committed.slot = d.c.slot := by
  unfold Attempt.committed
  split
  all_goals rfl

theorem leaves {op : UInt8} {n : Nat} {len : UInt64} {α β : Type} {d : Attempt entry op (n + 1)}
    {H : Handler 1 (Fin (n + 1)) len α β} {v : α} {new : β} (a : Accepted d H v new)
    (became : Became d.c.slot (dataOf d 0) (newData d 0)) (k : Pubkey) : Leaves d.c d.committed k := by
  by_cases here : k = d.key 0
  · subst here
    unfold newData dataOf at became
    rw [a.after] at became
    exact ⟨slot_kept d, by rw [a.data], became⟩
  · have kept := a.only k (fun member => here (List.mem_singleton.mp member))
    unfold Leaves
    rw [kept]
    exact ⟨slot_kept d, rfl, .same⟩

theorem refresh_fields (time : UInt64) (v : State × PoolSeen) (now : UInt64) (r : Price.Step) :
    (refreshHandler time).fields 0 v now r = stepWrites r := rfl
theorem refreshHop_fields (time : UInt64) (v : State × PoolSeen × PoolSeen) (now : UInt64) (r : Price.Step) :
    (refreshHopHandler time).fields 0 v now r = stepWrites r := rfl
theorem refreshPyth_fields (time : UInt64) (v : PythSeen) (now : UInt64) (r : PythStep) :
    ((refreshPythHandler time).fields 0 v now r).words = pythWords r := rfl

theorem refresh_new {d : Attempt entry 2 6} {p : PoolSeen} {x : Looked} {r : Price.Step} {most low high : UInt64}
    (h : Refreshed d p x r most low high) :
    newData d 0 = applyWordsBytes (dataOf d 0) (stepWrites r).words := by
  have data := newData_is h.changes
  rw [refresh_fields] at data
  exact data

theorem refreshHop_new {d : Attempt entry 3 10} {p q : PoolSeen} {x : Looked} {r : Price.Step} {most low high : UInt64}
    (h : HopRefreshed d p q x r most low high) :
    newData d 0 = applyWordsBytes (dataOf d 0) (stepWrites r).words := by
  have data := newData_is h.changes
  rw [refreshHop_fields] at data
  exact data

theorem refreshPyth_new {d : Attempt entry 5 2} {s : PythSeen} {r : PythStep} (h : PythRefreshed d s r) :
    newData d 0 = applyWordsBytes (dataOf d 0) (pythWords r) := by
  have data := newData_is h.changes
  rw [refreshPyth_fields] at data
  exact data

/-- The word of the unit, the venues and the depths as a number: each is a byte of its own. -/
theorem withVenues_toNat (unit first second depth hopDepth : UInt64) (u : unit ≤ 0xFF) (a : first ≤ 0xFF)
    (b : second ≤ 0xFF) (c : depth ≤ 0xFF) (e : hopDepth ≤ 0xFF) :
    (withVenues unit first second depth hopDepth).toNat =
      unit.toNat + 256 * first.toNat + 65536 * second.toNat + 16777216 * depth.toNat +
        4294967296 * hopDepth.toNat := by
  have most : ∀ v : UInt64, v ≤ 0xFF → v.toNat < 256 := by
    intro v small
    have h := UInt64.le_iff_toNat_le.mp small
    have : (0xFF : UInt64).toNat = 255 := rfl
    omega
  have u := most _ u
  have a := most _ a
  have b := most _ b
  have c := most _ c
  have e := most _ e
  -- or of a part below `2^k` and a part that is shifted by `k` is their sum
  have put : ∀ (low high : Nat) (k : Nat), low < 2 ^ k → low ||| high <<< k = low + 2 ^ k * high := by
    intro low high k below
    rw [Nat.or_comm, Nat.shiftLeft_eq, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt below, Nat.add_comm]
  have shifted : ∀ (v k : UInt64), v.toNat < 256 → k.toNat ≤ 32 → (v <<< k).toNat = v.toNat <<< k.toNat := by
    intro v k small narrow
    rw [UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt (show k.toNat < 64 by omega), Nat.mod_eq_of_lt]
    rw [Nat.shiftLeft_eq]
    calc v.toNat * 2 ^ k.toNat < 256 * 2 ^ k.toNat := Nat.mul_lt_mul_of_pos_right small (Nat.two_pow_pos _)
      _ ≤ 256 * 2 ^ 32 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) narrow)
      _ ≤ 2 ^ 64 := by decide
  unfold withVenues
  rw [UInt64.toNat_or, UInt64.toNat_or, UInt64.toNat_or, UInt64.toNat_or,
    shifted first Venue.first a (by decide), shifted second Venue.second b (by decide),
    shifted depth Venue.depth c (by decide), shifted hopDepth Venue.hopDepth e (by decide),
    show Venue.first.toNat = 8 from rfl, show Venue.second.toNat = 16 from rfl, show Venue.depth.toNat = 24 from rfl,
    show Venue.hopDepth.toNat = 32 from rfl]
  rw [put unit.toNat first.toNat 8 (by omega), put _ second.toNat 16 (by omega), put _ depth.toNat 24 (by omega),
    put _ hopDepth.toNat 32 (by omega)]

/-- What a later `Refresh` takes from the word of the unit, the venues and the depths is what `Init` put there, for
parts that are bytes, as those of an accepted `Init` are. -/
theorem venues_kept (unit first second depth hopDepth : UInt64) (u : unit ≤ 0xFF) (a : first ≤ 0xFF)
    (b : second ≤ 0xFF) (c : depth ≤ 0xFF) (e : hopDepth ≤ 0xFF) :
    venueIn (withVenues unit first second depth hopDepth) Venue.first = first ∧
      venueIn (withVenues unit first second depth hopDepth) Venue.second = second ∧
      venueIn (withVenues unit first second depth hopDepth) Venue.depth = depth ∧
      venueIn (withVenues unit first second depth hopDepth) Venue.hopDepth = hopDepth := by
  have most : ∀ v : UInt64, v ≤ 0xFF → v.toNat < 256 := by
    intro v small
    have h := UInt64.le_iff_toNat_le.mp small
    have : (0xFF : UInt64).toNat = 255 := rfl
    omega
  have word := withVenues_toNat unit first second depth hopDepth u a b c e
  have byte : ∀ (w k : UInt64), k.toNat < 64 → (venueIn w k).toNat = w.toNat / 2 ^ k.toNat % 256 := by
    intro w k narrow
    unfold venueIn
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight, Nat.mod_eq_of_lt narrow, Nat.shiftRight_eq_div_pow,
      show (0xFF : UInt64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have u := most _ u
  have a := most _ a
  have b := most _ b
  have c := most _ c
  have e := most _ e
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    apply UInt64.toNat_inj.mp
    rw [byte _ _ (by decide), word]
  · rw [show Venue.first.toNat = 8 from rfl]; omega
  · rw [show Venue.second.toNat = 16 from rfl]; omega
  · rw [show Venue.depth.toNat = 24 from rfl]; omega
  · rw [show Venue.hopDepth.toNat = 32 from rfl]; omega

/-! ### The price of a look -/

/-- What a look writes at 216 and 224 stands there. -/
theorem look_stands (a : ByteArray) (size : a.size = 304) (r : Price.Step) :
    byteArrayReadU64 (applyWordsBytes a (stepWrites r).words) 216 = r.lookPrice ∧
      byteArrayReadU64 (applyWordsBytes a (stepWrites r).words) 224 = r.look ∧
      byteArrayReadU64 (applyWordsBytes a (stepWrites r).words) 16 = r.mark := by
  have words : (stepWrites r).words =
      ([(8, r.state), (16, r.mark), (24, r.pending), (32, r.pendingSlot), (73, r.price), (81, r.conf),
        (93, r.publishTime), (101, r.pendingTime), (125, r.postedSlot), (200, r.obsSlot), (208, r.signedSlot),
        (240, r.gap), (248, r.span), (256, r.reserve), (264, r.hopReserve), (272, r.burnedBps), (280, r.calm),
        (296, r.settled), (224, r.look), (216, r.lookPrice)] : Contract.Words) := rfl
  rw [words]
  exact ⟨word_at a _ 19 216 _ rfl (by omega) (by decide) rfl, word_at a _ 18 224 _ rfl (by omega) (by decide) rfl,
    word_at a _ 1 16 _ rfl (by omega) (by decide) rfl⟩

/-- The slot stands in the upper bits of the word of a look, while it fits there: below 2^48. -/
theorem look_slot (spot mark slot : UInt64) (soon : slot < 0x1000000000000) : lookWord spot mark slot >>> 16 = slot := by
  have low : ∀ bps : UInt64, (if bps > 0xFFFF then (0xFFFF : UInt64) else bps).toNat < 2 ^ 16 := by
    intro bps
    split
    · decide
    · next small =>
      have h := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp small)
      have most : (0xFFFF : UInt64).toNat = 65535 := rfl
      omega
  unfold lookWord
  apply UInt64.toNat_inj.mp
  have bound : slot.toNat < 2 ^ 48 := UInt64.lt_iff_toNat_lt.mp soon
  have by16 : (16 : UInt64).toNat % 64 = 16 := rfl
  rw [UInt64.toNat_shiftRight, UInt64.toNat_or, UInt64.toNat_shiftLeft, by16, Nat.shiftRight_or_distrib,
    Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega), Nat.shiftLeft_shiftRight,
    Nat.shiftRight_eq_div_pow _ 16, Nat.div_eq_of_lt (low _), Nat.or_zero]

/-- **An accepted `Refresh` stores exactly the price of its look**, the look at the pool that this very instruction was
passed (`Refreshed`): at 216, and at 224 the word of that same look, whose upper bits are the slot of the call while the
slot is below 2^48. Whether or not the look was a sample or published. -/
theorem refresh_stores (d : Attempt entry 2 6) (ok : d.ok) : ∃ p x r most low high, Refreshed d p x r most low high ∧
    byteArrayReadU64 (newData d 0) 216 = x.spot ∧
    byteArrayReadU64 (newData d 0) 224 = lookWord x.spot (byteArrayReadU64 (newData d 0) 16) d.c.slot ∧
    (d.c.slot < 0x1000000000000 → byteArrayReadU64 (newData d 0) 224 >>> 16 = d.c.slot) := by
  obtain ⟨p, x, r, most, low, high, h⟩ := refresh_did d ok
  obtain ⟨price, look, mark⟩ := look_stands (dataOf d 0) h.changes.size r
  have at224 : byteArrayReadU64 (newData d 0) 224
      = lookWord x.spot (byteArrayReadU64 (newData d 0) 16) d.c.slot := by
    rw [refresh_new h, look, mark]; exact h.step.look
  refine ⟨p, x, r, most, low, high, h, ?_, at224, fun soon => ?_⟩
  · rw [refresh_new h, price]; exact h.step.lookPrice
  · rw [at224]; exact look_slot _ _ _ soon

/-- The same for two pools: the price is the product of the two, as the look computed it from the pools that this
instruction was passed (`HopRefreshed`). -/
theorem refreshHop_stores (d : Attempt entry 3 10) (ok : d.ok) :
    ∃ p q x r most low high, HopRefreshed d p q x r most low high ∧
    byteArrayReadU64 (newData d 0) 216 = x.spot ∧
    byteArrayReadU64 (newData d 0) 224 = lookWord x.spot (byteArrayReadU64 (newData d 0) 16) d.c.slot ∧
    (d.c.slot < 0x1000000000000 → byteArrayReadU64 (newData d 0) 224 >>> 16 = d.c.slot) := by
  obtain ⟨p, q, x, r, most, low, high, h⟩ := refreshHop_did d ok
  obtain ⟨price, look, mark⟩ := look_stands (dataOf d 0) h.changes.size r
  have at224 : byteArrayReadU64 (newData d 0) 224
      = lookWord x.spot (byteArrayReadU64 (newData d 0) 16) d.c.slot := by
    rw [refreshHop_new h, look, mark]; exact h.step.look
  refine ⟨p, q, x, r, most, low, high, h, ?_, at224, fun soon => ?_⟩
  · rw [refreshHop_new h, price]; exact h.step.lookPrice
  · rw [at224]; exact look_slot _ _ _ soon

/-- Every accepted call, of whatever instruction, leaves every account as `Leaves` says. -/
theorem call_leaves {op : UInt8} (known : op ≤ 5) (d : Attempt entry op (others op + 1)) (ok : d.ok) (k : Pubkey) :
    Leaves d.c d.committed k := by
  rcases op_cases known with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨_, _, a⟩ := init_accepted d ok
    obtain ⟨b, p, x, fresh, kind, pool, _, fits, data, _⟩ := init_binds d ok
    refine leaves a ?_ k
    rw [data]
    exact .opened _ _ a.size fresh.2 (.inl kind) (pool.sides.flagged.imp_right .inl)
      pool.exponent pool.asked.fit fits
  · obtain ⟨_, _, a⟩ := initHop_accepted d ok
    obtain ⟨b, p, q, x, first, hop, fresh, kind, pool, _, hopSides, flags, _, _, _, fits, data, _, _⟩ := initHop_binds d ok
    refine leaves a ?_ k
    rw [data]
    exact .opened _ _ a.size fresh.2 (.inr kind) (hop_flags pool.sides.flagged hopSides.flagged flags) pool.exponent pool.asked.fit
      fits
  · obtain ⟨p, x, r, most, low, high, h⟩ := refresh_did d ok
    refine leaves h.changes ?_ k
    rw [refresh_new h]
    exact .looked x _ r most low high h.changes.size h.marker (.inl h.kind) h.step
  · obtain ⟨p, q, x, r, most, low, high, h⟩ := refreshHop_did d ok
    refine leaves h.changes ?_ k
    rw [refreshHop_new h]
    exact .looked x _ r most low high h.changes.size h.marker (.inr h.kind) h.step
  · obtain ⟨_, _, a⟩ := initPyth_accepted d ok
    obtain ⟨b, fresh, asked, data, names⟩ := initPyth_binds d ok
    refine leaves a ?_ k
    rw [data] at names ⊢
    exact .openedPyth b a.size fresh.2 asked.unit_fits asked.age_fits.2 asked.limit_fits names
  · obtain ⟨s, r, h⟩ := refreshPyth_did d ok
    refine leaves h.changes ?_ k
    rw [refreshPyth_new h]
    exact .priced s _ r h.changes.size h.marker h.kind h.step

/-- The same for every instruction of a history. -/
theorem step_leaves {dep : Deployment} (is : dep.entrypoint = entry) {c c' : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {calls : List CpiCall} (step : EntryStep dep c (.ours ms sg ix calls) c')
    (k : Pubkey) : Leaves c c' k := by
  obtain ⟨some_, known, count⟩ := known_of_step is step
  have call := Attempt.ofStepAt step ⟨some_, rfl⟩ (Nat.le_of_eq count.symm)
  rw [is] at call
  obtain ⟨d, rfl, -, -, -, -, ok, rfl, -⟩ := call
  exact call_leaves known d ok k

/-- The data of a price account of this program, once it is opened. -/
def Opened (data : ByteArray) : Prop := data.size = 304 ∧ byteArrayReadU64 data 0 = priceDiscriminator

theorem not_fresh {data : ByteArray} (marker : byteArrayReadU64 data 0 = priceDiscriminator) :
    byteArrayReadU32 data 0 ≠ 0 := by
  rw [byteArrayReadU32_eq_u64_toUInt32, marker]
  decide

/-- An opened price account keeps the fixed places through every instruction of the program. -/
theorem became_same {slot : UInt64} {old new : ByteArray} (opened : Opened old) (b : Became slot old new) : SameFixed old new := by
  cases b with
  | same => exact ⟨rfl, fun _ _ => rfl⟩
  | opened _ _ _ zero => exact absurd zero (not_fresh opened.2)
  | openedPyth _ _ zero => exact absurd zero (not_fresh opened.2)
  | looked _ _ _ _ _ _ size _ _ looks => exact look_keeps size looks
  | priced _ _ r => exact pyth_keeps r

/-- An opened price account stays: the program never closes one, and never changes a fixed place of it, whatever
instructions of this program and of others run in between. -/
theorem fixed_stays (dep : Deployment) {c c' : Chain} {es : List TxEntry} (reached : Reached entry dep c)
    (path : HistoryPath (EntryStep dep) c es c') : Stays dep.progId Opened SameFixed c c' := by
  refine stays_of_history entry Opened SameFixed (fun _ => ⟨rfl, fun _ _ => rfl⟩)
    (fun _ _ _ h k => ⟨k.1.trans h.1, fun j f => (k.2 j f).trans (h.2 j f)⟩) ?_ dep reached path
  intro dep c c' ms sg ix calls reached step k a get own lamports opened
  obtain ⟨-, whole, became⟩ := step_leaves reached.1 step k
  have here : c.acctOrEmpty k = a := by simp only [Chain.acctOrEmpty, get]
  rw [here] at whole became
  have same := became_same opened became
  have there : c'.accts k = some (c'.acctOrEmpty k) := by
    cases later : c'.accts k with
    | none =>
      have empty : (c'.acctOrEmpty k).lamports = 0 := by simp only [Chain.acctOrEmpty, later]
      rw [whole] at empty
      exact absurd empty lamports
    | some b => simp only [Chain.acctOrEmpty, later]
  refine ⟨_, there, ?_, ?_, ⟨same.1.trans opened.1, ?_⟩, same⟩
  · rw [whole]
    exact own
  · rw [whole]
    exact lamports
  · exact (read64_same 0 fun j _ _ => same.2 j (.inl (by omega))).trans opened.2

/-- What a price account names, it names for good: in every later chain the account is there, belongs to the program and
names the same kind, sides, decimals, unit, parameters, mint and sources. -/
theorem names_stay (dep : Deployment) {c c' : Chain} {es : List TxEntry} (reached : Reached entry dep c)
    (path : HistoryPath (EntryStep dep) c es c') {k : Pubkey} {a : ChainAcct} (get : c.accts k = some a)
    (own : a.owner = dep.progId) (lamports : a.lamports ≠ 0) {kind flags dec : UInt8} {unit : UInt64}
    {params : Params} {mint sourceA sourceB : Pubkey}
    (names : Names a.data kind flags dec unit params mint sourceA sourceB) :
    ∃ a', c'.accts k = some a' ∧ a'.owner = dep.progId ∧ a'.lamports ≠ 0 ∧
      Names a'.data kind flags dec unit params mint sourceA sourceB := by
  obtain ⟨a', get', own', lamports', -, same⟩ :=
    fixed_stays dep reached path k a get own lamports ⟨names.size, names.marker⟩
  exact ⟨a', get', own', lamports', names.same same⟩

/-! ### The sources of a refresh are those of the `Init` before it -/

/-- What an `Init` wrote is in the price account that a later call of the same history is passed. -/
theorem names_later {dep : Deployment} {op op' : UInt8} {n n' : Nat} {d : Attempt entry op (n + 1)}
    {d' : Attempt entry op' (n' + 1)} {words : Contract.Words} (one : ChangesOne d words) (later : Later dep d d')
    (price : d'.key 0 = d.key 0) {kind flags dec : UInt8} {unit : UInt64} {params : Params}
    {mint sourceA sourceB : Pubkey} (names : Names (newData d 0) kind flags dec unit params mint sourceA sourceB) :
    Names (dataOf d' 0) kind flags dec unit params mint sourceA sourceB := by
  obtain ⟨reached, ⟨pid, step⟩, -, between, path⟩ := later
  have whole := one.itself
  have live : (d.committed.acctOrEmpty (d.key 0)).lamports ≠ 0 := by
    rw [whole]
    exact one.live
  have own : (d.committed.acctOrEmpty (d.key 0)).owner = dep.progId := by
    rw [whole]
    exact one.owner.trans pid
  have get : d.committed.accts (d.key 0) = some (d.committed.acctOrEmpty (d.key 0)) := by
    cases found : d.committed.accts (d.key 0) with
    | none => exact absurd (by simp only [Chain.acctOrEmpty, found]) live
    | some a => simp only [Chain.acctOrEmpty, found]
  unfold newData at names
  rw [one.after] at names
  obtain ⟨a, get', -, -, names'⟩ := names_stay dep (reached.later (.entry step (.nil _))) path get own live names
  have now : dataOf d' 0 = a.data := by
    unfold dataOf
    rw [price]
    simp only [Chain.acctOrEmpty, get']
  rw [now]
  exact names'

/-- **A refresh takes the pool that `Init` was passed.** `d` opened the price account, `d'` refreshes it later in the same
history, with any instructions in between. -/
theorem refresh_from_init {dep : Deployment} {d : Attempt entry 0 7} {d' : Attempt entry 2 6} (ok : d.ok) (ok' : d'.ok)
    (later : Later dep d d') (price : d'.key 0 = d.key 0) : d'.key 1 = d.key 1 := by
  obtain ⟨words, -, one⟩ := changes_one_account (op := 0) (by decide) d ok
  obtain ⟨_, _, _, _, _, _, _, _, _, _, names⟩ := init_binds d ok
  obtain ⟨_, _, _, _, _, _, h⟩ := refresh_did d' ok'
  exact h.source.trans (names_later one later price names).sourceA

/-- The same for two pools. -/
theorem refreshHop_from_init {dep : Deployment} {d : Attempt entry 1 11} {d' : Attempt entry 3 10} (ok : d.ok)
    (ok' : d'.ok) (later : Later dep d d') (price : d'.key 0 = d.key 0) :
    d'.key 1 = d.key 1 ∧ d'.key 5 = d.key 5 := by
  obtain ⟨words, -, one⟩ := changes_one_account (op := 1) (by decide) d ok
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, names, _⟩ := initHop_binds d ok
  obtain ⟨_, _, _, _, _, _, _, h⟩ := refreshHop_did d' ok'
  have now := names_later one later price names
  exact ⟨h.source.trans now.sourceA, h.hopSource.trans now.sourceB⟩

/-- The same for a Pyth account. -/
theorem refreshPyth_from_init {dep : Deployment} {d : Attempt entry 4 2} {d' : Attempt entry 5 2} (ok : d.ok)
    (ok' : d'.ok) (later : Later dep d d') (price : d'.key 0 = d.key 0) : d'.key 1 = d.key 1 := by
  obtain ⟨words, -, one⟩ := changes_one_account (op := 4) (by decide) d ok
  obtain ⟨b, _, asked, _, names⟩ := initPyth_binds d ok
  obtain ⟨_, _, h⟩ := refreshPyth_did d' ok'
  refine (h.source.trans (names_later one later price names).sourceA).trans ?_
  exact asked.account_is

/-! ### A place that is not read -/

/-- The inputs with other content for one account: its key, its data and owner, and its two flags. -/
def withAccount {n : Nat} (x : Query.Inputs (Fin n)) (i : Fin n) (key : Pubkey) (acct : ChainAcct)
    (writable signer : Bool) : Query.Inputs (Fin n) :=
  { x with
    key := fun j => if j = i then key else x.key j
    acct := fun j => if j = i then acct else x.acct j
    writable := fun j => if j = i then writable else x.writable j
    signer := fun j => if j = i then signer else x.signer j }

theorem bind_same {α β ε : Type} {a b : Except ε α} {f g : α → Except ε β} (first : a = b)
    (then_ : ∀ v, a = .ok v → f v = g v) : (a >>= f) = (b >>= g) := by
  subst first
  cases a with
  | error => rfl
  | ok v => exact then_ v rfl

/-- What a `Refresh` reads, step by step. -/
theorem readRefresh_steps (time : UInt64) (y : Query.Inputs (Fin 6)) : (readRefresh time).eval y =
    ((kindIs (n := 5) (l := 1) kindPool).eval y >>= fun _ =>
    (Query.same (l := 1) (.account 1) (.field 0 Off.sourceA)).eval y >>= fun named =>
    (Query.check (ι := Fin 6) (l := 1) named errPool).eval y >>= fun _ =>
    (Query.word (ι := Fin 6) (l := 1) 0 Venue.word).eval y >>= fun venues =>
    (readVenue (l := 1) (venueIn venues Venue.first) 1 2 3 4 time).eval y >>= fun p =>
    (checkConfig (l := 1) (venueIn venues Venue.first == Venue.pumpSwap) 5).eval y >>= fun _ =>
    (readState (n := 5) (l := 1)).eval y >>= fun state => .ok (state, p)) := rfl

/-- What a `RefreshHop` reads, step by step. -/
theorem readRefreshHop_steps (time : UInt64) (y : Query.Inputs (Fin 10)) : (readRefreshHop time).eval y =
    ((kindIs (n := 9) (l := 1) kindHop).eval y >>= fun _ =>
    (Query.same (l := 1) (.account 1) (.field 0 Off.sourceA)).eval y >>= fun named =>
    (Query.check (ι := Fin 10) (l := 1) named errPool).eval y >>= fun _ =>
    (Query.same (l := 1) (.account 5) (.field 0 Off.sourceB)).eval y >>= fun hopNamed =>
    (Query.check (ι := Fin 10) (l := 1) hopNamed errPool).eval y >>= fun _ =>
    (Query.word (ι := Fin 10) (l := 1) 0 Venue.word).eval y >>= fun venues =>
    (readVenue (l := 1) (venueIn venues Venue.first) 1 2 3 4 time).eval y >>= fun p =>
    (readVenue (l := 1) (venueIn venues Venue.second) 5 6 7 8 time).eval y >>= fun q =>
    (checkConfig (l := 1) (either (venueIn venues Venue.first == Venue.pumpSwap)
      (venueIn venues Venue.second == Venue.pumpSwap)) 9).eval y >>= fun _ =>
    (readState (n := 9) (l := 1)).eval y >>= fun state => .ok (state, p, q)) := rfl

/-- **The shared place of a `Refresh` is not read without a PumpSwap pool**: whatever account stands there, what the
look reads of the price account and the pool, and so all that it writes, is the same, and it is refused alike. A
PumpSwap pool has its configuration there. -/
theorem shared_not_read (time : UInt64) (x : Query.Inputs (Fin 6)) (key : Pubkey) (acct : ChainAcct)
    (writable signer : Bool) (other : venueIn (byteArrayReadU64 (x.acct 0).data 232) Venue.first ≠ Venue.pumpSwap) :
    (readRefresh time).eval (withAccount x 5 key acct writable signer) = (readRefresh time).eval x := by
  rw [readRefresh_steps, readRefresh_steps]
  refine bind_same rfl fun _ _ => bind_same rfl fun _ _ => bind_same rfl fun _ _ => bind_same rfl fun venues read =>
    bind_same rfl fun _ _ => bind_same ?_ fun _ _ => rfl
  have word : venues = byteArrayReadU64 (x.acct 0).data 232 := (Except.ok.inj read).symm
  subst word
  rw [show (venueIn (byteArrayReadU64 (x.acct 0).data 232) Venue.first == Venue.pumpSwap) = false from
    beq_eq_false_iff_ne.mpr other]
  rfl

/-- The same for two pools, whose shared place is the last. -/
theorem sharedHop_not_read (time : UInt64) (x : Query.Inputs (Fin 10)) (key : Pubkey) (acct : ChainAcct)
    (writable signer : Bool) (first : venueIn (byteArrayReadU64 (x.acct 0).data 232) Venue.first ≠ Venue.pumpSwap)
    (second : venueIn (byteArrayReadU64 (x.acct 0).data 232) Venue.second ≠ Venue.pumpSwap) :
    (readRefreshHop time).eval (withAccount x 9 key acct writable signer) = (readRefreshHop time).eval x := by
  rw [readRefreshHop_steps, readRefreshHop_steps]
  refine bind_same rfl fun _ _ => bind_same rfl fun _ _ => bind_same rfl fun _ _ => bind_same rfl fun _ _ =>
    bind_same rfl fun _ _ => bind_same rfl fun venues read => bind_same rfl fun _ _ => bind_same rfl fun _ _ =>
    bind_same ?_ fun _ _ => rfl
  have word : venues = byteArrayReadU64 (x.acct 0).data 232 := (Except.ok.inj read).symm
  subst word
  rw [show (venueIn (byteArrayReadU64 (x.acct 0).data 232) Venue.first == Venue.pumpSwap) = false from
      beq_eq_false_iff_ne.mpr first,
    show (venueIn (byteArrayReadU64 (x.acct 0).data 232) Venue.second == Venue.pumpSwap) = false from
      beq_eq_false_iff_ne.mpr second]
  rfl

/-- **A Whirlpool's fourth place is not read by a `Refresh`**: where the price account names a Whirlpool as its first
pool, whatever account stands in that place, the look reads the same of the price account and the pool. -/
theorem whirlpool_fourth_not_read (time : UInt64) (x : Query.Inputs (Fin 6)) (key : Pubkey) (acct : ChainAcct)
    (writable signer : Bool) (whirl : venueIn (byteArrayReadU64 (x.acct 0).data 232) Venue.first = Venue.whirlpool) :
    (readRefresh time).eval (withAccount x 4 key acct writable signer) = (readRefresh time).eval x := by
  have shape : ∀ y : Query.Inputs (Fin 6), (readRefresh time).eval y =
      ((kindIs (n := 5) (l := 1) kindPool).eval y >>= fun _ =>
      (Query.same (l := 1) (.account 1) (.field 0 Off.sourceA)).eval y >>= fun named =>
      (Query.check (ι := Fin 6) (l := 1) named errPool).eval y >>= fun _ =>
      (Query.word (ι := Fin 6) (l := 1) 0 Venue.word).eval y >>= fun venues =>
      (readVenue (l := 1) (venueIn venues Venue.first) 1 2 3 4 time).eval y >>= fun p =>
      (checkConfig (l := 1) (venueIn venues Venue.first == Venue.pumpSwap) 5).eval y >>= fun _ =>
      (readState (n := 5) (l := 1)).eval y >>= fun state => .ok (state, p)) := fun _ => rfl
  rw [shape, shape]
  refine bind_same rfl fun _ _ => bind_same rfl fun _ _ => bind_same rfl fun _ _ => bind_same rfl fun venues read =>
    bind_same ?_ fun _ _ => rfl
  have word : venues = byteArrayReadU64 (x.acct 0).data 232 := by
    have : (withAccount x 4 key acct writable signer).acct 0 = x.acct 0 := rfl
    rw [show (byteArrayReadU64 (x.acct 0).data 232) =
      byteArrayReadU64 ((withAccount x 4 key acct writable signer).acct 0).data 232 by rw [this]]
    exact (Except.ok.inj read).symm
  subst word
  rw [whirl]
  rfl

/-- The same for the first leg of a `RefreshHop`. -/
theorem whirlpool_fourth_not_read_hop (time : UInt64) (x : Query.Inputs (Fin 10)) (key : Pubkey) (acct : ChainAcct)
    (writable signer : Bool) (whirl : venueIn (byteArrayReadU64 (x.acct 0).data 232) Venue.first = Venue.whirlpool) :
    (readRefreshHop time).eval (withAccount x 4 key acct writable signer) = (readRefreshHop time).eval x := by
  rw [readRefreshHop_steps, readRefreshHop_steps]
  refine bind_same rfl fun _ _ => bind_same rfl fun _ _ => bind_same rfl fun _ _ => bind_same rfl fun _ _ =>
    bind_same rfl fun _ _ => bind_same rfl fun venues read => bind_same ?_ fun _ _ => rfl
  have word : venues = byteArrayReadU64 (x.acct 0).data 232 := (Except.ok.inj read).symm
  subst word
  rw [whirl]
  rfl

/-- The same for the hop's leg. -/
theorem whirlpool_eighth_not_read_hop (time : UInt64) (x : Query.Inputs (Fin 10)) (key : Pubkey) (acct : ChainAcct)
    (writable signer : Bool) (whirl : venueIn (byteArrayReadU64 (x.acct 0).data 232) Venue.second = Venue.whirlpool) :
    (readRefreshHop time).eval (withAccount x 8 key acct writable signer) = (readRefreshHop time).eval x := by
  rw [readRefreshHop_steps, readRefreshHop_steps]
  refine bind_same rfl fun _ _ => bind_same rfl fun _ _ => bind_same rfl fun _ _ => bind_same rfl fun _ _ =>
    bind_same rfl fun _ _ => bind_same rfl fun venues read => bind_same rfl fun _ _ => bind_same ?_ fun _ _ => rfl
  have word : venues = byteArrayReadU64 (x.acct 0).data 232 := (Except.ok.inj read).symm
  subst word
  rw [whirl]
  rfl

end PerpUpG0004.PriceBound
