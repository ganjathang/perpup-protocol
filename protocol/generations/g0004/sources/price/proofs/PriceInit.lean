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

/-- The data of `Init` and `InitHop`: 24 bytes, of which bytes 2 to 7 are zero. `unit` is byte 1, and `params` are the
two words behind, within the bounds that `paramsFit` names. -/
structure Asked (ix : ByteArray) (unit : UInt64) (params : Params) : Prop where
  size : UInt64.ofNat ix.size = 24
  rest : byteArrayReadU64 ix 0 >>> 16 = 0
  unit_is : unit = (byteArrayReadU64 ix 0 >>> 8) &&& 0xFF
  timing : params.timing = byteArrayReadU64 ix 8
  counts : params.counts = byteArrayReadU64 ix 16
  fit : paramsFit params = true

theorem initData_ok {n : Nat} {x : Inputs (Fin n)} {u : UInt64} {params : Params}
    (h : (initData (n := n)).eval x = .ok (u, params)) : Asked x.ix u params := by
  unfold initData at h
  query_ok [Query.arg] at h
  obtain ⟨size, rest, fit, same⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
  exact ⟨size, rest, rfl, rfl, rfl, fit⟩

/-- The pool data names `base` and `quote` as its two mints, with their decimals. `flag` is 1 if `base` is on the pc
side, and 0 if it is on the coin side. -/
def Sides (pool : ByteArray) (base quote : Pubkey) (flag dec quoteDec : UInt64) : Prop :=
  (flag = 0 ∧ byteArrayReadPubkey pool 400 = base ∧ byteArrayReadPubkey pool 432 = quote ∧
    byteArrayReadU64 pool 32 = dec ∧ byteArrayReadU64 pool 40 = quoteDec) ∨
  (flag = 1 ∧ byteArrayReadPubkey pool 432 = base ∧ byteArrayReadPubkey pool 400 = quote ∧
    byteArrayReadU64 pool 40 = dec ∧ byteArrayReadU64 pool 32 = quoteDec)

theorem sides {pool : ByteArray} {base quote : Pubkey} {quoteDec : UInt64}
    (pair : base = byteArrayReadPubkey pool 400 ∧ byteArrayReadPubkey pool 432 = quote ∨
      base = byteArrayReadPubkey pool 432 ∧ byteArrayReadPubkey pool 400 = quote)
    (other : pick (decide (base = byteArrayReadPubkey pool 432)) (byteArrayReadU64 pool 32) (byteArrayReadU64 pool 40) =
      quoteDec) :
    Sides pool base quote (pick (decide (base = byteArrayReadPubkey pool 432)) 1 0)
      (pick (decide (base = byteArrayReadPubkey pool 432)) (byteArrayReadU64 pool 40) (byteArrayReadU64 pool 32))
      quoteDec := by
  by_cases pc : base = byteArrayReadPubkey pool 432
  · rw [decide_eq_true pc] at other ⊢
    refine .inr ⟨rfl, pc.symm, ?_, rfl, other⟩
    rcases pair with ⟨coin, quote_⟩ | ⟨_, quote_⟩
    · rw [← coin, pc, quote_]
    · exact quote_
  · rw [decide_eq_false pc] at other ⊢
    rcases pair with ⟨coin, quote_⟩ | ⟨pc', _⟩
    · exact .inl ⟨rfl, coin.symm, quote_, rfl, other⟩
    · exact absurd pc' pc

/-- What the first five accounts behind the price account are at `Init`: a pool with its own vaults and LP mint, whose
two mints are the base mint, account 5, and `quote`. `b` names them and holds the parameters. -/
structure FirstPool {n : Nat} (x : Inputs (Fin (n + 6))) (time : UInt64) (quote : Pubkey) (quoteDec flag : UInt64)
    (b : Bound) (p : PoolSeen) : Prop where
  asked : Asked x.ix b.unitByte b.params
  pool : PoolIs x 1 2 3 4 time p
  poolA : b.poolA = x.key 1
  mint : b.mint = x.key 5
  mintToken : (x.acct 5).owner = Ids.TOKEN
  mintState : byteArrayRead (x.acct 5).data 45 = 1
  sides : Sides (x.acct 1).data (x.key 5) quote flag b.dec quoteDec
  decimals : (byteArrayRead (x.acct 5).data 44).toUInt64 = b.dec
  exponent : exponentFits b.dec (biasedWord b.unitByte) = true

theorem readInit_ok {x : Inputs (Fin 6)} {b : Bound} {p : PoolSeen} {time : UInt64}
    (h : (readInit time).eval x = .ok (b, p)) :
    FirstPool (n := 0) x time Ids.USDC 6 b.flags b p ∧ b.kind = 0 ∧ b.poolB = ⟨0, 0, 0, 0⟩ := by
  unfold readInit at h
  rw [Query.query_bind] at h
  obtain ⟨⟨u, params⟩, data, h⟩ := h
  query_ok [keyEqConst, pubkeyFieldEqConst, readKey] at h
  obtain ⟨q, pool, pair, token, state, other, dec, fits, same⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
  exact ⟨⟨initData_ok data, readPool_ok pool, rfl, rfl, token, state, sides pair other, dec, fits⟩, rfl, rfl⟩

theorem flag_up (c : Bool) : pick c 2 0 = pick c 1 0 <<< 1 := by
  cases c
  all_goals rfl

theorem readInitHop_ok {x : Inputs (Fin 10)} {b : Bound} {p q : PoolSeen} {time : UInt64}
    (h : (readInitHop time).eval x = .ok (b, p, q)) :
    ∃ first hop, FirstPool (n := 4) x time Ids.WSOL 9 first b p ∧ PoolIs x 6 7 8 9 time q ∧
      Sides (x.acct 6).data Ids.WSOL Ids.USDC hop 9 6 ∧ b.flags = first ||| (hop <<< 1) ∧ b.kind = 1 ∧
      b.poolB = x.key 6 ∧ x.key 5 ≠ Ids.USDC ∧ x.key 5 ≠ Ids.WSOL := by
  unfold readInitHop at h
  rw [Query.query_bind] at h
  obtain ⟨⟨u, params⟩, data, h⟩ := h
  query_ok [keyEqConst, pubkeyFieldEqConst, readKey] at h
  obtain ⟨p', pool, q', hopPool, pair, ⟨notUsdc, notSol⟩, hopPair, token, state, other, ⟨hopDec, hopOther⟩, dec, fits,
    same⟩ := h
  obtain ⟨rfl, both⟩ := Prod.mk.inj same
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj both
  have turn : decide (Ids.WSOL = byteArrayReadPubkey (x.acct 6).data 432) =
      decide (byteArrayReadPubkey (x.acct 6).data 432 = Ids.WSOL) := decide_eq_decide.mpr eq_comm
  have hop := sides (base := Ids.WSOL) (quote := Ids.USDC) (quoteDec := 6) (hopPair.imp (fun h => ⟨h.1.symm, h.2⟩)
    (fun h => ⟨h.1.symm, h.2⟩)) (turn ▸ hopOther)
  rw [turn, show pick (decide (byteArrayReadPubkey (x.acct 6).data 432 = Ids.WSOL))
    (byteArrayReadU64 (x.acct 6).data 40) (byteArrayReadU64 (x.acct 6).data 32) = 9 from hopDec] at hop
  refine ⟨_, _, ⟨initData_ok data, readPool_ok pool, rfl, rfl, token, state, sides pair other, dec, fits⟩,
    readPool_ok hopPool, hop, ?_, rfl, rfl, by simpa using notUsdc, by simpa using notSol⟩
  exact congrArg (_ ||| ·) (flag_up _)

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
      (232, b.unitByte), (256, b.look.reserve), (264, b.look.hopReserve), (272, b.look.burnedBps), (288, 3),
      (216, b.look.spot)] : Contract.Words) := rfl

/-- The words of a new pool account as a look reads them. `price` to `signedSlot`, `gap`, `span`, `calm` and `settled`
are not written, but for the low half of `publishTime`, which the exponent's word clears: they are what the new account
held, which is zero (`PriceBound.lean`). -/
theorem state_after_init (a : ByteArray) (size : a.size = 304) (slot time : UInt64) (b : Bound) :
    stateOf (applyWordsBytes a (initWrites slot time b).words) =
      { stateOf a with
        state := b.kind ||| (b.flags <<< 8) ||| (b.dec <<< 16)
        mark := b.look.spot, pending := b.look.spot, pendingSlot := slot, pendingTime := time
        timing := b.params.timing, counts := b.params.counts, unitWord := b.unitByte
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
