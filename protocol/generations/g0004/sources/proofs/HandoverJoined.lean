/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The money of a market start from the curve's escrows to the pool (`graduate_joined`): what `handover_conserves` says about the
  Curve's `handover` and what `graduate_vault_delta` says about the Wrapper's `graduate`, in one statement from the entry of an
  accepted `graduate` to its end.

  The two programs meet in one call. That this call ran the Curve's `handover` on the accounts as they stood in the Wrapper's
  memory, and that the Wrapper got back what it left, is one premise, `Ran`. It speaks about the states `n` and `a` right before
  and after the call, which the run determines (`Cut`). HandoverJoinedChecks.lean evaluates it, with the other premises, in an
  accepted run whose call is answered by the Curve's own function.
-/
import PerpUpG0004.EntryProofs
import PerpUpG0004.HandoverMoney

set_option autoImplicit false
set_option maxRecDepth 4000

namespace PerpUpG0004.HandoverJoined

open LeanSVM LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.CallFrame PerpUpG0004.GraduationMoney
  PerpUpG0004.EntryProofs
open PerpUpG0004.GraduationProofs (held)
open PerpUpG0004.HandoverMoney (nth written Paying supplyAt)
open PerpUpG0004.Curve (handover Tok.amount Mint.supply tokenSize mintSize Crv.target Crv.reserve Crv.pot Crv.poolPart Crv.kind Crv.feeBps curveSize)
open PerpUpG0004.Wrapper (callHandover tokenAmount Mkt.buffer Pfl.capital)

/-! ### The run, with the state before the call -/

/-- **An accepted run of `graduate`,** cut before and after its call of the Curve's `handover`: in `n` the Wrapper is about to make
    the call, in `a` it has returned. The parts are the program's own statements, so neither state is a choice. -/
structure Cut (arr data program ctx values clock c : UInt64) (s n a t : SvmState) : Prop where
  before : ∃ m c', toChecked arr data program s = .ok (ctx, values, clock, c') m ∧ toCall arr ctx m = .ok c n
  call : callHandover ctx arr n = .ok () a
  after : afterHandover arr ctx values clock c a = .ok () t

theorem cut {arr data program : UInt64} {u : Unit} {s t : SvmState} (h : Wrapper.graduate arr data program s = .ok u t) :
    ∃ (ctx values clock c : UInt64) (n a : SvmState), Cut arr data program ctx values clock c s n a t := by
  rw [graduate_split, handover_split] at h
  simp only [bind_assoc, pure_bind] at h
  obtain ⟨⟨ctx, values, clock, c'⟩, m, first, h⟩ := bind_ok.mp h
  obtain ⟨c, n, calls, h⟩ := bind_ok.mp h
  obtain ⟨_, a, call, after⟩ := bind_ok.mp h
  exact ⟨ctx, values, clock, c, n, a, ⟨m, c', first, calls⟩, call, after⟩

theorem Cut.run {arr data program ctx values clock c : UInt64} {s n a t : SvmState}
    (r : Cut arr data program ctx values clock c s n a t) :
    GraduationRun arr data program ctx values clock c s a t := by
  obtain ⟨m, c', first, calls⟩ := r.before
  refine ⟨?_, r.after⟩
  rw [handover_split]
  exact bind_ok.mpr ⟨_, m, first, bind_ok.mpr ⟨c, n, calls, bind_ok.mpr ⟨(), a, r.call, pure_ok.mpr ⟨rfl, rfl⟩⟩⟩⟩

/-! ### The premise about the call -/

/-- The account at `x` in the memory `s` stands at `y` in the memory `t`: the same key, owner and length of the data, and the same
    data as far as that length goes. Flags and lamports are left out. -/
structure Shown (x : UInt64) (s : SvmState) (y : UInt64) (t : SvmState) : Prop where
  key : readPubkey t (y + 8) = readPubkey s (x + 8)
  owner : readPubkey t (y + 40) = readPubkey s (x + 40)
  length : t.readU64 (y + 80) = s.readU64 (x + 80)
  data : ∀ i < (s.readU64 (x + 80)).toNat, t.mem (y + 88 + UInt64.ofNat i) = s.mem (x + 88 + UInt64.ofNat i)

/-- A word of the data that lies within its length. -/
theorem Shown.word {x y o : UInt64} {s t : SvmState} (h : Shown x s y t) (l : o.toNat + 8 ≤ (s.readU64 (x + 80)).toNat) :
    t.readU64 (y + 88 + o) = s.readU64 (x + 88 + o) := by
  have big := (s.readU64 (x + 80)).toBitVec.isLt
  have e (k : Nat) (lk : k < 8) : t.mem (y + 88 + o + UInt64.ofNat k) = s.mem (x + 88 + o + UInt64.ofNat k) := by
    have q : UInt64.ofNat (o.toNat + k) = o + UInt64.ofNat k := by
      rw [UInt64.ofNat_add, UInt64.ofNat_toNat]
    have := h.data (o.toNat + k) (by omega)
    rwa [q, ← UInt64.add_assoc, ← UInt64.add_assoc] at this
  have e0 := e 0 (by decide); have e1 := e 1 (by decide); have e2 := e 2 (by decide); have e3 := e 3 (by decide)
  have e4 := e 4 (by decide); have e5 := e 5 (by decide); have e6 := e 6 (by decide); have e7 := e 7 (by decide)
  simp only [SvmState.readU64, SvmState.readU32, UInt64.add_assoc] at *
  simp only [UInt64.reduceAdd, UInt64.reduceOfNat, UInt64.add_zero] at *
  rw [e0, e1, e2, e3, e4, e5, e6, e7]

/-- The position in the list of `graduate` of the account that the Curve's `handover` gets at position `j`. -/
def seat (j : UInt64) : UInt64 := given.getD j.toNat 0

/-- The byte of the Curve's `handover`. `handover_order` in SentOrders.lean: the Curve's dispatcher runs it for this byte, and the
    Wrapper's call runs the same if every call is refused whose data are empty or begin with another one. -/
def handoverOp : UInt8 := 30

/-- **The Curve's `handover` ran for the call.** `n` and `a` are the Wrapper's states right before and after the call, `list` its
    accounts and `data` its instruction data. The Curve's function was accepted from `x` to `y`, and
    * the program that ran is account 23, and it got the ten bytes that the Wrapper sends: `handoverOp`, the version and the bump of the pool;
    * it found each of the fifteen accounts as it stood in `n`;
    * `a` has the six accounts that it may write as it left them in `y`;
    * it began with its accounts laid out as `handover_conserves` needs them, and their lengths recorded;
    * the Token program, which it called, left the lengths of the five accounts that it may write as they were.
    The runtime, the loader and the program's entry point guarantee the first four, if the bytes deployed at that address do what
    this function does, and the Token program the last. None of it is proved here. -/
structure Ran (list data : UInt64) (n a : SvmState) (arr ix id : UInt64) (space : UInt64 → Nat) (x y : SvmState) : Prop where
  run : handover arr ix id x = .ok () y
  program : readPubkey x id = readPubkey n (n.readU64 (list + 8 * 23) + 8)
  sent : x.readU8 ix = handoverOp ∧ x.readU64 (ix + 1) = n.readU64 (data + 1) ∧ x.readU8 (ix + 9) = n.readU8 (data + Wrapper.Bump.pool)
  found : ∀ j : UInt64, j.toNat < 15 → Shown (n.readU64 (list + 8 * seat j)) n (nth x arr j) x
  left : ∀ j ∈ 0 :: written, Shown (nth x arr j) y (n.readU64 (list + 8 * seat j)) a
  laid : Paying x arr
  room : 101000 ≤ x.stackSp.toNat
  spaced : Spaced space x arr 15
  lengths : Lengths space x arr 15
  sizes : ∀ j ∈ written, y.readU64 (nth x arr j + 80) = x.readU64 (nth x arr j + 80)

/-! ### From the escrows to the pool -/

/-- What the statement needs of the accounts at the entry of `graduate`, beside `Start` and `Recorded`: the vault has none of the
    keys of the accounts that the Curve's `handover` may write, the curve record none of those that the Token program may write in
    it, and the share mint none of those that may be written before the call. The two escrows are long enough for a token account,
    and the share mint for a mint. -/
structure Parties (s : SvmState) (arr : UInt64) : Prop where
  vault : ∀ j ∈ paying, readPubkey s (s.readU64 (arr + 8 * 11) + 8) ≠ readPubkey s (s.readU64 (arr + 8 * j) + 8)
  curve : ∀ j ∈ [(8 : UInt64), 9, 19, 25, 26],
    readPubkey s (s.readU64 (arr + 8 * 24) + 8) ≠ readPubkey s (s.readU64 (arr + 8 * j) + 8)
  mint : ∀ j ∈ begun, readPubkey s (s.readU64 (arr + 8 * 9) + 8) ≠ readPubkey s (s.readU64 (arr + 8 * j) + 8)
  escrows : ∀ j ∈ [(25 : UInt64), 26], tokenSize ≤ s.readU64 (s.readU64 (arr + 8 * j) + 80)
  shares : mintSize ≤ s.readU64 (s.readU64 (arr + 8 * 9) + 80)

/-- The length word of an account that is as it was. -/
theorem same_length {x : UInt64} {s t : SvmState} (h : Same x s t) (a : Account x) : t.readU64 (x + 80) = s.readU64 (x + 80) := by
  have big := a.2
  have e : (x + 80).toNat = x.toNat + 80 := plus (by simp; omega)
  exact read64_same (by omega) fun b y z => h b ⟨by omega, by omega, by omega⟩

theorem seats : ∀ j : UInt64, j.toNat < 15 → (seat j).toNat < 29 := by
  intro j l
  have all : ∀ k : Fin 15, (given.getD k.val 0).toNat < 29 := by decide
  exact all ⟨j.toNat, l⟩

/-- A byte of the data of an account that is as it was. -/
theorem same_byte {x o : UInt64} {s t : SvmState} (h : Same x s t) (a : Account x) (l : o.toNat ≤ 4096) :
    t.mem (x + 88 + o) = s.mem (x + 88 + o) := by
  have big := a.2
  have e1 : (x + 88).toNat = x.toNat + 88 := plus (by simp; omega)
  have e : (x + 88 + o).toNat = x.toNat + 88 + o.toNat := by rw [plus (by omega), e1]
  exact h _ ⟨by omega, by omega, by omega⟩

/-- **The money of a market start, from the curve's escrows to the pool.** An accepted `graduate` runs from `s` to `t`. The curve
    record, account 24, names at the entry a reserve `R`, and its buffer, pot and part of the pool are together `K`. `X` is what
    pot and part of the pool add to the capital: both, but no more than the supply above the target. The Curve's `handover` ran for
    the Wrapper's call (`Ran`). Then, with every account the one that the list named in `s`:
    * the supply was at least the target;
    * the curve's reserve escrow ends with exactly `R` less and its fee escrow with exactly `K` less than at the entry, and the
      supply of the share mint is what it was;
    * both receivers had no data at the entry, held exactly `R + X` and `K - X` when the call returned, and the buffer receiver
      ends empty;
    * Core's vault ends with its balance at the entry and what the two receivers held, the sums in 64-bit arithmetic;
    * the pool's capital in Core is the paid capital, exactly `R + X`, and the market's buffer is more than when the call returned
      by what the buffer receiver held.
    The market's buffer is not compared with the entry: before the `handover` the Adapter's `Crank` gets the market as writable, and
    anybody may have paid into the buffer of a reserved market. Nor is it said that the reserve receiver ends empty. What is
    said about `t` is about the words in memory where these fields lie. That the vault, the portfolio, the market and the
    buffer receiver are still long enough for them at the end is not said. -/
theorem graduate_joined {arr data program ctx values clock c ix id arr' : UInt64} {space : UInt64 → Nat} {s n a t x y : SvmState}
    (r : Cut arr data program ctx values clock c s n a t) (e : Start s arr) (lens : Recorded s arr 29) (who : Parties s arr)
    (ran : Ran arr data n a arr' ix id space x y) :
    let crv := s.readU64 (arr + 8 * 24)
    let R := s.readU64 (crv + 88 + Crv.reserve)
    let K := CurveRecord.kept s crv
    let X := min (min (CurveRecord.at_ s crv Crv.pot + CurveRecord.at_ s crv Crv.poolPart) (HandoverMoney.capitalNat s crv))
      ((held s arr 9 Mint.supply).toNat - (s.readU64 (crv + 88 + Crv.target)).toNat)
    (s.readU64 (crv + 88 + Crv.target)).toNat ≤ (held s arr 9 Mint.supply).toNat ∧
      (later s t arr 25 tokenAmount).toNat + R.toNat = (held s arr 25 tokenAmount).toNat ∧
      (later s t arr 26 tokenAmount).toNat + K = (held s arr 26 tokenAmount).toNat ∧
      later s t arr 9 Mint.supply = held s arr 9 Mint.supply ∧
      s.readU64 (s.readU64 (arr + 8 * 8) + 80) = 0 ∧ s.readU64 (s.readU64 (arr + 8 * 19) + 80) = 0 ∧
      (later s a arr 8 tokenAmount).toNat = R.toNat + X ∧ (later s a arr 19 tokenAmount).toNat + X = K ∧
      later s t arr 19 tokenAmount = 0 ∧
      later s t arr 11 tokenAmount = held s arr 11 tokenAmount + (later s a arr 8 tokenAmount + later s a arr 19 tokenAmount) ∧
      (later s t arr 15 Pfl.capital).toNat = R.toNat + X ∧
      later s t arr 12 Mkt.buffer = later s a arr 12 Mkt.buffer + later s a arr 19 tokenAmount := by
  intro crv R K X
  obtain ⟨m, c', first, calls⟩ := r.before
  have g := reached_at e.toLaid first calls r.call
  obtain ⟨z1, z2, w1, w2, -, w3, w4, w5, w6⟩ := graduate_vault_delta r.run e lens who.vault
  have rule := housed_slots e.accounts.input e.spaced lens.lengths
  have small : ∀ i ∈ opened, i.toNat < 29 := of_seats (by decide)
  have within_ := rule.sub (at_slots (l := opened) small)
  have name (i : UInt64) (li : i.toNat < 29) := e.accounts.same g.opening.frame i li
  have acc_ (i : UInt64) (li : i.toNat < 29) : Account (s.readU64 (arr + 8 * i)) := e.accounts.input.acc i li
  have key (i : UInt64) (li : i.toNat < 29) :
      readPubkey n (s.readU64 (arr + 8 * i) + 8) = readPubkey s (s.readU64 (arr + 8 * i) + 8) :=
    g.opening.frame.key (acc_ i li) (fun y ⟨j, mj, q⟩ => by rw [q]; exact e.spaced j i (small j mj) li) within_
  -- up to the call
  have to_n (i : UInt64) (li : i.toNat < 29) (no : i ∉ opened) : Same (s.readU64 (arr + 8 * i)) s n :=
    g.opening.frame.keeps _ (acc_ i li) (e.accounts.outside e.spaced opened i li no small) within_
  have n24 := to_n 24 (by decide) (by decide)
  have n25 := to_n 25 (by decide) (by decide)
  have n26 := to_n 26 (by decide) (by decide)
  have n9 : Same (s.readU64 (arr + 8 * 9)) s n :=
    g.opening.spares _ _ (acc_ 9 (by decide)) (fun y ⟨j, mj, q⟩ => by rw [q]; exact e.spaced j 9 (small j mj) (by decide)) within_
      fun y ⟨j, mj, q⟩ => by rw [q]; exact who.mint j mj
  -- after the call
  have an := e.accounts.keep g.opening.frame
  have names (i : UInt64) (li : i.toNat < 29) : a.readU64 (arr + 8 * i) = s.readU64 (arr + 8 * i) :=
    (an.same g.handing.frame i li).trans (name i li)
  obtain ⟨-, rule_a⟩ := g.housed e.toLaid rule
  obtain ⟨-, -, -, -, -, -, -, -, rest, -, -⟩ := graduate_words r.after g.entered (e.spaced.of names) fun i li => by
    rw [names i li]; exact rule_a.sized _ ⟨i, li, rfl⟩
  have to_t (i : UInt64) (li : i.toNat < 29) (no : i ∉ moved) : Same (s.readU64 (arr + 8 * i)) a t :=
    rest _ (acc_ i li) fun j mj => by
      rw [names j (moved_small j mj)]
      exact ⟨fun q => no (e.accounts.distinct j i (moved_small j mj) li q ▸ mj), e.spaced j i (moved_small j mj) li⟩
  -- the call
  have at_ (j i : UInt64) (lj : j.toNat < 15) (li : i.toNat < 29) (q : seat j = i) :
      Shown (s.readU64 (arr + 8 * i)) n (nth x arr' j) x := by
    have h := ran.found j lj
    rwa [q, name i li] at h
  have back (j i : UInt64) (mj : j ∈ 0 :: written) (li : i.toNat < 29) (q : seat j = i) :
      Shown (nth x arr' j) y (s.readU64 (arr + 8 * i)) a := by
    have h := ran.left j mj
    rwa [q, name i li] at h
  have f0 := at_ 0 24 (by decide) (by decide) (by decide)
  have f4 := at_ 4 25 (by decide) (by decide) (by decide)
  have f5 := at_ 5 26 (by decide) (by decide) (by decide)
  have f6 := at_ 6 9 (by decide) (by decide) (by decide)
  have f7 := at_ 7 8 (by decide) (by decide) (by decide)
  have f8 := at_ 8 19 (by decide) (by decide) (by decide)
  have others : ∀ j ∈ written, readPubkey x (nth x arr' 0 + 8) ≠ readPubkey x (nth x arr' j + 8) := by
    intro j mj
    simp only [written, List.mem_cons, List.not_mem_nil, or_false] at mj
    rcases mj with rfl | rfl | rfl | rfl | rfl
    · rw [f0.key, f4.key, key 24 (by decide), key 25 (by decide)]; exact who.curve 25 (by decide)
    · rw [f0.key, f5.key, key 24 (by decide), key 26 (by decide)]; exact who.curve 26 (by decide)
    · rw [f0.key, f6.key, key 24 (by decide), key 9 (by decide)]; exact who.curve 9 (by decide)
    · rw [f0.key, f7.key, key 24 (by decide), key 8 (by decide)]; exact who.curve 8 (by decide)
    · rw [f0.key, f8.key, key 24 (by decide), key 19 (by decide)]; exact who.curve 19 (by decide)
  obtain ⟨px, above, p7, p4, p8, p5, p6, -⟩ := HandoverMoney.handover_conserves ran.run ran.laid ran.room ran.spaced ran.lengths others
  obtain ⟨l7, l8⟩ := HandoverMoney.receivers_sized ran.run ran.laid ran.room
  -- lengths
  have n165 : tokenSize.toNat = 165 := rfl
  have n82 : mintSize.toNat = 82 := rfl
  have q24 := (same_length n24 (acc_ 24 (by decide))).trans g.checked.curveMark.1
  have q25 := UInt64.le_iff_toNat_le.mp (who.escrows 25 (by decide))
  have q26 := UInt64.le_iff_toNat_le.mp (who.escrows 26 (by decide))
  have q9 := UInt64.le_iff_toNat_le.mp who.shares
  rw [← same_length n25 (acc_ 25 (by decide))] at q25
  rw [← same_length n26 (acc_ 26 (by decide))] at q26
  rw [← same_length n9 (acc_ 9 (by decide))] at q9
  have s4 := (ran.sizes 4 (by decide)).trans f4.length
  have s5 := (ran.sizes 5 (by decide)).trans f5.length
  have s6 := (ran.sizes 6 (by decide)).trans f6.length
  have s7 := (ran.sizes 7 (by decide)).trans l7
  have s8 := (ran.sizes 8 (by decide)).trans l8
  -- the words that the Curve read
  have reserve : x.readU64 (nth x arr' 0 + 88 + Crv.reserve) = R :=
    (f0.word (by rw [q24]; decide)).trans (n24.word (acc_ 24 (by decide)) (by decide))
  have counter (o : UInt64) (l : o.toNat + 8 ≤ 688) : x.readU64 (nth x arr' 0 + 88 + o) = s.readU64 (crv + 88 + o) :=
    (f0.word (by rw [q24, show curveSize.toNat = 688 from rfl]; exact l)).trans (n24.word (acc_ 24 (by decide)) (by omega))
  have counted (o : UInt64) (l : o.toNat + 8 ≤ 688) : CurveRecord.at_ x (nth x arr' 0) o = CurveRecord.at_ s crv o :=
    congrArg UInt64.toNat (counter o l)
  have kinded : x.readU8 (nth x arr' 0 + 88 + Crv.kind) = s.readU8 (crv + 88 + Crv.kind) := by
    have there : x.mem (nth x arr' 0 + 88 + Crv.kind) = n.mem (s.readU64 (arr + 8 * 24) + 88 + Crv.kind) :=
      f0.data 14 (by rw [q24, show curveSize.toNat = 688 from rfl]; decide)
    exact there.trans (same_byte n24 (acc_ 24 (by decide)) (by decide))
  have capital : HandoverMoney.capitalNat x (nth x arr' 0) = HandoverMoney.capitalNat s crv := by
    unfold HandoverMoney.capitalNat
    rw [kinded, counter Crv.target (by decide), counter Crv.feeBps (by decide), counted Crv.pot (by decide),
      counted Crv.poolPart (by decide)]
  have whole : CurveRecord.kept x (nth x arr' 0) = K := by
    unfold CurveRecord.kept
    rw [counted _ (by decide), counted _ (by decide), counted _ (by decide)]; rfl
  have o64 : Tok.amount.toNat = 64 := rfl
  have w64 : tokenAmount.toNat = 64 := rfl
  have o36 : Mint.supply.toNat = 36 := rfl
  have h4 : HandoverMoney.held x (nth x arr' 4) = held s arr 25 tokenAmount := by
    unfold HandoverMoney.held
    exact (f4.word (by omega)).trans (n25.word (acc_ 25 (by decide)) (by decide))
  have h5 : HandoverMoney.held x (nth x arr' 5) = held s arr 26 tokenAmount := by
    unfold HandoverMoney.held
    exact (f5.word (by omega)).trans (n26.word (acc_ 26 (by decide)) (by decide))
  have h6 : supplyAt x (nth x arr' 6) = held s arr 9 Mint.supply :=
    (f6.word (by omega)).trans (n9.word (acc_ 9 (by decide)) (by decide))
  -- the words that it left
  have t4 : later s t arr 25 tokenAmount = HandoverMoney.held y (nth x arr' 4) := by
    unfold HandoverMoney.held
    exact ((to_t 25 (by decide) (by decide)).word (acc_ 25 (by decide)) (by decide)).trans
      ((back 4 25 (by decide) (by decide) (by decide)).word (by rw [s4]; omega))
  have t5 : later s t arr 26 tokenAmount = HandoverMoney.held y (nth x arr' 5) := by
    unfold HandoverMoney.held
    exact ((to_t 26 (by decide) (by decide)).word (acc_ 26 (by decide)) (by decide)).trans
      ((back 5 26 (by decide) (by decide) (by decide)).word (by rw [s5]; omega))
  have t6 : later s t arr 9 Mint.supply = supplyAt y (nth x arr' 6) :=
    ((to_t 9 (by decide) (by decide)).word (acc_ 9 (by decide)) (by decide)).trans
      ((back 6 9 (by decide) (by decide) (by decide)).word (by rw [s6]; omega))
  have a7 : later s a arr 8 tokenAmount = HandoverMoney.held y (nth x arr' 7) := by
    unfold HandoverMoney.held
    exact (back 7 8 (by decide) (by decide) (by decide)).word (by rw [s7]; decide)
  have a8 : later s a arr 19 tokenAmount = HandoverMoney.held y (nth x arr' 8) := by
    unfold HandoverMoney.held
    exact (back 8 19 (by decide) (by decide) (by decide)).word (by rw [s8]; decide)
  rw [reserve] at p7 p4
  rw [h6, counter _ (by decide)] at above
  rw [h6, counted _ (by decide), counted _ (by decide), capital, counter _ (by decide)] at px
  rw [whole] at p8 p5
  rw [px] at p7 p8
  have e7 := w1.symm
  have e8 := w2.symm
  rw [e7, e8] at w4
  rw [e8] at w5
  rw [e7] at w6
  exact ⟨above, by rw [t4, ← h4]; exact p4, by rw [t5, ← h5]; exact p5, t6.trans (p6.trans h6), z1, z2, by rw [a7]; exact p7,
    by rw [a8]; exact p8, w3, w4, by rw [w6, a7]; exact p7, w5⟩

end PerpUpG0004.HandoverJoined
