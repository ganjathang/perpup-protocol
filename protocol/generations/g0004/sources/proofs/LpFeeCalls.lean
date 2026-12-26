/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The calls to Core that a fee settlement is made of, and the refresh of the pool's portfolio, each on its own: the order
  that goes out, with its accounts and its amount, and which accounts it leaves as they were. What the order leaves alone
  follows from the accounts that it names as writable (`CallRules.Frames`); nothing else is assumed about Core.
-/
import PerpUpG0004.LpCollected
import PerpUpG0004.Wrapper.LpSettle

set_option autoImplicit false

namespace PerpUpG0004.LpFeeCalls

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0004.Wrapper PerpUpG0004.LpSteps
open PerpUpG0004.CallRules (Frames frames_call Steady steady_called placed_writes)
open PerpUpG0004.CallFrame (Sized Same)

instance (e i a : UInt64) (w g : UInt8) : Silent (entry e i a w g) := by silent [entry]
instance (a i : UInt64) : Silent (keyAt a i) := by silent [keyAt]
instance (a i : UInt64) : Silent (dataAt a i) := by silent [dataAt]
instance (b k t o a : UInt64) : Silent (collateralCall b k t o a) := by silent [collateralCall]
instance (b k t o a : UInt64) : Silent (payoutCall b k t o a) := by silent [payoutCall]
instance (s p : UInt64) : Silent (poolSigns s p) := by silent [poolSigns]
instance (a : UInt64) : Silent (capital a) := by silent [capital]

/-! ### The pool block -/

/-- The account that the word at position `i` of the pool block names. -/
abbrev acct (s : SvmState) (block i : UInt64) : UInt64 := s.readU64 (block + 8 * i)

/-- The positions that a fee settlement and a refresh use: all but the share mint (1), the price account (4) and the mint
    reference (12), which the instruction `SettleFees` leaves unset. -/
def used : List UInt64 := [0, 2, 3, 5, 6, 7, 8, 9, 10, 11]

/-- The pool block lies in the used stack, and the accounts at the used positions are one and the same or lie apart. -/
structure Block (s : SvmState) (block : UInt64) : Prop where
  low : s.stackSp.toNat ≤ block.toNat
  high : block.toNat + 104 ≤ ACC_MEM_LO.toNat
  acc : ∀ i ∈ used, Account (acct s block i)
  apart : ∀ i ∈ used, ∀ j ∈ used, Aside (acct s block i) (acct s block j)

theorem used_small : ∀ i ∈ used, i.toNat < 13 := by
  intro i m
  simp only [used, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem slot {block : UInt64} (h : block.toNat + 104 ≤ ACC_MEM_LO.toNat) {i : UInt64} (l : i.toNat < 13) : (block + 8 * i).toNat = block.toNat + 8 * i.toNat := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have e1 : (8 * i).toNat = 8 * i.toNat := by rw [UInt64.toNat_mul]; simp; omega
  rw [plus (by omega), e1]

theorem Block.same {k : Nat} {s t : SvmState} {block : UInt64} (b : Block s block) (r : Ran k s t) {i : UInt64} (l : i.toNat < 13) :
    t.readU64 (block + 8 * i) = acct s block i := by
  have h1 := b.low; have h2 := b.high; have e := slot b.high l
  exact r.r64 (by omega) (by omega)

theorem Block.keep {k : Nat} {s t : SvmState} {block : UInt64} (b : Block s block) (r : Ran k s t) : Block t block :=
  ⟨Nat.le_trans r.low b.low, b.high, fun i l => by show Account (t.readU64 (block + 8 * i)); rw [b.same r (used_small i l)]; exact b.acc i l,
    fun i l j m => by
      show Aside (t.readU64 (block + 8 * i)) (t.readU64 (block + 8 * j))
      rw [b.same r (used_small i l), b.same r (used_small j m)]
      exact b.apart i l j m⟩

/-! ### The orders. `P i` is the account at position `i` of the pool block. -/

/-- Core's order to pay `amount` out of `tokens` into the pool's capital (6). It names the pool as signer. -/
def deposits (P : UInt64 → UInt64) (tokens amount : UInt64) : Order where
  program := P Blk.core
  accounts := [(P Blk.dex, 0, 0), (P Blk.portfolio, 1, 0), (P Blk.pool, 0, 1), (tokens, 1, 0), (P Blk.quote, 0, 0), (P Blk.vault, 1, 0), (P Blk.token, 0, 0)]
  op := 6
  amount := some amount

/-- Core's order to pay `amount` out of a pot of the market into the fee escrow: ClaimReward (21) or WithdrawBuffer (25).
    It names `auth` as signer. -/
def payouts (P : UInt64 → UInt64) (auth : UInt64) (op : UInt8) (amount : UInt64) : Order where
  program := P Blk.core
  accounts := [(P Blk.dex, 0, 0), (P Blk.market, 1, 0), (auth, 0, 1), (P Blk.feeEscrow, 1, 0), (P Blk.quote, 0, 0), (P Blk.vault, 1, 0), (P Blk.token, 0, 0)]
  op := op
  amount := some amount

/-- Core's order to refresh the pool's portfolio with its market (10). It names no signer. -/
def refreshes (P : UInt64 → UInt64) : Order where
  program := P Blk.core
  accounts := [(P Blk.dex, 0, 0), (P Blk.portfolio, 1, 0), (P Blk.market, 1, 0)]
  op := 10
  amount := none

/-! ### What an order leaves alone -/

/-- `Named`: the order lists the account `y`. `Written`: it lists `y` as writable. -/
def Named (o : Order) (y : UInt64) : Prop := y ∈ o.accounts.map Prod.fst
def Written (o : Order) (y : UInt64) : Prop := ∃ a ∈ o.accounts, a.2.1 ≠ 0 ∧ a.1 = y

/-- What holds between `s` and `t` after a successful call of the order `o`; by itself it does not say that a call went out.
    Used stack, called programs and recorded lengths are as they were, and so are the accounts that the order does not name
    as writable, as `Frames` says, and all addresses, as `Steady` says. -/
structure Sent (size : Nat) (o : Order) (s t : SvmState) : Prop where
  ran : Ran size s t
  setting : settingOf t = settingOf s
  frames : Frames (Named o) (Written o) s t
  steady : ∀ K : UInt64 → Prop, (∀ a ∈ o.accounts, K a.1) → Steady K s t

/-- `Sent`, and the call itself with the state in which it went out. -/
theorem sends_called {α : Type} {size : Nat} {o : Order} {c : Calls} {f : SolanaM α} {s u : SvmState}
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (same : settingOf u = settingOf s) (high : ∀ a ∈ o.accounts, Account a.1)
    (h : Runs [c] (fun t => Ran size s t ∧ Spares o s t ∧ Called o size s t) f u) :
    Runs [c] (fun t => Sent size o s t ∧ Called o size s t) f u := by
  refine ⟨h.1, fun a t run => ?_⟩
  obtain ⟨ran, -, called⟩ := h.2 a t run
  have handled := (h.1.setting run).trans same
  refine ⟨⟨ran, handled, ?_, fun K sub => steady_called called handled top sub⟩, called⟩
  obtain ⟨v, ix, infos, n, seeds, q, us, placed, listing, call⟩ := called
  refine frames_call us ((call_setting call).symm.trans handled) top call listing (placed_writes placed fun a m w => ⟨a, m, w, rfl⟩)
      ?_
  rintro _ ⟨a, m, -, rfl⟩
  exact high a m

theorem sends {α : Type} {size : Nat} {o : Order} {c : Calls} {f : SolanaM α} {s u : SvmState} (top : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (same : settingOf u = settingOf s) (high : ∀ a ∈ o.accounts, Account a.1)
    (h : Runs [c] (fun t => Ran size s t ∧ Spares o s t ∧ Called o size s t) f u) : Runs [c] (Sent size o s) f u :=
  have k := sends_called top same high h
  ⟨k.1, fun a t run => (k.2 a t run).1⟩

theorem signs_ok {s pool v : UInt64} {a t : SvmState} (h : poolSigns s pool a = .ok v t) (w : s.toNat + 144 < 2 ^ 64) : Wrote s.toNat 144 a t := by
  steps [poolSigns, signerFor] at h
  obtain ⟨_, _, h1, _, _, h2, _, _, h3, -, rfl⟩ := h
  exact ((start_wrote h1 (by decide) w).also ((part_in h2 (by decide) w).also (part_in h3 (by decide) w))).also ((in64 (by decide) w).also (in64 (by decide) w))

/-- A word behind the data written so far. -/
theorem beyond {s m : SvmState} {buf i p : UInt64} {l : List Seat} {op : UInt8} {amount : UInt64} (f : Filled s m buf i 616 l)
    (c : buf.toNat + 625 ≤ p.toNat ∧ p.toNat + 8 < 2 ^ 64) : ((m.writeU8 (buf + 616) op).writeU64 (buf + 617) amount).readU64 p = s.readU64 p := by
  have e2 : (buf + 617).toNat = buf.toNat + 617 := plus (n := 617) (by simp; omega)
  have e3 : (buf + 616).toNat = buf.toNat + 616 := plus (n := 616) (by simp; omega)
  rw [(wrote64 _ (by omega)).r64 (by omega) (by omega), (wrote8 _).r64 (by omega) (by omega), f.word (by omega) (by omega)]

/-- An order of seven accounts with its amount: from the filled block to the end of the call. -/
theorem goes_out {block buf amount sg : UInt64} {op : UInt8} {l : List Seat} {v : Unit} {c : Calls} {s s0 m s2 u : SvmState} (b : Block s block)
    (us : Uses 776 s s0) (e : buf.toNat + 776 = s.stackSp.toNat) (same : settingOf u = settingOf s) (f : Filled s0 m buf 168 616 l)
    (k : writeInstruction buf (acct s block Blk.core + 8) (buf + 40) 7 (buf + 616) 9 ((m.writeU8 (buf + 616) op).writeU64 (buf + 617) amount) = .ok v s2)
    (w : Wrote (buf + 632).toNat 144 s2 u) (len : l.length = 7) (high : ∀ a ∈ l, Account a.1)
    (seen : ∀ m i, Unwritten s m → Placed ⟨acct s block Blk.core, l, op, some amount⟩ m i → c m i) :
    Runs [c] (Sent 776 ⟨acct s block Blk.core, l, op, some amount⟩ s) (sysInvokeSignedC buf (buf + 168) 7 sg 1 >>= fun rc => SolanaM.require (rc == 0) rc) u := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := b.low; have h2 := b.high
  have e4 : (buf + 632).toNat = buf.toNat + 632 := plus (n := 632) (by simp; omega)
  rw [e4] at w
  exact sends (by omega) same high ⟨(ordered_as (d1 := 617) (k := 7) (c' := c) us e (by omega) f k w len (by decide) high seen).1,
    (ordered_called (d1 := 617) (k := 7) us e (by omega) f k w len (by decide) high).2⟩

theorem collateral_ok {buf block tokens op amount : UInt64} {u : Unit} {s t : SvmState} (h : collateralCall buf block tokens op amount s = .ok u t)
    (w : buf.toNat + 776 ≤ block.toNat) (top : block.toNat + 104 ≤ ACC_MEM_LO.toNat) :
    ∃ m, Filled s m buf 168 616 (deposits (acct s block) tokens amount).accounts ∧ t = (m.writeU8 (buf + 616) op.toUInt8).writeU64 (buf + 617) amount := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  steps [collateralCall, entry, acc_ok] at h
  obtain ⟨_, _, ⟨_, _, m1, i1⟩, _, _, ⟨_, _, m2, i2⟩, _, _, ⟨_, _, m3, i3⟩, _, _, ⟨_, _, m4, i4⟩, _, _, ⟨_, _, m5, i5⟩, _, _, ⟨_, _, m6, i6⟩, _, _, ⟨_, _, m7, i7⟩, rfl⟩ := h
  have at' {l : List Seat} {v : SvmState} (f : Filled s v buf 168 616 l) (i : UInt64) (k : i.toNat < 13) : v.readU64 (block + 8 * i) = s.readU64 (block + 8 * i) := by
    have e := slot top k
    exact f.word (by omega) (by omega)
  have z : buf.toNat + 616 < 2 ^ 64 := by omega
  have f1 := (Filled.start (b := buf) (i := 168) (n := 616) (s := s)).add (c := 0) m1 i1 rfl rfl (by decide) z
  have f2 := f1.add (c := 1) m2 i2 (at' f1 _ (by decide)) rfl (by decide) z
  have f3 := f2.add (c := 2) m3 i3 (at' f2 _ (by decide)) rfl (by decide) z
  have f4 := f3.add (c := 3) m4 i4 rfl rfl (by decide) z
  have f5 := f4.add (c := 4) m5 i5 (at' f4 _ (by decide)) rfl (by decide) z
  have f6 := f5.add (c := 5) m6 i6 (at' f5 _ (by decide)) rfl (by decide) z
  exact ⟨_, f6.add (c := 6) m7 i7 (at' f6 _ (by decide)) rfl (by decide) z, rfl⟩

theorem payout_ok {buf block auth op amount : UInt64} {u : Unit} {s t : SvmState} (h : payoutCall buf block auth op amount s = .ok u t)
    (w : buf.toNat + 776 ≤ block.toNat) (top : block.toNat + 104 ≤ ACC_MEM_LO.toNat) :
    ∃ m, Filled s m buf 168 616 (payouts (acct s block) auth op.toUInt8 amount).accounts ∧ t = (m.writeU8 (buf + 616) op.toUInt8).writeU64 (buf + 617) amount := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  steps [payoutCall, entry, acc_ok] at h
  obtain ⟨_, _, ⟨_, _, m1, i1⟩, _, _, ⟨_, _, m2, i2⟩, _, _, ⟨_, _, m3, i3⟩, _, _, ⟨_, _, m4, i4⟩, _, _, ⟨_, _, m5, i5⟩, _, _, ⟨_, _, m6, i6⟩, _, _, ⟨_, _, m7, i7⟩, rfl⟩ := h
  have at' {l : List Seat} {v : SvmState} (f : Filled s v buf 168 616 l) (i : UInt64) (k : i.toNat < 13) : v.readU64 (block + 8 * i) = s.readU64 (block + 8 * i) := by
    have e := slot top k
    exact f.word (by omega) (by omega)
  have z : buf.toNat + 616 < 2 ^ 64 := by omega
  have f1 := (Filled.start (b := buf) (i := 168) (n := 616) (s := s)).add (c := 0) m1 i1 rfl rfl (by decide) z
  have f2 := f1.add (c := 1) m2 i2 (at' f1 _ (by decide)) rfl (by decide) z
  have f3 := f2.add (c := 2) m3 i3 rfl rfl (by decide) z
  have f4 := f3.add (c := 3) m4 i4 (at' f3 _ (by decide)) rfl (by decide) z
  have f5 := f4.add (c := 4) m5 i5 (at' f4 _ (by decide)) rfl (by decide) z
  have f6 := f5.add (c := 5) m6 i6 (at' f5 _ (by decide)) rfl (by decide) z
  exact ⟨_, f6.add (c := 6) m7 i7 (at' f6 _ (by decide)) rfl (by decide) z, rfl⟩

theorem deposits_same {P Q : UInt64 → UInt64} (h : ∀ i : UInt64, i.toNat < 13 → P i = Q i) (tokens amount : UInt64) :
    deposits P tokens amount = deposits Q tokens amount := by
  simp only [deposits]
  rw [h Blk.core (by decide), h Blk.dex (by decide), h Blk.portfolio (by decide), h Blk.pool (by decide), h Blk.quote (by decide), h Blk.vault (by decide),
    h Blk.token (by decide)]

theorem payouts_same {P Q : UInt64 → UInt64} (h : ∀ i : UInt64, i.toNat < 13 → P i = Q i) (auth : UInt64) (op : UInt8) (amount : UInt64) :
    payouts P auth op amount = payouts Q auth op amount := by
  simp only [payouts]
  rw [h Blk.core (by decide), h Blk.dex (by decide), h Blk.market (by decide), h Blk.feeEscrow (by decide), h Blk.quote (by decide), h Blk.vault (by decide),
    h Blk.token (by decide)]

theorem deposits_high {s : SvmState} {block tokens amount : UInt64} (b : Block s block) (g : Account tokens) :
    ∀ a ∈ (deposits (acct s block) tokens amount).accounts, Account a.1 := by
  intro a m
  simp only [deposits, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact g | exact b.acc _ (by decide)

theorem payouts_high {s : SvmState} {block auth amount : UInt64} {op : UInt8} (b : Block s block) (g : Account auth) :
    ∀ a ∈ (payouts (acct s block) auth op amount).accounts, Account a.1 := by
  intro a m
  simp only [payouts, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact g | exact b.acc _ (by decide)

/-! ### The calls -/

/-- **A deposit of the pool's capital** is one order to Core, for exactly this amount out of this token account. `c` is
    anything that holds of the order in a memory in which the accounts are those of `s`. -/
theorem deposit_runs {block tokens amount : UInt64} {s : SvmState} {c : Calls} (b : Block s block) (g : Account tokens) (room : 776 ≤ s.stackSp.toNat)
    (seen : ∀ m i, Unwritten s m → Placed (deposits (acct s block) tokens amount) m i → c m i) :
    Runs [c] (Sent 776 (deposits (acct s block) tokens amount) s) (moveCollateral block tokens 6 amount) s := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := b.low; have h2 := b.high
  unfold moveCollateral
  refine .next fun buf s0 al => .next fun _ s1 k1 => .next fun _ _ k2 => .next fun _ s2 k3 => .next fun _ _ k4 => .next fun sg u k5 => ?_
  obtain ⟨e, sp, us⟩ := alloc_ok al (by decide) room
  have n : (776 : UInt64).toNat = 776 := rfl
  have handled : settingOf u = settingOf s := (setting_ok k5).trans <| (setting_ok k4).trans <| (setting_ok k3).trans <|
      (setting_ok k2).trans <|
    (setting_ok k1).trans (setting_ok al)
  obtain ⟨m, f, rfl⟩ := collateral_ok k1 (by omega) h2
  steps [keyAt, acc_ok] at k2
  obtain ⟨rfl, rfl⟩ := k2
  obtain ⟨-, rfl⟩ := acc_ok.mp k4
  have e1 := slot h2 (i := Blk.core) (by decide)
  have e0 : (Blk.core).toNat = 11 := rfl
  rw [beyond f (by omega), b.same us.ran (by decide)] at k3
  rw [deposits_same fun i l => b.same us.ran l] at f
  have e4 : (buf + 632).toNat = buf.toNat + 632 := plus (n := 632) (by simp; omega)
  exact goes_out b us e handled f k3 (signs_ok k5 (by omega)) rfl (deposits_high (amount := amount) b g) seen

/-- **The claim of the accrued reward** is one order to Core, for exactly this amount; it names the reward recipient as signer. -/
theorem claim_runs {block amount : UInt64} {s : SvmState} (b : Block s block) (room : 776 ≤ s.stackSp.toNat) :
    let o := payouts (acct s block) (acct s block Blk.reward) 21 amount
    Runs [Placed o] (Sent 776 o s) (claimReward block amount) s := by
  intro o
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := b.low; have h2 := b.high
  unfold claimReward
  refine .next fun buf s0 al => .next fun _ _ k0 => .next fun _ s1 k1 => .next fun _ _ k2 => .next fun _ s2 k3 => .next fun _ _ k4 => .next fun _ _ k5 =>
    .next fun _ s3 k6 => .next fun sg u k7 => ?_
  obtain ⟨e, sp, us⟩ := alloc_ok al (by decide) room
  have n : (776 : UInt64).toNat = 776 := rfl
  have handled : settingOf u = settingOf s := (setting_ok k7).trans <| (setting_ok k6).trans <| (setting_ok k5).trans <|
      (setting_ok k4).trans <|
    (setting_ok k3).trans <| (setting_ok k2).trans <| (setting_ok k1).trans <| (setting_ok k0).trans (setting_ok al)
  obtain ⟨rfl, q⟩ := acc_ok.mp k0
  obtain rfl := q.symm
  obtain ⟨m, f, rfl⟩ := payout_ok k1 (by omega) h2
  steps [keyAt, acc_ok] at k2
  obtain ⟨rfl, rfl⟩ := k2
  obtain ⟨-, rfl⟩ := acc_ok.mp k4
  obtain ⟨-, rfl⟩ := load8_ok.mp k5
  have e1 := slot h2 (i := Blk.core) (by decide)
  have e0 : (Blk.core).toNat = 11 := rfl
  rw [beyond f (by omega), b.same us.ran (by decide)] at k3
  rw [payouts_same (fun i l => b.same us.ran l), show s0.readU64 (block + 8 * Blk.reward) = _ from b.same us.ran (by decide)] at f
  have e4 : (buf + 632).toNat = buf.toNat + 632 := plus (n := 632) (by simp; omega)
  have t : (buf + 632).toNat + 144 < 2 ^ 64 := by omega
  steps [signerFor] at k7
  obtain ⟨_, _, h3, -, rfl⟩ := k7
  have w := ((start_wrote k6 (by decide) t).also (part_in h3 (by decide) t)).also
    ((in64 (o := 128) (v := buf + 632 + 32) (by decide) t).also (in64 (o := 136) (v := 2 + 1) (by decide) t))
  exact goes_out b us e handled f k3 w rfl (payouts_high (op := 21) (amount := amount) b (b.acc _ (by decide))) fun _ _ _ p => p

/-- **The withdrawal of the buffer** is one order to Core, for exactly this amount; it names the pool as signer. -/
theorem withdraw_runs {block amount : UInt64} {s : SvmState} {c : Calls} (b : Block s block) (room : 776 ≤ s.stackSp.toNat)
    (seen : ∀ m i, Unwritten s m → Placed (payouts (acct s block) (acct s block Blk.pool) 25 amount) m i → c m i) :
    Runs [c] (Sent 776 (payouts (acct s block) (acct s block Blk.pool) 25 amount) s) (withdrawBuffer block amount) s := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := b.low; have h2 := b.high
  unfold withdrawBuffer
  refine .next fun buf s0 al => .next fun _ _ k0 => .next fun _ s1 k1 => .next fun _ _ k2 => .next fun _ s2 k3 => .next fun _ _ k4 => .next fun sg u k5 => ?_
  obtain ⟨e, sp, us⟩ := alloc_ok al (by decide) room
  have n : (776 : UInt64).toNat = 776 := rfl
  have handled : settingOf u = settingOf s := (setting_ok k5).trans <| (setting_ok k4).trans <| (setting_ok k3).trans <|
      (setting_ok k2).trans <|
    (setting_ok k1).trans <| (setting_ok k0).trans (setting_ok al)
  obtain ⟨rfl, q⟩ := acc_ok.mp k0
  obtain rfl := q.symm
  obtain ⟨m, f, rfl⟩ := payout_ok k1 (by omega) h2
  steps [keyAt, acc_ok] at k2
  obtain ⟨rfl, rfl⟩ := k2
  obtain ⟨-, rfl⟩ := acc_ok.mp k4
  have e1 := slot h2 (i := Blk.core) (by decide)
  have e0 : (Blk.core).toNat = 11 := rfl
  rw [beyond f (by omega), b.same us.ran (by decide)] at k3
  rw [payouts_same (fun i l => b.same us.ran l), show s0.readU64 (block + 8 * Blk.pool) = _ from b.same us.ran (by decide)] at f
  have e4 : (buf + 632).toNat = buf.toNat + 632 := plus (n := 632) (by simp; omega)
  exact goes_out b us e handled f k3 (signs_ok k5 (by omega)) rfl (payouts_high (op := 25) (amount := amount) b (b.acc _ (by decide))) seen

/-- **The refresh of the pool's portfolio** is one order to Core. -/
theorem refresh_runs {block : UInt64} {s : SvmState} (b : Block s block) (room : 400 ≤ s.stackSp.toNat) :
    Runs [Placed (refreshes (acct s block))] (Sent 400 (refreshes (acct s block)) s) (callRefresh block) s := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := b.low; have h2 := b.high
  unfold callRefresh
  refine .next fun buf s0 al => .next fun _ _ a1 => .next fun _ s1 k1 => .next fun _ _ a2 => .next fun _ s2 k2 => .next fun _ _ a3 => .next fun _ s3 k3 =>
    .next fun _ _ d1 => .next fun _ _ k4 => .next fun _ u k5 => ?_
  obtain ⟨e, sp, us⟩ := alloc_ok al (by decide) room
  have n : (400 : UInt64).toNat = 400 := rfl
  have handled : settingOf u = settingOf s := (setting_ok k5).trans <| (setting_ok k4).trans <| (setting_ok d1).trans <|
      (setting_ok k3).trans <|
    (setting_ok a3).trans <| (setting_ok k2).trans <| (setting_ok a2).trans <| (setting_ok k1).trans <|
        (setting_ok a1).trans (setting_ok al)
  obtain ⟨rfl, q1⟩ := acc_ok.mp a1
  obtain rfl := q1.symm
  obtain ⟨rfl, q2⟩ := acc_ok.mp a2
  obtain rfl := q2.symm
  obtain ⟨rfl, q3⟩ := acc_ok.mp a3
  obtain rfl := q3.symm
  steps [entry] at k1
  steps [entry] at k2
  steps [entry] at k3
  obtain ⟨_, _, m1, i1⟩ := k1
  obtain ⟨_, _, m2, i2⟩ := k2
  obtain ⟨_, _, m3, i3⟩ := k3
  obtain rfl := store8_ok.mp d1
  steps [keyAt, acc_ok] at k4
  obtain ⟨rfl, rfl⟩ := k4
  have z : buf.toNat + 256 < 2 ^ 64 := by omega
  have word {l : List Seat} {v : SvmState} (f : Filled s0 v buf 88 256 l) (i : UInt64) (k : i.toNat < 13) : v.readU64 (block + 8 * i) = acct s block i := by
    have e := slot h2 k
    exact (f.word (by omega) (by omega)).trans (b.same us.ran k)
  have f1 := (Filled.start (b := buf) (i := 88) (n := 256) (s := s0)).add (c := 0) m1 i1 (b.same us.ran (by decide)) rfl (by decide) z
  have f2 := f1.add (c := 1) m2 i2 (word f1 _ (by decide)) rfl (by decide) z
  have f3 := f2.add (c := 2) m3 i3 (word f2 _ (by decide)) rfl (by decide) z
  have e1 := slot h2 (i := Blk.core) (by decide)
  have e0 : (Blk.core).toNat = 11 := rfl
  have e2 : (buf + 256).toNat = buf.toNat + 256 := plus (n := 256) (by simp; omega)
  have b40 : (buf + 40).toNat = buf.toNat + 40 := plus (n := 40) (by simp; omega)
  have b88 : (buf + 88).toNat = buf.toNat + 88 := plus (n := 88) (by simp; omega)
  have w1 := wrote8 s3 (p := buf + 256) (v := 10)
  rw [w1.r64 (by omega) (by omega), word f3 _ (by decide)] at k5
  obtain ⟨hd, w2⟩ := head_ok k5 (by omega)
  have t := w1.touched.trans w2.touched
  have all := f3.only.trans t
  have use : Uses 400 s u := ⟨fun x k => (all.mem x (by omega)).trans (us.mem x k), by rw [all.sp]; exact us.low, by rw [all.sp]; exact us.room, all.calls.trans us.calls⟩
  have high : ∀ a ∈ (refreshes (acct s block)).accounts, Account a.1 := by
    intro a m
    simp only [refreshes, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl <;> exact b.acc _ (by decide)
  have len : (refreshes (acct s block)).accounts.length = 3 := rfl
  exact sends (by omega) handled high (sent_called (o := refreshes (acct s block)) (i := 88) (d := 256) (n := 3) (len := 1) use e (by omega)
    (rows_keep t (refreshes (acct s block)).accounts f3.rows (by omega) (by omega) (fun x h => by omega) (fun x h => by omega))
    hd rfl ((w2.mem _ (by omega)).trans (by simp [SvmState.writeU8, refreshes])) rfl (by rw [len]; decide) high)

/-- **What a refresh leaves alone**, without a word about what it does to portfolio and market. In an accepted run, if the
    state records the lengths of DEX, portfolio and market (`Sized`), every account at `x` that lies beside them keeps its
    header, except the lamports, and the first 4,104 bytes of its data. If the order names it, this needs that its key is
    not that of the portfolio or of the market. So the whole pool record stays, and every escrow, request, lot and epoch record. -/
theorem refresh_keeps {block x : UInt64} {s t : SvmState} {u : Unit} {big : UInt64 → Nat} (b : Block s block) (room : 400 ≤ s.stackSp.toNat)
    (run : callRefresh block s = .ok u t) (lens : ∀ i ∈ [Blk.dex, Blk.portfolio, Blk.market], Sized big s (acct s block i))
        (ax : Account x)
    (beside : ∀ i ∈ [Blk.dex, Blk.portfolio, Blk.market], CallFrame.Beside big (acct s block i) x)
    (keys : x ∈ [Blk.dex, Blk.portfolio, Blk.market].map (acct s block) → ∀ i ∈ [Blk.portfolio, Blk.market], readPubkey s (x + 8) ≠ readPubkey s (acct s block i + 8)) :
    Same x s t := by
  refine ((refresh_runs b room).2 u _ run).frames big x (fun y m => ?_) ax (fun y m => ?_) fun m y w => ?_
  · simp only [Named, refreshes, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl <;> exact lens _ (by decide)
  · simp only [Named, refreshes, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl <;> exact beside _ (by decide)
  · obtain ⟨a, m1, m2, rfl⟩ := w
    simp only [refreshes, List.mem_cons, List.not_mem_nil, or_false] at m1
    rcases m1 with rfl | rfl | rfl
    · exact absurd rfl m2
    · exact keys m Blk.portfolio (by decide)
    · exact keys m Blk.market (by decide)

end PerpUpG0004.LpFeeCalls
