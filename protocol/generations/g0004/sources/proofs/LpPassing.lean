/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The first three instructions that pass by the locked shares: what an accepted run of `SettleFees`, `ClaimFees` and
  `CollectLpRequest` leaves alone. One statement serves all three (`Passes`): the pool keeps its header and every word but its
  counters of fees and requests, and every account of the instruction keeps its bytes unless it is the pool, a request that the
  run closes, or one of the listed accounts that an order names as writable.

  The stages of a run compose (`Goes`), so that an instruction is the sequence of its writes and calls.
-/
import PerpUpG0004.LpBank
import PerpUpG0004.LpRequestSteps
import PerpUpG0004.LpExecuteSteps

set_option autoImplicit false

namespace PerpUpG0004.LpPassing

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0004.Wrapper
open PerpUpG0004.LpSteps PerpUpG0004.LpFeeCalls PerpUpG0004.LpFeesSettled PerpUpG0004.LpCohortStages
open PerpUpG0004.LpCollected (role)
open PerpUpG0004.LpCreated (Lets)
open PerpUpG0004.LpBank (nameOf)
open PerpUpG0004.LpRedeemed (Heading heading_of)
open PerpUpG0004.CallRules (KeyApart address_same frames_call steady_call asks_writes)
open PerpUpG0004.CallFrame (Housed Same Spaced Lengths Slots housed_slots Beside Plain Harmless LockMark)

/-! ### A stretch of a run, with its pool -/

/-- The words of the pool that these instructions keep: all of the first 4,104 bytes but the carry (496), the amounts of the
    treasury and the ownerless amount (536 to 559), the pending and owed amounts of requests (560 to 591) and what is held for the
    treasury (624). The locked shares (504), the epoch (512) and the unpaid amount (608) are kept. -/
def Kept (q : UInt64) : Prop := q.toNat + 8 ≤ 496 ∨ 504 ≤ q.toNat ∧ q.toNat + 8 ≤ 536 ∨ 592 ≤ q.toNat ∧ q.toNat + 8 ≤ 624 ∨
  632 ≤ q.toNat ∧ q.toNat ≤ 4096

theorem Kept.small {q : UInt64} (h : Kept q) : q.toNat ≤ 4096 := by unfold Kept at h; omega

/-- From `s` to `t` the used stack is kept, only accounts of `V` are written (`Lets`), and the pool at `p` keeps its header, but
    for the lamports, and its `Kept` words. The stretch itself makes at most accounts of `D` a lot or an epoch record. -/
structure Goes (k : Nat) (room : UInt64 → Nat) (K V : UInt64 → Prop) (p : UInt64) (s t : SvmState)
    (D : UInt64 → Prop := fun _ => False) : Prop where
  ran : Ran k s t
  lets : Lets room K V s t D
  head : Heading p s t
  words : ∀ q, Kept q → t.readU64 (p + 88 + q) = s.readU64 (p + 88 + q)

section
variable {j k : Nat} {room : UInt64 → Nat} {K V D E : UInt64 → Prop} {p : UInt64} {s t u : SvmState}

theorem Goes.trans (a : Goes j room K V p s t D) (b : Goes k room K V p t u D) (sub : ∀ y, V y → K y) :
    Goes (j + k) room K V p s u D :=
  ⟨a.ran.trans b.ran, a.lets.trans b.lets sub, a.head.trans b.head, fun q h => (b.words q h).trans (a.words q h)⟩

theorem Goes.wide (a : Goes j room K V p s t D) (h : j ≤ k) : Goes k room K V p s t D := ⟨Ran.wide a.ran h, a.lets, a.head, a.words⟩

theorem Goes.allow (a : Goes k room K V p s t D) (h : ∀ y, D y → E y) : Goes k room K V p s t E :=
  ⟨a.ran, a.lets.allow h, a.head, a.words⟩

/-- The pool as a whole stays. -/
theorem Goes.same (ran : Ran k s t) (lets : Lets room K V s t) (h : Same p s t) (a : Account p) : Goes k room K V p s t :=
  ⟨ran, lets, heading_of h, fun _ m => h.word a m.small⟩

/-- Steps that write to new stack alone. -/
theorem Goes.uses (us : Uses k s t) (e : settingOf t = settingOf s) (housed : Housed room K s) (top : s.stackSp.toNat <
    ACC_MEM_LO.toNat) (a : Account p) : Goes k room K V p s t :=
  .same us.ran (Lets.uses housed us e top) (fun b h => us.mem b (by have := a.1; have := h.1; omega)) a

/-- The program writes one of the counters. -/
theorem Goes.put (housed : Housed room K s) (kp : K p) (vp : V p) {o v : UInt64} (l : o.toNat ≤ 4096)
    (d : ∀ q, Kept q → q.toNat + 8 ≤ o.toNat ∨ o.toNat + 8 ≤ q.toNat) : Goes 0 room K V p s (s.writeU64 (p + 88 + o) v) := by
  have a := housed.accounts p kp
  have f := field_at a l
  have a1 := a.1; have a2 := a.2
  have first := other_word s (o := o) (q := 0) (v := v) a l (by decide) (d 0 (.inl (by decide)))
  rw [UInt64.add_zero] at first
  exact ⟨((Uses.refl s).ran).wrote (wrote64 s (by omega)) (by omega),
    Lets.data housed kp vp rfl (fun b h => write_far s a l h) (.inl (.inl first)),
    fun b x y _ => write_far s a l (.inl (by omega)), fun q h => other_word s a l h.small (d q h)⟩

/-- One order that went out. The key of the pool is none of those that it names as writable. -/
theorem Goes.sent {o : Order} (h : Sent k o s t) (housed : Housed room K s) (kp : K p) (sub : ∀ a ∈ o.accounts, K a.1)
    (writes : ∀ a ∈ o.accounts, a.2.1 ≠ 0 → V a.1)
    (away : ∀ a ∈ o.accounts, a.2.1 ≠ 0 → readPubkey s (p + 8) ≠ readPubkey s (a.1 + 8)) : Goes k room K V p s t := by
  have a := housed.accounts p kp
  have l := Lets.sent (W := Written o) (D := fun _ => False) h housed sub fun a m w => ⟨a, m, w, rfl⟩
  exact .same h.ran (Lets.sent h housed sub writes) (l.spares p a (fun y m => housed.beside y p m kp)
    fun _ y ⟨b, m, w, e⟩ => e ▸ away b m w) a

/-- **A fee settlement.** Of the accounts of the block it writes market, portfolio, fee escrow and vault, and three words of the
    pool. -/
theorem Goes.fees {block status reward lp buffer : UInt64} (f : Fees block s t status reward lp buffer) (housed : Housed room K s)
    (mine : ∀ i ∈ used, K (acct s block i))
    (writes : ∀ i ∈ [Blk.pool, Blk.market, Blk.portfolio, Blk.feeEscrow, Blk.vault], V (acct s block i))
    (kp : KeyApart s block Blk.pool [Blk.market, Blk.portfolio, Blk.feeEscrow, Blk.vault])
    (km : KeyApart s block Blk.market [Blk.portfolio, Blk.feeEscrow, Blk.vault])
    (kf : KeyApart s block Blk.portfolio [Blk.market, Blk.feeEscrow, Blk.vault]) :
    Goes 3104 room K V (acct s block Blk.pool) s t := by
  have p0 := mine Blk.pool (by decide)
  have a := housed.accounts _ p0
  rcases f with ⟨-, rfl⟩ | ⟨-, -, setting, c, k⟩
  · exact .same (Ran.wide (Uses.refl _).ran (Nat.zero_le _)) (Lets.low housed rfl fun _ _ => rfl) (Same.refl _ _) a
  obtain ⟨there, still, -, plain⟩ := c.steady K mine room housed
  have b := k room (fun i m => housed.sized _ (mine i m)) ⟨fun i mi j mj => housed.beside _ _ (mine i mi) (mine j mj), kp, km, kf⟩
  have far {x : UInt64} (d : Aside (acct s block Blk.pool) x) (n : x ≠ acct s block Blk.pool) :
      Same x s (booked s (acct s block Blk.pool) reward) := fun y h => booked_far s a (inside_far d n h)
  have pool := b.spares _ a (fun i m => housed.beside _ _ (mine i m) p0) fun _ => kp
  refine ⟨c.ran, ⟨setting, fun y m => address_same (housed.accounts y m) (still y m (housed.accounts y m)), fun x ax bx keys => ?_,
    there, fun U x m _ => plain U x m⟩, Heading.trans (fun y l r _ => booked_far s a (.inl r)) (heading_of pool), fun q h => ?_⟩
  · refine (far (bx _ p0).1 fun e => ?_).trans (b.spares x ax (fun i m => bx _ (mine i m)) fun m j mj => ?_)
    · exact keys (e ▸ p0) _ (writes Blk.pool (by simp)) (by rw [e])
    · obtain ⟨i, mi, e⟩ := List.mem_map.mp m
      exact keys (e ▸ mine i mi) _ (writes j (List.mem_cons_of_mem _ mj))
  · have w := (booked_words s (reward := reward) a).2.2.2 q h.small
    unfold Kept at h
    exact (pool.word a (by omega)).trans (w (by omega) (by omega) (by omega))
end

/-! ### The transfer out of an escrow -/

/-- The four accounts of a transfer, as an order names them. -/
def transfers (token source mint dest pool amount : UInt64) : Order where
  program := token
  accounts := [(source, 1, 0), (mint, 0, 0), (dest, 1, 0), (pool, 0, 1)]
  op := 12
  amount := some amount

/-- The transfer `c` as the last thing that happened between `s` and `t`: it went out from a state `u`, which differs from `s` only
    below the stack that was then in use, and the call returned. -/
def Carried (c : Transfer) (size : Nat) (s t : SvmState) : Prop :=
  ∃ (u : SvmState) (ix infos n seeds k rc : UInt64), Uses size s u ∧ settingOf u = settingOf s ∧
    Asks c u.mem (callOf u ix infos n seeds k) ∧ Listing (· ∈ [c.source, c.mint, c.dest, c.signer]) (callOf u ix infos n seeds k) ∧
    sysInvokeSignedC ix infos n seeds k u = .ok rc t

/-- An accepted transfer is one call that keeps what `Sent` says. Which order goes out is the subject of `escrow_runs`. -/
theorem transfer_sent {token source dest pool args : UInt64} {s t : SvmState} (h : transferSigned token source dest pool args s =
      .ok () t) (room : 512 ≤ s.stackSp.toNat) (top : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (arg : s.stackSp.toNat ≤ args.toNat ∧ args.toNat + 16 ≤ ACC_MEM_LO.toNat)
    (a1 : Account source) (a2 : Account (s.readU64 args)) (a3 : Account dest) (a4 : Account pool) :
    Sent 512 (transfers token source (s.readU64 args) dest pool (s.readU64 (args + 8))) s t ∧
      Carried ⟨token, source, s.readU64 args, dest, pool, s.readU64 (args + 8)⟩ 512 s t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  revert h
  unfold transferSigned
  intro h
  obtain ⟨b, s0, al, h⟩ := bind_ok.mp h
  obtain ⟨_, _, l1, h⟩ := bind_ok.mp h
  obtain ⟨_, _, l2, h⟩ := bind_ok.mp h
  obtain ⟨_, _, m1, h⟩ := bind_ok.mp h
  obtain ⟨_, _, i1, h⟩ := bind_ok.mp h
  obtain ⟨_, _, m2, h⟩ := bind_ok.mp h
  obtain ⟨_, _, i2, h⟩ := bind_ok.mp h
  obtain ⟨_, _, m3, h⟩ := bind_ok.mp h
  obtain ⟨_, _, i3, h⟩ := bind_ok.mp h
  obtain ⟨_, _, m4, h⟩ := bind_ok.mp h
  obtain ⟨_, s8, i4, h⟩ := bind_ok.mp h
  obtain ⟨_, _, d1, h⟩ := bind_ok.mp h
  obtain ⟨_, _, d2, h⟩ := bind_ok.mp h
  obtain ⟨_, _, d3, h⟩ := bind_ok.mp h
  obtain ⟨_, s9, hd, h⟩ := bind_ok.mp h
  obtain ⟨_, _, l3, h⟩ := bind_ok.mp h
  obtain ⟨_, _, p1, h⟩ := bind_ok.mp h
  obtain ⟨_, _, p2, h⟩ := bind_ok.mp h
  obtain ⟨sg, u, last, go⟩ := bind_ok.mp h
  obtain ⟨e, sp, us⟩ := alloc_ok al (by decide) room
  have n : (512 : UInt64).toNat = 512 := rfl
  have args8 : (args + 8).toNat = args.toNat + 8 := plus (by simp; omega)
  have same : settingOf u = settingOf s :=
    (setting_ok last).trans <| (setting_ok p2).trans <| (setting_ok p1).trans <| (setting_ok l3).trans <| (setting_ok hd).trans <|
      (setting_ok d3).trans <| (setting_ok d2).trans <| (setting_ok d1).trans <| (setting_ok i4).trans <| (setting_ok m4).trans <|
      (setting_ok i3).trans <| (setting_ok m3).trans <| (setting_ok i2).trans <| (setting_ok m2).trans <| (setting_ok i1).trans <|
      (setting_ok m1).trans <| (setting_ok l2).trans <| (setting_ok l1).trans (setting_ok al)
  obtain ⟨rfl, rfl⟩ := load64_ok.mp l1
  obtain ⟨rfl, rfl⟩ := load64_ok.mp l2
  obtain ⟨-, rfl⟩ := load8_ok.mp l3
  obtain rfl := store8_ok.mp d1
  obtain rfl := store64_ok.mp d2
  obtain rfl := store8_ok.mp d3
  steps [signerFor] at last
  obtain ⟨_, _, p3, -, last⟩ := last
  rw [UInt64.add_zero, us.r64 (p := args) (by omega) (by omega)] at m2 i2
  rw [us.r64 (p := args + 8) (by omega) (by omega)] at hd
  obtain ⟨ask, use, listed, far⟩ := ready us sp e top m1 i1 m2 i2 m3 i3 m4 i4 hd p1 p2 p3 last ⟨a1, a2, a3, a4⟩ (seeds := sg)
  obtain ⟨rc, t', call, z0⟩ := bind_ok.mp go
  obtain ⟨z, rfl⟩ := require_ok.mp z0
  obtain ⟨-, sp'⟩ := call_recorded call (eq_of_beq z)
  have ran : Ran 512 s t := ⟨fun x k l => (far _ _ x call (by omega) l).trans (use.mem x k), by rw [sp']; exact use.low,
    by rw [sp']; exact use.room⟩
  refine ⟨⟨ran, (call_setting call).trans same, frames_call use same top call (listed.mono fun _ m => m)
    (asks_writes ask ⟨(source, 1, 0), .head _, show (1 : UInt8) ≠ 0 by decide, rfl⟩
      ⟨(dest, 1, 0), .tail _ (.tail _ (.head _)), show (1 : UInt8) ≠ 0 by decide, rfl⟩) ?_,
    fun K sub => steady_call use same top call (listed.mono fun y m => ?_)⟩, _, _, _, _, _, _, _, use, same, ask, listed, call⟩
  · rintro y ⟨a, m, w, rfl⟩
    simp only [transfers, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl
    · exact a1
    · exact absurd rfl w
    · exact a3
    · exact absurd rfl w
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl
    · exact sub (_, 1, 0) (.head _)
    · exact sub (_, 0, 0) (.tail _ (.head _))
    · exact sub (_, 1, 0) (.tail _ (.tail _ (.head _)))
    · exact sub (_, 0, 1) (.tail _ (.tail _ (.tail _ (.head _))))

/-! ### What the three instructions leave alone -/

/-- What an accepted instruction with `n` accounts leaves alone. The pool is at position `p`; `own` are the positions of the
    requests that it closes and `js` those of the accounts that an order names as writable. An account keeps the bytes `Inside`
    it if its key is none of theirs. And the instruction itself makes no account a lot or an epoch record, but one of `own` that
    is a lot afterwards: any other that is none at the entry is none at the exit, if no call makes it one (`Harmless`). -/
structure Passes (s t : SvmState) (arr : UInt64) (n : Nat) (p : UInt64) (own js : List UInt64) : Prop where
  head : Heading (role s arr p) s t
  words : ∀ q, Kept q → t.readU64 (role s arr p + 88 + q) = s.readU64 (role s arr p + 88 + q)
  spares : ∀ i : UInt64, i.toNat < n → nameOf s arr i ≠ nameOf s arr p → (∀ j ∈ own, nameOf s arr i ≠ nameOf s arr j) →
    (∀ j ∈ js, nameOf s arr i ≠ nameOf s arr j) → Same (role s arr i) s t
  plain : ∀ (U : Pubkey) (i : UInt64), i.toNat < n →
    (∀ j ∈ own, t.readU64 (role s arr j + 88) = lotMagic → role s arr i ≠ role s arr j) →
    Harmless U (Slots s arr n) s (role s arr i) → Plain U s (role s arr i) → Plain U t (role s arr i)

/-- The accounts that a stretch of the instruction may write: the pool and those at `js`. -/
def Opens (s : SvmState) (arr p : UInt64) (js : List UInt64) (y : UInt64) : Prop := y = role s arr p ∨ ∃ j ∈ js, y = role s arr j

theorem Goes.passes {k n : Nat} {room : UInt64 → Nat} {s t : SvmState} {arr p : UInt64} {js : List UInt64} (i : Input s arr n)
    (spaced : Spaced room s arr n) (h : Goes k room (Slots s arr n) (Opens s arr p js) (role s arr p) s t) :
    Passes s t arr n p [] js :=
  ⟨h.head, h.words, fun x l a _ b => h.lets.spares _ (i.acc x l) (fun y ⟨j, lj, e⟩ => e ▸ spaced j x lj l) fun _ y m => by
    rcases m with rfl | ⟨j, mj, rfl⟩
    · exact a
    · exact b j mj, fun U x l _ => h.lets.plain U _ ⟨x, l, rfl⟩ id⟩

/-! ### Steps of an accepted run that change nothing -/

section
variable {α : Type} {arr i v k e o : UInt64} {a : α} {s t : SvmState}

theorem past_acc {f : UInt64 → SolanaM α} (h : (acc arr i >>= f) s = .ok a t) : f (s.readU64 (arr + 8 * i)) s = .ok a t := by
  obtain ⟨_, _, l, h1⟩ := bind_ok.mp h
  obtain ⟨e1, e2⟩ := acc_ok.mp l
  rwa [e1, e2] at h1

theorem past_load {f : UInt64 → SolanaM α} (h : (loadU64 v o >>= f) s = .ok a t) : f (s.readU64 (v + o)) s = .ok a t := by
  obtain ⟨_, _, l, h1⟩ := bind_ok.mp h
  obtain ⟨e1, e2⟩ := load64_ok.mp l
  rwa [e1, e2] at h1

theorem past_balance {f : UInt64 → SolanaM α} (h : (balance v >>= f) s = .ok a t) : f
    (s.readU64 (v + 88 + tokenAmount)) s = .ok a t :=
  past_load h

theorem past_byte {f : UInt8 → SolanaM α} (h : (loadU8 v o >>= f) s = .ok a t) : f (s.readU8 (v + o)) s = .ok a t := by
  obtain ⟨_, _, l, h1⟩ := bind_ok.mp h
  obtain ⟨e1, e2⟩ := load8_ok.mp l
  rwa [e1, e2] at h1

theorem past_writable {f : Unit → SolanaM α} (h : (Wrapper.requireWritable v >>= f) s = .ok a t) : f () s = .ok a t := by
  obtain ⟨_, _, w, h1⟩ := bind_ok.mp h
  rwa [writes_ok w] at h1

theorem past_key {f : Unit → SolanaM α} (h : (requireKey v k e >>= f) s = .ok a t) : f () s = .ok a t := by
  obtain ⟨_, _, w, h1⟩ := bind_ok.mp h
  rwa [(key_ok.mp w).2] at h1

theorem past_require {c : Bool} {f : Unit → SolanaM α} (h : (SolanaM.require c e >>= f) s = .ok a t) : c = true ∧ f
    () s = .ok a t := by
  obtain ⟨_, _, w, h1⟩ := bind_ok.mp h
  obtain ⟨c', e'⟩ := require_ok.mp w
  exact ⟨c', by rwa [e'] at h1⟩

theorem past_quote {f : Unit → SolanaM α} (h : (requireQuoteMint v >>= f) s = .ok a t) : f () s = .ok a t := by
  obtain ⟨_, _, w, h1⟩ := bind_ok.mp h
  rwa [(quote_ok.mp w).2] at h1

theorem past_token {f : Unit → SolanaM α} (h : (requireTokenProgram v >>= f) s = .ok a t) : f () s = .ok a t := by
  obtain ⟨_, _, w, h1⟩ := bind_ok.mp h
  rwa [(token_ok.mp w).2] at h1
end

/-! ### The pool that a run has checked -/

theorem pool_back {k : Nat} {s t : SvmState} {x g : UInt64} (h : IsPool t x g) (u : Uses k s t) (n : Near s x ∧ Near s (x + 88))
    (q : Near s g) : IsPool s x g := by
  have a := u.name q (o := 0) (by decide)
  have b := u.word n.2 (o := 0) (by decide)
  rw [UInt64.add_zero] at a b
  exact ⟨(u.name n.1 (by decide)).symm.trans (h.1.trans a), (u.word n.1 (by decide)).symm.trans h.2.1, b.symm.trans h.2.2⟩

/-! ### SettleFees -/

/-- The block of `z` at `b` is being filled on new stack: each pair of `m` is an offset and the position whose account stands
    there. -/
def Filling (s : SvmState) (arr b : UInt64) (z : SvmState) (m : List (UInt64 × UInt64)) : Prop :=
  Uses 104 s z ∧ z.stackSp = b ∧ settingOf z = settingOf s ∧ ∀ e ∈ m, z.readU64 (b + e.1) = role s arr e.2

theorem Filling.add {α : Type} {s z t : SvmState} {arr b o i : UInt64} {n : Nat} {m : List (UInt64 × UInt64)} {f : Unit → SolanaM α}
    {a : α} (h : Filling s arr b z m) (inp : Input s arr n) (e : b.toNat + 104 = s.stackSp.toNat) (l : i.toNat < n)
    (d : o.toNat + 8 ≤ 104 ∧ ∀ e ∈ m, e.1.toNat + 8 ≤ 104 ∧ (e.1.toNat + 8 ≤ o.toNat ∨ o.toNat + 8 ≤ e.1.toNat))
    (run : (acc arr i >>= fun a => storeU64 b o a >>= f) z = .ok a t) :
    ∃ y, Filling s arr b y ((o, i) :: m) ∧ f () y = .ok a t := by
  have top : s.stackSp.toNat < 2 ^ 64 := s.stackSp.toBitVec.isLt
  obtain ⟨_, _, l1, run⟩ := bind_ok.mp run
  obtain ⟨rfl, q⟩ := acc_ok.mp l1
  obtain rfl := q.symm
  obtain ⟨_, y, w, run⟩ := bind_ok.mp run
  obtain rfl := store64_ok.mp w
  obtain ⟨us, sp, set, words⟩ := h
  have at' (o : UInt64) (l : o.toNat + 8 ≤ 104) : (b + o).toNat = b.toNat + o.toNat := plus (by omega)
  have eo := at' o d.1
  refine ⟨_, ⟨us.wrote (wrote64 _ (by omega)) (by omega), sp, set, fun x mx => ?_⟩, run⟩
  rcases List.mem_cons.mp mx with rfl | mx
  · exact (SvmState.readU64_writeU64_same ..).trans (inp.same us.ran i l)
  · obtain ⟨l2, d2⟩ := d.2 x mx
    have ex := at' x.1 l2
    exact ((wrote64 _ (by omega)).r64 (by omega) (by omega)).trans (words x mx)

theorem market_same {block p : UInt64} {u : Unit} {s t : SvmState} (h : marketBindings block p s = .ok u t) : t = s := by
  steps [marketBindings, acc_ok, key_ok] at h
  exact h.2.2

theorem payment_uses {block p program : UInt64} {u : Unit} {s t : SvmState} (h : paymentBindings block p program s = .ok u t)
    (room : 184 ≤ s.stackSp.toNat) : Uses 184 s t := by
  steps [paymentBindings, acc_ok, keyAt, key_ok, requireQuoteMint, requireTokenProgram, requireCore, is_ok] at h
  obtain ⟨_, v, d, -, -, -, -, -, -, -, same⟩ := h
  rw [same]; exact LpCohortCalls.address_uses d room

/-- The offsets of the block and the positions whose accounts `settleFeesAlone` puts there. -/
def places : List (UInt64 × UInt64) := [(88, 9), (80, 8), (72, 7), (64, 6), (56, 5), (48, 4), (40, 3), (24, 2), (16, 1), (0, 0)]

theorem filled {arr program b : UInt64} {s s0 t : SvmState} {f : UInt64 → SolanaM Unit} (i : Input s arr 10)
    (e : b.toNat + 104 = s.stackSp.toNat) (sp : s0.stackSp = b) (us : Uses 104 s s0) (set : settingOf s0 = settingOf s)
    (run : (do
      storeU64 b 0 (← acc arr 0)
      storeU64 b 16 (← acc arr 1)
      storeU64 b 24 (← acc arr 2)
      storeU64 b 40 (← acc arr 3)
      storeU64 b 48 (← acc arr 4)
      storeU64 b 56 (← acc arr 5)
      storeU64 b 64 (← acc arr 6)
      storeU64 b 72 (← acc arr 7)
      storeU64 b 80 (← acc arr 8)
      storeU64 b 88 (← acc arr 9)
      Wrapper.requireWritable (← acc arr 0)
      Wrapper.requireWritable (← acc arr 1)
      Wrapper.requireWritable (← acc arr 2)
      Wrapper.requireWritable (← acc arr 4)
      Wrapper.requireWritable (← acc arr 6)
      let p ← lpPool (← acc arr 0) program
      f p) s0 = .ok () t) :
    ∃ z, Filling s arr b z places ∧ (lpPool (role s arr 0) program >>= f) z = .ok () t := by
  have f0 : Filling s arr b s0 [] := ⟨us, sp, set, fun _ m => absurd m List.not_mem_nil⟩
  obtain ⟨_, f1, run⟩ := f0.add i e (by decide) (by decide) run
  obtain ⟨_, f2, run⟩ := f1.add i e (by decide) (by decide) run
  obtain ⟨_, f3, run⟩ := f2.add i e (by decide) (by decide) run
  obtain ⟨_, f4, run⟩ := f3.add i e (by decide) (by decide) run
  obtain ⟨_, f5, run⟩ := f4.add i e (by decide) (by decide) run
  obtain ⟨_, f6, run⟩ := f5.add i e (by decide) (by decide) run
  obtain ⟨_, f7, run⟩ := f6.add i e (by decide) (by decide) run
  obtain ⟨_, f8, run⟩ := f7.add i e (by decide) (by decide) run
  obtain ⟨_, f9, run⟩ := f8.add i e (by decide) (by decide) run
  obtain ⟨z, f10, run⟩ := f9.add i e (by decide) (by decide) run
  have go1 := past_acc <| past_writable <| past_acc <| past_writable <| past_acc <| past_writable <| past_acc <|
    past_writable <| past_acc <| past_writable <| past_acc run
  rw [i.same f10.1.ran 0 (by decide)] at go1
  exact ⟨z, f10, go1⟩

/-- What `settleFeesAlone` has made when it calls `settleFees` in the state `z`: the block at `b`, with the accounts of the
    instruction in it, and nothing written but new stack. -/
structure Ready (room : UInt64 → Nat) (s z : SvmState) (arr program b : UInt64) : Prop where
  pool : IsPool s (role s arr 0) program
  block : Block z b
  goes : Goes 472 room (Slots s arr 10) (Opens s arr 0 [1, 2, 4, 6]) (role s arr 0) s z
  all : ∀ x ∈ used, ∃ j : UInt64, j.toNat < 10 ∧ acct z b x = role s arr j
  at0 : acct z b Blk.pool = role s arr 0
  at1 : acct z b Blk.market = role s arr 1
  at2 : acct z b Blk.portfolio = role s arr 2
  at4 : acct z b Blk.feeEscrow = role s arr 4
  at6 : acct z b Blk.vault = role s arr 6
  poolKey : KeyApart z b Blk.pool [Blk.market, Blk.portfolio, Blk.feeEscrow, Blk.vault]
  marketKey : KeyApart z b Blk.market [Blk.portfolio, Blk.feeEscrow, Blk.vault]
  portfolioKey : KeyApart z b Blk.portfolio [Blk.market, Blk.feeEscrow, Blk.vault]

theorem fees_ready {arr program b p : UInt64} {o : Unit} {s z z1 z3 : SvmState} {room : UInt64 → Nat} (i : Input s arr 10)
    (own : Near s program) (stack : 4096 ≤ s.stackSp.toNat) (spaced : Spaced room s arr 10) (lens : Lengths room s arr 10)
    (kp : KeyApart s arr 0 [1, 2, 4, 6]) (km : KeyApart s arr 1 [2, 4, 6]) (kf : KeyApart s arr 2 [1, 4, 6])
    (e : b.toNat + 104 = s.stackSp.toNat) (f : Filling s arr b z places) (pl : lpPool (role s arr 0) program z = .ok p z1)
    (pb : paymentBindings b p program z1 = .ok o z3) : p = role s arr 0 + 88 ∧ Ready room s z3 arr program b := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  have p0 : Account (role s arr 0) := i.acc 0 (by decide)
  obtain ⟨u1, sz, set1, words⟩ := f
  have r1 := u1.room; have r1' := u1.low
  obtain ⟨rfl, u2, isPool⟩ := pool_ok pl (by omega)
  have r2 := u2.room; have r2' := u2.low
  have u3 := payment_uses pb (by omega)
  have u := (u1.trans u2).trans u3
  have set : settingOf z3 = settingOf s := (setting_ok pb).trans ((setting_ok pl).trans set1)
  have r3 := u.room; have r3' := u.low; have r4 := u3.low
  have sz' := congrArg UInt64.toNat sz
  have slotOf (o j : UInt64) (m : (o, j) ∈ places) (l : o.toNat ≤ 96) : z3.readU64 (b + o) = role s arr j := by
    have : (b + o).toNat = b.toNat + o.toNat := plus (by omega)
    exact ((u2.trans u3).r64 (by omega) (by omega)).trans (words (o, j) m)
  have b0 : acct z3 b Blk.pool = role s arr 0 := slotOf 0 0 (by decide) (by decide)
  have b2 : acct z3 b Blk.market = role s arr 1 := slotOf 16 1 (by decide) (by decide)
  have b3 : acct z3 b Blk.portfolio = role s arr 2 := slotOf 24 2 (by decide) (by decide)
  have b6 : acct z3 b Blk.feeEscrow = role s arr 4 := slotOf 48 4 (by decide) (by decide)
  have b8 : acct z3 b Blk.vault = role s arr 6 := slotOf 64 6 (by decide) (by decide)
  have all : ∀ x ∈ used, ∃ j : UInt64, j.toNat < 10 ∧ acct z3 b x = role s arr j := by
    intro x m
    simp only [used, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by decide, b0⟩
    · exact ⟨1, by decide, b2⟩
    · exact ⟨2, by decide, b3⟩
    · exact ⟨3, by decide, slotOf 40 3 (by decide) (by decide)⟩
    · exact ⟨4, by decide, b6⟩
    · exact ⟨5, by decide, slotOf 56 5 (by decide) (by decide)⟩
    · exact ⟨6, by decide, b8⟩
    · exact ⟨7, by decide, slotOf 72 7 (by decide) (by decide)⟩
    · exact ⟨8, by decide, slotOf 80 8 (by decide) (by decide)⟩
    · exact ⟨9, by decide, slotOf 88 9 (by decide) (by decide)⟩
  have block : Block z3 b := by
    refine ⟨by omega, by omega, fun x m => ?_, fun x m y k => ?_⟩
    · obtain ⟨j, l, e⟩ := all x m
      rw [e]; exact i.acc j l
    · obtain ⟨j, l, e⟩ := all x m
      obtain ⟨j', l', e'⟩ := all y k
      rw [e, e']; exact i.apart j j' l l'
  have g1 : Goes 472 room (Slots s arr 10) (Opens s arr 0 [1, 2, 4, 6]) (role s arr 0) s z3 :=
    .uses u set (housed_slots i spaced lens) top p0
  have nm (j : UInt64) (l : j.toNat < 10) : readPubkey z3 (role s arr j + 8) = nameOf s arr j := g1.lets.names _ ⟨j, l, rfl⟩
  have n0 := nm 0 (by decide); have n1 := nm 1 (by decide); have n2 := nm 2 (by decide)
  have n4 := nm 4 (by decide); have n6 := nm 6 (by decide)
  refine ⟨rfl, pool_back isPool u1 (near p0 top) own, block, g1, all, b0, b2, b3, b6, b8, fun j m => ?_, fun j m => ?_,
    fun j m => ?_⟩ <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  · rw [show z3.readU64 (b + 8 * Blk.pool) = _ from b0, n0]
    rcases m with rfl | rfl | rfl | rfl
    · rw [show z3.readU64 (b + 8 * Blk.market) = _ from b2, n1]; exact kp 1 (by simp)
    · rw [show z3.readU64 (b + 8 * Blk.portfolio) = _ from b3, n2]; exact kp 2 (by simp)
    · rw [show z3.readU64 (b + 8 * Blk.feeEscrow) = _ from b6, n4]; exact kp 4 (by simp)
    · rw [show z3.readU64 (b + 8 * Blk.vault) = _ from b8, n6]; exact kp 6 (by simp)
  · rw [show z3.readU64 (b + 8 * Blk.market) = _ from b2, n1]
    rcases m with rfl | rfl | rfl
    · rw [show z3.readU64 (b + 8 * Blk.portfolio) = _ from b3, n2]; exact km 2 (by simp)
    · rw [show z3.readU64 (b + 8 * Blk.feeEscrow) = _ from b6, n4]; exact km 4 (by simp)
    · rw [show z3.readU64 (b + 8 * Blk.vault) = _ from b8, n6]; exact km 6 (by simp)
  · rw [show z3.readU64 (b + 8 * Blk.portfolio) = _ from b3, n2]
    rcases m with rfl | rfl | rfl
    · rw [show z3.readU64 (b + 8 * Blk.market) = _ from b2, n1]; exact kf 1 (by simp)
    · rw [show z3.readU64 (b + 8 * Blk.feeEscrow) = _ from b6, n4]; exact kf 4 (by simp)
    · rw [show z3.readU64 (b + 8 * Blk.vault) = _ from b8, n6]; exact kf 6 (by simp)

/-- **`SettleFees`** writes three words of the pool, and only market, portfolio, fee escrow and vault besides. -/
theorem fees_pass {arr program : UInt64} {s t : SvmState} {room : UInt64 → Nat} (i : Input s arr 10) (own : Near s program)
    (stack : 4096 ≤ s.stackSp.toNat) (run : settleFeesAlone arr program s = .ok () t) (spaced : Spaced room s arr 10)
    (lens : Lengths room s arr 10) (kp : KeyApart s arr 0 [1, 2, 4, 6]) (km : KeyApart s arr 1 [2, 4, 6])
        (kf : KeyApart s arr 2 [1, 4, 6]) :
    IsPool s (role s arr 0) program ∧ Passes s t arr 10 0 [] [1, 2, 4, 6] := by
  have size : Blk.size.toNat = 104 := rfl
  unfold settleFeesAlone at run
  obtain ⟨b, s0, al, run⟩ := bind_ok.mp run
  obtain ⟨e, sp, us⟩ := alloc_ok al (by decide) (by omega)
  rw [size] at e us
  obtain ⟨z, f, go1⟩ := filled i e sp us (setting_ok al) run
  obtain ⟨_, z1, pl, go2⟩ := bind_ok.mp go1
  obtain ⟨_, z2, mb, go3⟩ := bind_ok.mp go2
  rw [market_same mb] at go3
  obtain ⟨_, z3, pb, go4⟩ := bind_ok.mp go3
  obtain ⟨rfl, r⟩ := fees_ready i own stack spaced lens kp km kf e f pl pb
  have q := r.goes.ran.room
  obtain ⟨status, reward, lp, buffer, fr⟩ := fees_runs r.block (by omega)
  rw [r.at0] at fr
  have g2 := Goes.fees (room := room) (V := Opens s arr 0 [1, 2, 4, 6]) (fr.2 _ _ go4) r.goes.lets.housed r.all (fun x m => ?_)
    r.poolKey r.marketKey r.portfolioKey
  · rw [r.at0] at g2
    refine ⟨r.pool, (r.goes.trans g2 fun y m => ?_).passes i spaced⟩
    rcases m with rfl | ⟨j, m, rfl⟩
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨j, by simp only [List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl | rfl | rfl <;> decide,
        rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl
    · exact .inl r.at0
    · exact .inr ⟨1, by simp, r.at1⟩
    · exact .inr ⟨2, by simp, r.at2⟩
    · exact .inr ⟨4, by simp, r.at4⟩
    · exact .inr ⟨6, by simp, r.at6⟩

/-! ### ClaimFees -/

/-- `x` is an account of the Token program whose authority is `o`. -/
def Purse (s : SvmState) (x : UInt64) (o : Pubkey) : Prop :=
  readPubkey s (x + 40) = tokenProgram ∧ readPubkey s (x + 88 + Tok.owner) = o

instance (s : SvmState) (x : UInt64) (o : Pubkey) : Decidable (Purse s x o) := by unfold Purse; infer_instance

theorem Purse.of {s : SvmState} {x : UInt64} {m o : Pubkey} (h : Usable s x m o) : Purse s x o := ⟨h.1, h.2.2.2.1⟩

theorem Purse.back {k : Nat} {s t : SvmState} {x : UInt64} {o : Pubkey} (h : Purse t x o) (u : Uses k s t)
    (n : Near s x ∧ Near s (x + 88)) : Purse s x o :=
  ⟨(u.name n.1 (by decide)).symm.trans h.1, (u.name n.2 (by decide)).symm.trans h.2⟩

/-- The owner of the treasury's accounts, as the policy fixes it. -/
def treasury : Pubkey := ⟨Policy.LP_TREASURY_OWNER_0, Policy.LP_TREASURY_OWNER_1, Policy.LP_TREASURY_OWNER_2,
  Policy.LP_TREASURY_OWNER_3⟩

instance (d q : UInt64) : Silent (requireTreasury d q) := by silent [requireTreasury]

/-- Behind the check the treasury's quote account belongs to the Token program, and its authority is the treasury. -/
theorem treasury_read {dest quote : UInt64} {u : Unit} {s t : SvmState} (h : requireTreasury dest quote s = .ok u t)
    (room : 32 ≤ s.stackSp.toNat) : Uses 32 s t ∧ Purse t dest treasury := by
  unfold requireTreasury at h
  obtain ⟨o, s0, al, h1⟩ := bind_ok.mp h
  obtain ⟨_, s1, w1, h2⟩ := bind_ok.mp h1
  obtain ⟨_, s2, w2, h3⟩ := bind_ok.mp h2
  obtain ⟨_, s3, w3, h4⟩ := bind_ok.mp h3
  obtain ⟨_, s4, w4, h5⟩ := bind_ok.mp h4
  obtain ⟨ok, s5, us', h6⟩ := bind_ok.mp h5
  obtain ⟨yes, e6⟩ := require_ok.mp h6
  obtain ⟨e5, good⟩ := usable_ok us'
  obtain ⟨e, -, us⟩ := alloc_ok al (by decide) room
  have top : s.stackSp.toNat < 2 ^ 64 := s.stackSp.toBitVec.isLt
  have n32 : (32 : UInt64).toNat = 32 := rfl
  have fit : o.toNat + 32 < 2 ^ 64 := by omega
  have k1 : Wrote o.toNat 32 s0 s1 := by rw [store64_ok.mp w1]; exact in64 (by decide) fit
  have k2 : Wrote o.toNat 32 s1 s2 := by rw [store64_ok.mp w2]; exact in64 (by decide) fit
  have k3 : Wrote o.toNat 32 s2 s3 := by rw [store64_ok.mp w3]; exact in64 (by decide) fit
  have k4 : Wrote o.toNat 32 s3 s4 := by rw [store64_ok.mp w4]; exact in64 (by decide) fit
  have uses : Uses 32 s s4 := us.wrote (((k1.also k2).also k3).also k4) (by omega)
  rw [e6, e5]
  have named : readPubkey s4 o = treasury := by
    have at' (q : UInt64) (l : q.toNat ≤ 24) : (o + q).toNat = o.toNat + q.toNat := plus (by omega)
    have o8 := at' 8 (by decide); have o16 := at' 16 (by decide); have o24 := at' 24 (by decide)
    have n8 : (8 : UInt64).toNat = 8 := rfl
    have n16 : (16 : UInt64).toNat = 16 := rfl
    have n24 : (24 : UInt64).toNat = 24 := rfl
    have x1 := store64_ok.mp w1; rw [UInt64.add_zero] at x1
    have x2 := store64_ok.mp w2; have x3 := store64_ok.mp w3; have x4 := store64_ok.mp w4
    have p2 := wrote64 s1 (p := o + 8) (v := Policy.LP_TREASURY_OWNER_1) (by omega)
    have p3 := wrote64 s2 (p := o + 16) (v := Policy.LP_TREASURY_OWNER_2) (by omega)
    have p4 := wrote64 s3 (p := o + 24) (v := Policy.LP_TREASURY_OWNER_3) (by omega)
    rw [← x2] at p2; rw [← x3] at p3; rw [← x4] at p4
    have v1 : s4.readU64 o = Policy.LP_TREASURY_OWNER_0 := by
      rw [p4.r64 (by omega) (by omega), p3.r64 (by omega) (by omega), p2.r64 (by omega) (by omega), x1]
      exact SvmState.readU64_writeU64_same ..
    have v2 : s4.readU64 (o + 8) = Policy.LP_TREASURY_OWNER_1 := by
      rw [p4.r64 (by omega) (by omega), p3.r64 (by omega) (by omega), x2]; exact SvmState.readU64_writeU64_same ..
    have v3 : s4.readU64 (o + 16) = Policy.LP_TREASURY_OWNER_2 := by
      rw [p4.r64 (by omega) (by omega), x3]; exact SvmState.readU64_writeU64_same ..
    have v4 : s4.readU64 (o + 24) = Policy.LP_TREASURY_OWNER_3 := by rw [x4]; exact SvmState.readU64_writeU64_same ..
    unfold readPubkey treasury
    rw [v1, v2, v3, v4]
  have paid := Purse.of (good yes)
  rw [named] at paid
  exact ⟨uses, paid⟩

/-- The account belonged to the Token program before the check too. -/
theorem treasury_ok {dest quote : UInt64} {u : Unit} {s t : SvmState} (h : requireTreasury dest quote s = .ok u t)
    (room : 32 ≤ s.stackSp.toNat) (n : Near s dest) : Uses 32 s t ∧ readPubkey s (dest + 40) = tokenProgram :=
  have ⟨uses, paid⟩ := treasury_read h room
  ⟨uses, (uses.name n (by decide)).symm.trans paid.1⟩

/-- And its authority was the treasury, if its data lie above the stack as well. -/
theorem treasury_purse {dest quote : UInt64} {u : Unit} {s t : SvmState} (h : requireTreasury dest quote s = .ok u t)
    (room : 32 ≤ s.stackSp.toNat) (n : Near s dest ∧ Near s (dest + 88)) : Uses 32 s t ∧ Purse s dest treasury :=
  have ⟨uses, paid⟩ := treasury_read h room
  ⟨uses, paid.back uses n⟩

/-- **`ClaimFees`** writes two words of the pool, and only the fee escrow and the treasury's quote account besides. -/
theorem claim_pass {arr program : UInt64} {s t : SvmState} {room : UInt64 → Nat} (i : Input s arr 5) (own : Near s program)
    (stack : 4096 ≤ s.stackSp.toNat) (run : claimFees arr program s = .ok () t) (spaced : Spaced room s arr 5)
    (lens : Lengths room s arr 5) (kp : KeyApart s arr 0 [1, 3]) :
    IsPool s (role s arr 0) program ∧ Purse s (role s arr 3) treasury ∧ Passes s t arr 5 0 [] [1, 3] := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  have a (j : UInt64) (l : j.toNat < 5) : Account (role s arr j) := i.acc j l
  have p0 := a 0 (by decide)
  have k0 : Slots s arr 5 (role s arr 0) := ⟨0, by decide, rfl⟩
  unfold claimFees at run
  have a0 := past_acc run
  have a1 := past_acc a0
  have a2 := past_acc a1
  have a3 := past_acc a2
  have a4 := past_acc a3
  have go0 := past_writable <| past_writable <| past_writable a4
  obtain ⟨_, z1, pl, go1⟩ := bind_ok.mp go0
  obtain ⟨rfl, u1, isPool⟩ := pool_ok pl (by omega)
  have q1 := u1.room; have q1' := u1.low
  have go2 := past_token <| past_quote <| past_key go1
  obtain ⟨_, z2, tr, go3⟩ := bind_ok.mp go2
  have n3 := near (a 3 (by decide)) top
  obtain ⟨u2, paid⟩ := treasury_purse tr (by omega)
    ⟨⟨Nat.le_trans q1' n3.1.1, n3.1.2⟩, ⟨Nat.le_trans q1' n3.2.1, n3.2.2⟩⟩
  have u := u1.trans u2
  have q2 := u.room; have q2' := u.low
  have held' := past_balance go3
  have due' := past_load held'
  generalize claimable (z2.readU64 _) (z2.readU64 _) = due at due'
  obtain ⟨-, go4⟩ := past_require due'
  obtain ⟨_, z3, lw, go5⟩ := bind_ok.mp go4
  obtain ⟨-, e3⟩ := lower_ok lw
  have go6 := past_load go5
  obtain ⟨_, z4, st, go7⟩ := bind_ok.mp go6
  have e4 := store64_ok.mp st
  obtain ⟨args, z5, al, go8⟩ := bind_ok.mp go7
  obtain ⟨_, z6, w6, go9⟩ := bind_ok.mp go8
  obtain ⟨_, z7, w7, go10⟩ := bind_ok.mp go9
  obtain ⟨_, z8, tx, go11⟩ := bind_ok.mp go10
  have last := past_balance go11
  have e8 : t = z8 := (require_ok.mp last).2
  let V := Opens s arr 0 [1, 3]
  have g1 : Goes 216 room (Slots s arr 5) V (role s arr 0) s z2 :=
    .uses u ((setting_ok tr).trans (setting_ok pl)) (housed_slots i spaced lens) top p0
  have g2 : Goes 0 room (Slots s arr 5) V (role s arr 0) z2 z3 := by
    rw [e3]
    exact .put g1.lets.housed k0 (.inl rfl) (o := Pool.treasuryHeld) (by decide) fun q h => by
      have : Pool.treasuryHeld.toNat = 624 := rfl
      unfold Kept at h; omega
  have g3 : Goes 0 room (Slots s arr 5) V (role s arr 0) z3 z4 := by
    rw [e4]
    exact .put g2.lets.housed k0 (.inl rfl) (o := Pool.treasuryPaid) (by decide) fun q h => by
      have : Pool.treasuryPaid.toNat = 544 := rfl
      unfold Kept at h; omega
  have sub : ∀ y, V y → Slots s arr 5 y := by
    rintro y (rfl | ⟨j, m, rfl⟩)
    · exact k0
    · exact ⟨j, by simp only [List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl <;> decide, rfl⟩
  have g4 := (g1.trans g2 sub).trans g3 sub
  have q4 := g4.ran.room; have q4' := g4.ran.low
  obtain ⟨us, sp, e, m1, m2⟩ := prepared (mint := role s arr 2) (amount := due) al (by omega)
  have e7 : z7 = (z5.writeU64 (args + 0) (role s arr 2)).writeU64 (args + 8) due := by
    rw [store64_ok.mp w7, store64_ok.mp w6]
  rw [← e7] at us sp m1 m2
  have g5 := g4.trans (.uses us ((setting_ok w7).trans ((setting_ok w6).trans (setting_ok al))) g4.lets.housed (by omega) p0) sub
  have q5 := g5.ran.room; have q5' := g5.ran.low
  have sent := transfer_sent tx (by omega) (by omega) (by rw [sp]; omega) (a 1 (by decide)) (by rw [m1]; exact a 2 (by decide))
    (a 3 (by decide)) p0
  rw [m1, m2] at sent
  have nm (j : UInt64) (l : j.toNat < 5) : readPubkey z7 (role s arr j + 8) = nameOf s arr j := g5.lets.names _ ⟨j, l, rfl⟩
  have g6 : Goes 512 room (Slots s arr 5) V (role s arr 0) z7 z8 := by
    refine .sent sent.1 g5.lets.housed k0 (fun x m => ?_) (fun x m w => ?_) fun x m w => ?_ <;>
      simp only [transfers, List.mem_cons, List.not_mem_nil, or_false] at m <;> rcases m with rfl | rfl | rfl | rfl
    · exact ⟨1, by decide, rfl⟩
    · exact ⟨2, by decide, rfl⟩
    · exact ⟨3, by decide, rfl⟩
    · exact k0
    · exact .inr ⟨1, by simp, rfl⟩
    · exact absurd rfl w
    · exact .inr ⟨3, by simp, rfl⟩
    · exact absurd rfl w
    · rw [nm 0 (by decide), nm 1 (by decide)]; exact kp 1 (by simp)
    · exact absurd rfl w
    · rw [nm 0 (by decide), nm 3 (by decide)]; exact kp 3 (by simp)
    · exact absurd rfl w
  rw [e8]
  exact ⟨pool_back isPool (Uses.refl s) (near p0 top) own, paid.back u1 n3,
      (g5.trans g6 sub).passes i spaced⟩

/-! ### CollectLpRequest -/

instance (d m : UInt64) : Silent (requireDestinationWritable d m) := by silent [requireDestinationWritable]
instance (a p : UInt64) : Silent (collectAccounts a p) := by silent [collectAccounts]
instance (d m o w : UInt64) : Silent (checkComponent d m o w) := by silent [checkComponent]
instance (a p g : UInt64) : Silent (lpRequest a p g) := by silent [lpRequest, requestSeeds]

theorem past_destination {α : Type} {d m : UInt64} {f : Unit → SolanaM α} {a : α} {s t : SvmState}
    (h : (requireDestinationWritable d m >>= f) s = .ok a t) : f () s = .ok a t := by
  obtain ⟨_, s1, w, h1⟩ := bind_ok.mp h
  have e : s1 = s := by
    unfold requireDestinationWritable at w
    split at w
    · exact writes_ok w
    · exact (pure_ok.mp w).2
  rwa [e] at h1

theorem collecting_same {arr p : UInt64} {u : Unit} {s t : SvmState} (h : collectAccounts arr p s = .ok u t) : t = s := by
  steps [collectAccounts, acc_ok, key_ok, quote_ok, token_ok] at h
  exact h.2.2.2.2.2

/-- A component that is owed goes to a token account of the mint that the owner controls and that is not frozen. -/
theorem component_usable {dest mint owner owed : UInt64} {u : Unit} {s t : SvmState}
    (h : checkComponent dest mint owner owed s = .ok u t) :
    t = s ∧ (owed ≠ 0 → Usable s dest (readPubkey s (mint + 8)) (readPubkey s owner)) := by
  unfold checkComponent at h
  split at h
  · obtain ⟨z, rfl⟩ := require_ok.mp h
    exact ⟨rfl, fun n => absurd (eq_of_beq z) n⟩
  split at h
  · rename_i z
    obtain ⟨_, _, k, h1⟩ := bind_ok.mp h
    exact ⟨(require_ok.mp h1).2.trans (mint_ok k).1, fun n => absurd (eq_of_beq z) n⟩
  · obtain ⟨_, _, k, h1⟩ := bind_ok.mp h
    obtain ⟨yes, e⟩ := require_ok.mp h1
    obtain ⟨e', good⟩ := usable_ok k
    exact ⟨e.trans e', fun _ => good yes⟩

theorem component_ok {dest mint owner owed : UInt64} {u : Unit} {s t : SvmState}
    (h : checkComponent dest mint owner owed s = .ok u t) :
    t = s ∧ (owed ≠ 0 → Purse s dest (readPubkey s owner)) :=
  (component_usable h).imp id fun k n => .of (k n)

/-- A payment out of an escrow, prepared in the two words at `args`: at most one transfer, none for zero. -/
theorem escrow_goes {room : UInt64 → Nat} {K V : UInt64 → Prop} {token escrow dest mint amount pool args : UInt64} {s t : SvmState}
    (h : payFromEscrow token escrow dest pool args s = .ok () t) (m1 : s.readU64 args = mint) (m2 : s.readU64 (args + 8) = amount)
    (stack : 512 ≤ s.stackSp.toNat) (top : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (arg : s.stackSp.toNat ≤ args.toNat ∧ args.toNat + 16 ≤ ACC_MEM_LO.toNat) (housed : Housed room K s)
    (k : K escrow ∧ K mint ∧ K dest ∧ K pool) (v : amount ≠ 0 → V escrow ∧ V dest)
    (away : amount ≠ 0 → readPubkey s (pool + 8) ≠ readPubkey s (escrow + 8) ∧
      readPubkey s (pool + 8) ≠ readPubkey s (dest + 8)) : Goes 512 room K V pool s t := by
  obtain ⟨k1, k2, k3, k4⟩ := k
  have p1 := housed.accounts _ k4
  unfold payFromEscrow at h
  have go := past_load h
  rw [m2] at go
  by_cases z : amount = 0
  · rw [ite_eq_right (by simpa using z)] at go
    rw [(pure_ok.mp go).2]
    exact .same (Ran.wide (Uses.refl s).ran (Nat.zero_le _)) (Lets.low housed rfl fun _ _ => rfl) (Same.refl _ _) p1
  · rw [ite_eq_left (by simpa using z)] at go
    have sent := transfer_sent go stack top arg (housed.accounts _ k1) (by rw [m1]; exact housed.accounts _ k2)
      (housed.accounts _ k3) p1
    rw [m1, m2] at sent
    obtain ⟨v1, v2⟩ := v z
    obtain ⟨n1, n2⟩ := away z
    refine .sent sent.1 housed k4 (fun x m => ?_) (fun x m w => ?_) fun x m w => ?_ <;>
      simp only [transfers, List.mem_cons, List.not_mem_nil, or_false] at m <;> rcases m with rfl | rfl | rfl | rfl
    · exact k1
    · exact k2
    · exact k3
    · exact k4
    · exact v1
    · exact absurd rfl w
    · exact v2
    · exact absurd rfl w
    · exact n1
    · exact absurd rfl w
    · exact n2
    · exact absurd rfl w

/-- The payment of one component: at most one transfer, none for zero. -/
theorem component_goes {n : Nat} {room : UInt64 → Nat} {K V : UInt64 → Prop} {arr escrow dest mint amount pool : UInt64} {s t :
    SvmState}
    (h : payComponent arr escrow dest mint amount s = .ok () t) (i : Input s arr n) (l : 9 < n)
    (hp : role s arr 1 = pool) (stack : 528 ≤ s.stackSp.toNat) (housed : Housed room K s)
    (k : K escrow ∧ K mint ∧ K dest ∧ K (pool))
    (sub : ∀ y, V y → K y) (v : amount ≠ 0 → V escrow ∧ V dest)
    (away : amount ≠ 0 → readPubkey s (pool + 8) ≠ readPubkey s (escrow + 8) ∧
      readPubkey s (pool + 8) ≠ readPubkey s (dest + 8)) : Goes 528 room K V (pool) s t := by
  subst hp
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  obtain ⟨k1, k2, k3, k4⟩ := k
  have p1 := housed.accounts _ k4
  unfold payComponent at h
  obtain ⟨args, z0, al, a0⟩ := bind_ok.mp h
  obtain ⟨_, z1, w1, a1⟩ := bind_ok.mp a0
  obtain ⟨_, z2, w2, a2⟩ := bind_ok.mp a1
  obtain ⟨us, sp, e, m1, m2⟩ := prepared (mint := mint) (amount := amount) al (by omega)
  have e2 : z2 = (z0.writeU64 (args + 0) mint).writeU64 (args + 8) amount := by rw [store64_ok.mp w2, store64_ok.mp w1]
  rw [← e2] at us sp m1 m2
  have a3 := past_acc a2
  have a4 := past_acc a3
  rw [i.same us.ran 9 (by simp; omega), i.same us.ran 1 (by simp; omega)] at a4
  have q := us.room; have q' := us.low
  have g1 : Goes 16 room K V (role s arr 1) s z2 :=
    .uses us ((setting_ok w2).trans ((setting_ok w1).trans (setting_ok al))) housed (by omega) p1
  have nm {y : UInt64} (m : K y) : readPubkey z2 (y + 8) = readPubkey s (y + 8) := g1.lets.names _ m
  exact g1.trans (escrow_goes a4 m1 m2 (by omega) (by omega) (by rw [sp]; omega) g1.lets.housed ⟨k1, k2, k3, k4⟩ v (by
    rw [nm k4, nm k1, nm k3]; exact away)) sub

/-- The accounts that a collection of the request at position 2 may write by a transfer: an escrow and the user's account, for each
    component that is owed. -/
def sentTo (s : SvmState) (arr : UInt64) : List UInt64 :=
  (if s.readU64 (role s arr 2 + 88 + Req.owedQuote) = 0 then [] else [3, 5]) ++
    if s.readU64 (role s arr 2 + 88 + Req.owedShares) = 0 then [] else [4, 6]

theorem sent_from {s : SvmState} {arr j : UInt64} (m : j ∈ sentTo s arr) :
    s.readU64 (role s arr 2 + 88 + Req.owedQuote) ≠ 0 ∧ (j = 3 ∨ j = 5) ∨
      s.readU64 (role s arr 2 + 88 + Req.owedShares) ≠ 0 ∧ (j = 4 ∨ j = 6) := by
  unfold sentTo at m
  rcases List.mem_append.mp m with m | m
  · split at m
    · exact absurd m List.not_mem_nil
    · rename_i n; exact .inl ⟨n, by simpa using m⟩
  · split at m
    · exact absurd m List.not_mem_nil
    · rename_i n; exact .inr ⟨n, by simpa using m⟩

theorem sent_among {s : SvmState} {arr j : UInt64} (m : j ∈ sentTo s arr) : j.toNat < 10 := by
  rcases sent_from m with ⟨-, rfl | rfl⟩ | ⟨-, rfl | rfl⟩ <;> decide

theorem sent_quote {s : SvmState} {arr : UInt64} (n : s.readU64 (role s arr 2 + 88 + Req.owedQuote) ≠ 0) :
    3 ∈ sentTo s arr ∧ 5 ∈ sentTo s arr := by
  unfold sentTo; rw [ite_eq_right n]; exact ⟨by simp, by simp⟩

theorem sent_shares {s : SvmState} {arr : UInt64} (n : s.readU64 (role s arr 2 + 88 + Req.owedShares) ≠ 0) :
    4 ∈ sentTo s arr ∧ 6 ∈ sentTo s arr := by
  unfold sentTo; rw [ite_eq_right n]; exact ⟨by simp, by simp⟩

/-- **`CollectLpRequest`** lowers two counters of the pool, closes the request at position 2, and writes only the accounts of the
    transfers besides (`sentTo`). -/
theorem collect_pass {arr program : UInt64} {s t : SvmState} {room : UInt64 → Nat} (i : Input s arr 10) (own : Near s program)
    (stack : 4096 ≤ s.stackSp.toNat) (run : collectRequest arr program s = .ok () t) (spaced : Spaced room s arr 10)
    (lens : Lengths room s arr 10) (kp : KeyApart s arr 1 (sentTo s arr)) :
    IsPool s (role s arr 1) program ∧ LpRequestSteps.IsRequest s (role s arr 2) (role s arr 1) program ∧
      LpRedeemSteps.ClosedRequest t (role s arr 2) ∧
      (∀ j ∈ sentTo s arr, j ∈ [(3 : UInt64), 4] ∨ Purse s (role s arr j) (nameOf s arr 0)) ∧
      Passes s t arr 10 1 [2] (sentTo s arr) := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  have a (j : UInt64) (l : j.toNat < 10) : Account (role s arr j) := i.acc j l
  have p1 := a 1 (by decide)
  have sl (j : UInt64) (l : j.toNat < 10) : Slots s arr 10 (role s arr j) := ⟨j, l, rfl⟩
  have n1 := near p1 top; have n2 := near (a 2 (by decide)) top
  have n5 := near (a 5 (by decide)) top; have n6 := near (a 6 (by decide)) top
  unfold collectRequest at run
  have a0 := past_acc run
  have a1 := past_acc a0
  have a2 := past_acc a1
  obtain ⟨_, s1, sg, a3⟩ := bind_ok.mp a2
  rw [(signed_ok.mp sg).2] at a3
  have a4 := past_writable <| past_writable <| past_writable a3
  have a5 := past_writable (past_acc a4)
  have a6 := past_writable (past_acc a5)
  have a7 := past_acc a6
  have a8 := past_destination (past_acc a7)
  have a9 := past_acc a8
  have b0 := past_destination (past_acc a9)
  obtain ⟨_, z1, pl, b1⟩ := bind_ok.mp b0
  obtain ⟨rfl, u1, isPool⟩ := pool_ok pl (by omega)
  have q1 := u1.room; have q1' := u1.low
  obtain ⟨_, _, ca, b2⟩ := bind_ok.mp b1
  rw [collecting_same ca] at b2
  obtain ⟨_, z2, rq, b3⟩ := bind_ok.mp b2
  have up {x : UInt64} (n : Near s x) : Near z1 x := ⟨Nat.le_trans q1' n.1, n.2⟩
  obtain ⟨rfl, u2, asks⟩ := LpRequestSteps.request_ok rq (by omega) (up n2.2)
  have u := u1.trans u2
  have q2 := u.room; have q2' := u.low
  have b4 := (past_require (past_byte b3)).2
  have b5 := past_key b4
  have b6 := past_load b5
  have b7 := past_load b6
  have w1 : z2.readU64 (role s arr 2 + 88 + Req.owedQuote) = s.readU64 (role s arr 2 + 88 + Req.owedQuote) :=
    u.word n2.2 (by decide)
  have w2 : z2.readU64 (role s arr 2 + 88 + Req.owedShares) = s.readU64 (role s arr 2 + 88 + Req.owedShares) :=
    u.word n2.2 (by decide)
  rw [w1, w2] at b7
  have rz (j : UInt64) (l : j.toNat < 10) : z2.readU64 (arr + 8 * j) = role s arr j := i.same u.ran j l
  have b8' := past_acc b7
  have b8 := past_acc b8'
  rw [rz 5 (by decide), rz 7 (by decide)] at b8
  obtain ⟨_, _, c1, b9⟩ := bind_ok.mp b8
  obtain ⟨e1, good1⟩ := component_ok c1
  rw [e1] at b9
  have d0' := past_acc b9
  have d0 := past_acc d0'
  rw [rz 6 (by decide), rz 8 (by decide)] at d0
  obtain ⟨_, _, c2, d1⟩ := bind_ok.mp d0
  obtain ⟨e2, good2⟩ := component_ok c2
  rw [e2] at d1
  obtain ⟨_, z3, l1, d2⟩ := bind_ok.mp d1
  obtain ⟨_, z4, l2, d3⟩ := bind_ok.mp d2
  have e3 := (lower_ok l1).2
  have e4 := (lower_ok l2).2
  have sub : ∀ y, Opens s arr 1 (sentTo s arr) y → Slots s arr 10 y := by
    rintro y (rfl | ⟨j, m, rfl⟩)
    · exact sl 1 (by decide)
    · exact sl j (sent_among m)
  have g1 : Goes 416 room (Slots s arr 10) (Opens s arr 1 (sentTo s arr)) (role s arr 1) s z2 :=
    .uses u ((setting_ok rq).trans (setting_ok pl)) (housed_slots i spaced lens) top p1
  have g2 : Goes 0 room (Slots s arr 10) (Opens s arr 1 (sentTo s arr)) (role s arr 1) z2 z3 := by
    rw [e3]
    exact .put g1.lets.housed (sl 1 (by decide)) (.inl rfl) (o := Pool.owedQuote) (by decide) fun q h => by
      have : Pool.owedQuote.toNat = 576 := rfl
      unfold Kept at h; omega
  have g3 : Goes 0 room (Slots s arr 10) (Opens s arr 1 (sentTo s arr)) (role s arr 1) z3 z4 := by
    rw [e4]
    exact .put g2.lets.housed (sl 1 (by decide)) (.inl rfl) (o := Pool.owedShares) (by decide) fun q h => by
      have : Pool.owedShares.toNat = 584 := rfl
      unfold Kept at h; omega
  have g4 := (g1.trans g2 sub).trans g3 sub
  have r4 (j : UInt64) (l : j.toNat < 10) : z4.readU64 (arr + 8 * j) = role s arr j := i.same g4.ran j l
  have d41 := past_acc d3
  have d42 := past_acc d41
  have d4 := past_acc d42
  rw [r4 3 (by decide), r4 5 (by decide), r4 7 (by decide)] at d4
  obtain ⟨_, z5, y1, d5⟩ := bind_ok.mp d4
  have q4 := g4.ran.room; have q4' := g4.ran.low
  have nm {z : SvmState} {k : Nat} (g : Goes k room (Slots s arr 10) (Opens s arr 1 (sentTo s arr)) (role s arr 1) s z) (j : UInt64)
      (l : j.toNat < 10) : readPubkey z (role s arr j + 8) = nameOf s arr j := g.lets.names _ (sl j l)
  have g5 := component_goes (room := room) (K := Slots s arr 10) (V := Opens s arr 1 (sentTo s arr)) y1 (i.keep g4.ran) (by decide)
    (r4 1 (by decide)) (by omega)
    g4.lets.housed ⟨sl 3 (by decide), sl 7 (by decide), sl 5 (by decide), sl 1 (by decide)⟩ sub
    (fun n => ⟨.inr ⟨3, (sent_quote n).1, rfl⟩, .inr ⟨5, (sent_quote n).2, rfl⟩⟩) (fun n => by
      rw [nm g4 1 (by decide), nm g4 3 (by decide), nm g4 5 (by decide)]
      exact ⟨kp 3 (sent_quote n).1, kp 5 (sent_quote n).2⟩)
  have g6 := g4.trans g5 sub
  have r6 (j : UInt64) (l : j.toNat < 10) : z5.readU64 (arr + 8 * j) = role s arr j := i.same g6.ran j l
  have q6 := g6.ran.room; have q6' := g6.ran.low
  have d61 := past_acc d5
  have d62 := past_acc d61
  have d6 := past_acc d62
  rw [r6 4 (by decide), r6 6 (by decide), r6 8 (by decide)] at d6
  obtain ⟨_, z6, y2, d7⟩ := bind_ok.mp d6
  have g7 := component_goes (room := room) (K := Slots s arr 10) (V := Opens s arr 1 (sentTo s arr)) y2 (i.keep g6.ran) (by decide)
    (r6 1 (by decide)) (by omega)
    g6.lets.housed ⟨sl 4 (by decide), sl 8 (by decide), sl 6 (by decide), sl 1 (by decide)⟩ sub
    (fun n => ⟨.inr ⟨4, (sent_shares n).1, rfl⟩, .inr ⟨6, (sent_shares n).2, rfl⟩⟩) (fun n => by
      rw [nm g6 1 (by decide), nm g6 4 (by decide), nm g6 6 (by decide)]
      exact ⟨kp 4 (sent_shares n).1, kp 6 (sent_shares n).2⟩)
  have g8 := (g6.trans g7 sub).passes i spaced
  obtain ⟨shut, rest⟩ := LpRedeemSteps.request_closed d7 (a 2 (by decide)) (a 0 (by decide)) (i.apart 2 0 (by decide) (by decide))
  have stays (j : UInt64) (l : j.toNat < 10) (n : role s arr j ≠ role s arr 2) : Same (role s arr j) z6 t := fun b mb => by
    have m1 := mb.1; have m2 := mb.2.1; have m3 := mb.2.2
    refine rest b (show b.toNat < (role s arr 2).toNat ∨ (role s arr 2).toNat + 296 ≤ b.toNat from ?_)
      (show b.toNat < (role s arr 0).toNat + 72 ∨ (role s arr 0).toNat + 80 ≤ b.toNat from ?_)
    · rcases i.apart 2 j (by decide) l with e | e | e
      · exact absurd e.symm n
      · change (role s arr 2).toNat + 10328 ≤ (role s arr j).toNat at e; omega
      · change (role s arr j).toNat + 10328 ≤ (role s arr 2).toNat at e; omega
    · rcases i.apart 0 j (by decide) l with e | e | e
      · change role s arr 0 = role s arr j at e; rw [e]; omega
      · change (role s arr 0).toNat + 10328 ≤ (role s arr j).toNat at e; omega
      · change (role s arr j).toNat + 10328 ≤ (role s arr 0).toNat at e; omega
  have asksS := asks.same u1 n2 n1.1 own
  have owner : readPubkey z2 (AccountView.keyPtr (role s arr 0)) = nameOf s arr 0 :=
    u.name (near (a 0 (by decide)) top).1 (o := 8) (by decide)
  have two : role s arr 1 ≠ role s arr 2 := fun e => by
    have x : s.readU64 (role s arr 2 + 80) = requestSize := asksS.size
    rw [← e, isPool.2.1] at x
    exact absurd x (by decide)
  have pool := stays 1 (by decide) two
  refine ⟨isPool, asksS, shut, fun j m => ?_, g8.head.trans (heading_of pool), fun q h => (pool.word p1 h.small).trans
      (g8.words q h),
    fun j l x y z => (g8.spares j l x (fun _ m => absurd m List.not_mem_nil) z).trans
      (stays j l fun e => y 2 (by simp) (by unfold nameOf; rw [e])), fun U j l _ fair q => by
      by_cases e : role s arr j = role s arr 2
      · rw [e]; exact Plain.closed (a 2 (by decide)) fun y m => shut y (.inr ⟨m.1, by
          have m1 : (role s arr 2).toNat + 80 ≤ y.toNat := m.1
          have m2 : y.toNat < (role s arr 2).toNat + 88 := m.2
          change y.toNat < (role s arr 2).toNat + 296
          omega⟩)
      · exact (g8.plain U j l (fun _ m => absurd m List.not_mem_nil) fair q).same (a j l) (stays j l e)⟩
  rcases sent_from m with ⟨n, rfl | rfl⟩ | ⟨n, rfl | rfl⟩
  · exact .inl (by simp)
  · exact .inr (owner ▸ (good1 n).back u n5)
  · exact .inl (by simp)
  · exact .inr (owner ▸ (good2 n).back u n6)

/-! ### An account that an instruction closes -/

/-- The account was closed: no owner, no data. -/
def Shut (t : SvmState) (x : UInt64) : Prop := ∀ y : UInt64, x.toNat + 40 ≤ y.toNat ∧ y.toNat < x.toNat + 72 ∨
  x.toNat + 80 ≤ y.toNat ∧ y.toNat < x.toNat + 96 → t.mem y = 0

/-- The mark of a request is there: the account was not closed, it is a receipt. -/
def Receipt (t : SvmState) (x : UInt64) : Prop := t.readU64 (x + 88) = requestMagic

end PerpUpG0004.LpPassing
