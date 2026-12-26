/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Whose account a payment goes to, for the three payouts that LpCollected.lean and LpExecuted.lean do not cover:
  `CollectLpRequest`, `CancelLpRequest` and `RedeemResolved`. Each theorem gives the orders of the instruction in their sequence,
  with exact amounts, and says of the account that is paid whom it belongs to: it is a token account of the right mint, it is not
  frozen, and its recorded authority is the user of the request, or the signer whose shares are burned. What cannot be paid stays
  owed to the same user, as a receipt. LpDepositValue.lean says it for the execution of a deposit.

  The statements are about the orders of the Wrapper. That an accepted order moves the ordered amount, and that only the recorded
  authority disposes of a token account, is the part of the Token program and, for `RedeemResolved`, of Core as well. A token
  account can also have a delegate or an authority to close it: no statement here excludes them.
-/
import PerpUpG0004.LpTerminal
import PerpUpG0004.LpCohortSettled
import PerpUpG0004.LpExecuteSteps

set_option autoImplicit false

namespace PerpUpG0004.LpPayees

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0004.Wrapper
open PerpUpG0004.LpSteps PerpUpG0004.LpFeeCalls PerpUpG0004.LpFeesSettled PerpUpG0004.LpCohortCalls PerpUpG0004.LpCohortStages
open PerpUpG0004.LpRedeemSteps PerpUpG0004.LpRequestSteps PerpUpG0004.LpPassing PerpUpG0004.LpCancelled PerpUpG0004.LpTerminal
open PerpUpG0004.LpCollected (role name_at byte_at usable_moved)
open PerpUpG0004.LpCohortSettled (valuing withdrawals_same)
open PerpUpG0004.LpExecuteSteps (record_ran)
open PerpUpG0004.LpBank (nameOf)
open PerpUpG0004.CallRules (KeyApart)
open PerpUpG0004.CallFrame (Housed Same Spaced Lengths Slots housed_slots)

/-! ### An order to pay a person -/

/-- The order `c`, and the account that it pays: in the state `s` this is a token account of the mint that the order names, it is
    not frozen, and `person` is its authority. -/
def Pays (s : SvmState) (person : Pubkey) (c : Transfer) : Calls := fun m j =>
  Asks c m j ∧ Usable s c.dest (readPubkey s (c.mint + 8)) person

instance (s : SvmState) (x : UInt64) (m o : Pubkey) : Decidable (Usable s x m o) := by unfold Usable; infer_instance

/-- An amount of zero is no order. -/
def paying (s : SvmState) (person : Pubkey) (c : Transfer) : List Calls := if c.amount = 0 then [] else [Pays s person c]

section
variable {s z : SvmState} {person : Pubkey} {token escrow mint dest pool amount : UInt64}

/-- A payment out of an escrow that is prepared in the two words at `args`. For zero nothing happens. -/
theorem escrow_pays {args : UInt64} (m1 : z.readU64 args = mint) (m2 : z.readU64 (args + 8) = amount)
    (stack : 512 ≤ z.stackSp.toNat) (top : z.stackSp.toNat < ACC_MEM_LO.toNat)
    (arg : z.stackSp.toNat ≤ args.toNat ∧ args.toNat + 16 ≤ ACC_MEM_LO.toNat) (a1 : Account escrow) (a2 : Account mint)
    (a3 : Account dest) (a4 : Account pool) (good : amount ≠ 0 → Usable s dest (readPubkey s (mint + 8)) person) :
    Runs (paying s person ⟨token, escrow, mint, dest, pool, amount⟩) (fun t => Ran 512 z t ∧ (amount = 0 → t = z))
      (payFromEscrow token escrow dest pool args) z := by
  by_cases n : amount = 0
  · rw [paying, ite_eq_left n]
    unfold payFromEscrow
    refine next_load64 ?_
    rw [m2, n, ite_eq_right (by decide)]
    exact .done fun _ t e => by
      obtain ⟨-, rfl⟩ := pure_ok.mp e
      exact ⟨((Uses.refl _).more (Nat.zero_le _)).ran, fun _ => rfl⟩
  · have go := escrow_runs (token := token) (c := Pays s person ⟨token, escrow, mint, dest, pool, amount⟩) (K := Account)
      (W := Account) stack top arg a1 (by rw [m1]; exact a2) a3 a4 (by
        rw [m1]
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨a1, a2, a3, a4⟩) a1 a3 (fun _ h => h) (fun m j _ p => by
        rw [m1, m2] at p; exact ⟨p, good n⟩)
    rw [m2, ite_eq_right n] at go
    rw [paying, ite_eq_right n]
    exact ⟨go.1, fun _ _ e => ⟨(go.2 _ _ e).1, fun q => absurd q n⟩⟩
end

/-! ### CollectLpRequest -/

/-- What an accepted collection has checked: the signer is the user of the request, the request waits for its collection, the two
    accounts that pay are the escrows of the pool, and the mints are the quote mint and the pool's share mint. The request is
    closed at the end. -/
structure RequestCollected (s t : SvmState) (a : UInt64 → UInt64) (program : UInt64) : Prop where
  signed : s.readU8 (a 0 + 1) ≠ 0
  user : readPubkey s (a 0 + 8) = readPubkey s (a 2 + 88 + Req.user)
  pool : IsPool s (a 1) program
  request : IsRequest s (a 2) (a 1) program
  collectible : s.readU8 (a 2 + 88 + Req.state) = 3
  escrows : readPubkey s (a 3 + 8) = readPubkey s (a 1 + 88 + Pool.depositEscrow) ∧
    readPubkey s (a 4 + 8) = readPubkey s (a 1 + 88 + Pool.shareEscrow)
  mints : readPubkey s (a 7 + 8) = quoteMint ∧ readPubkey s (a 8 + 8) = readPubkey s (a 1 + 88 + Pool.shareMint)
  token : readPubkey s (a 9 + 8) = tokenProgram
  closed : ClosedRequest t (a 2)

theorem collecting_ok {arr p : UInt64} {u : Unit} {s t : SvmState} (h : collectAccounts arr p s = .ok u t) : t = s ∧
    readPubkey s (role s arr 3 + 8) = readPubkey s (p + Pool.depositEscrow) ∧
    readPubkey s (role s arr 4 + 8) = readPubkey s (p + Pool.shareEscrow) ∧ readPubkey s (role s arr 7 + 8) = quoteMint ∧
    readPubkey s (role s arr 8 + 8) = readPubkey s (p + Pool.shareMint) ∧ readPubkey s (role s arr 9 + 8) = tokenProgram := by
  refine ⟨collecting_same h, ?_⟩
  unfold collectAccounts at h
  obtain ⟨_, _, k1, h⟩ := bind_ok.mp (past_acc h)
  obtain ⟨k1, e⟩ := key_ok.mp k1
  rw [e] at h
  obtain ⟨_, _, k2, h⟩ := bind_ok.mp (past_acc h)
  obtain ⟨k2, e⟩ := key_ok.mp k2
  rw [e] at h
  obtain ⟨_, _, k3, h⟩ := bind_ok.mp (past_acc h)
  obtain ⟨k3, e⟩ := quote_ok.mp k3
  rw [e] at h
  obtain ⟨_, _, k4, h⟩ := bind_ok.mp (past_acc h)
  obtain ⟨k4, e⟩ := key_ok.mp k4
  rw [e] at h
  have h := past_acc h
  exact ⟨k1, k2, k3, k4, (token_ok.mp h).1⟩

theorem writable_same {d m : UInt64} {u : Unit} {s t : SvmState} (h : requireDestinationWritable d m s = .ok u t) : t = s := by
  unfold requireDestinationWritable at h
  split at h
  · exact writes_ok h
  · exact (pure_ok.mp h).2

section
variable {arr program : UInt64} {s z : SvmState}

theorem component_pays {n : Nat} {escrow dest mint amount pool : UInt64} {person : Pubkey} (i : Input z arr n) (l : 9 < n)
    (ht : role z arr 9 = role s arr 9) (hp : role z arr 1 = pool) (stack : 528 ≤ z.stackSp.toNat) (a1 : Account escrow)
    (a2 : Account mint) (a3 : Account dest) (good : amount ≠ 0 → Usable s dest (readPubkey s (mint + 8)) person) :
    Runs (paying s person ⟨role s arr 9, escrow, mint, dest, pool, amount⟩) (Ran 528 z)
      (payComponent arr escrow dest mint amount) z := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have p1 : Account pool := hp ▸ i.acc 1 (by simp; omega)
  unfold payComponent
  refine .next fun args z0 al => .next fun _ z1 w1 => .next fun _ z2 w2 => next_acc <| next_acc ?_
  obtain ⟨us, sp, e, m1, m2⟩ := prepared (mint := mint) (amount := amount) al (by omega)
  have e2 : z2 = (z0.writeU64 (args + 0) mint).writeU64 (args + 8) amount := by rw [store64_ok.mp w2, store64_ok.mp w1]
  rw [← e2] at us sp m1 m2
  have q := us.room; have q' := us.low
  rw [i.same us.ran 9 (by simp; omega), i.same us.ran 1 (by simp; omega), show z.readU64 (arr + 8 * 1) = pool from hp,
    show z.readU64 (arr + 8 * 9) = role s arr 9 from ht]
  have go := escrow_pays (token := role s arr 9) m1 m2 (by omega) (by omega) (by rw [sp]; omega) a1 a2 a3 p1 good
  exact ⟨go.1, fun _ _ r => Ran.wide (us.ran.trans (go.2 _ _ r).1) (by decide)⟩

/-- **The collection of what a request is owed.** At most two orders go out: the owed quote amount from the deposit escrow to
    account 5, and the owed shares from the share escrow to account 6. An amount of zero is no order. At the entry each account
    that is paid is a token account of its mint, not frozen, with the user that the request records as its authority. An accepted
    run was signed by this user. Nothing is assumed about the called program. -/
theorem receipt_orders (i : Input s arr 10) (own : Near s program) (stack : 4096 ≤ s.stackSp.toNat) :
    let a := role s arr
    let user := readPubkey s (a 2 + 88 + Req.user)
    Runs (paying s user ⟨a 9, a 3, a 7, a 5, a 1, s.readU64 (a 2 + 88 + Req.owedQuote)⟩ ++
        paying s user ⟨a 9, a 4, a 8, a 6, a 1, s.readU64 (a 2 + 88 + Req.owedShares)⟩)
      (fun t => RequestCollected s t a program) (collectRequest arr program) s := by
  intro a user
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  have ac (j : UInt64) (l : j.toNat < 10) : Account (a j) := i.acc j l
  have n (j : UInt64) (l : j.toNat < 10) := near (ac j l) top
  unfold collectRequest
  refine next_acc <| next_acc <| next_acc <| next_signed fun signed => next_writes <| next_writes <| next_writes <|
    next_acc <| next_writes <| next_acc <| next_writes <| next_acc <| next_acc <| next_same writable_same <|
    next_acc <| next_acc <| next_same writable_same <| .next fun _ z1 pl => ?_
  obtain ⟨rfl, u1, isPool⟩ := pool_ok pl (by omega)
  have q1 := u1.room; have q1' := u1.low
  refine .next fun _ _ ca => ?_
  obtain ⟨e, c3, c4, c7, c8, c9⟩ := collecting_ok ca
  rw [e]
  refine .next fun _ z2 rq => ?_
  have n2 := n 2 (by decide)
  obtain ⟨rfl, u2, asks⟩ := request_ok rq (by omega) ⟨Nat.le_trans q1' n2.2.1, n2.2.2⟩
  have u := u1.trans u2
  have q2 := u.room; have q2' := u.low
  refine next_load8 <| next_require fun ready => next_key fun mine => next_load64 <| next_load64 ?_
  have w1 : z2.readU64 (role s arr 2 + 88 + Req.owedQuote) = s.readU64 (role s arr 2 + 88 + Req.owedQuote) :=
    u.word n2.2 (by decide)
  have w2 : z2.readU64 (role s arr 2 + 88 + Req.owedShares) = s.readU64 (role s arr 2 + 88 + Req.owedShares) :=
    u.word n2.2 (by decide)
  have rz (j : UInt64) (l : j.toNat < 10) : z2.readU64 (arr + 8 * j) = role s arr j := i.same u.ran j l
  have kz (j : UInt64) (l : j.toNat < 10) : readPubkey z2 (role s arr j + 8) = readPubkey s (role s arr j + 8) :=
    u.name (n j l).1 (by decide)
  have k1 (j : UInt64) (l : j.toNat < 10) : readPubkey z1 (role z1 arr j + 8) = readPubkey s (role s arr j + 8) := by
    rw [show role z1 arr j = role s arr j from i.same u1.ran j l]; exact u1.name (n j l).1 (by decide)
  have mine' : readPubkey s (a 0 + 8) = user := by
    have k : readPubkey z2 (role s arr 0 + 8) = readPubkey z2 (role s arr 2 + 88 + Req.user) := mine
    rw [kz 0 (by decide), u.name n2.2 (by decide)] at k
    exact k
  rw [w1, w2]
  refine next_acc <| next_acc ?_
  rw [rz 5 (by decide), rz 7 (by decide)]
  refine .next fun _ _ d1 => ?_
  obtain ⟨e1, good1⟩ := component_usable d1
  rw [e1]
  refine next_acc <| next_acc ?_
  rw [rz 6 (by decide), rz 8 (by decide)]
  refine .next fun _ _ d2 => ?_
  obtain ⟨e2, good2⟩ := component_usable d2
  rw [e2]
  refine .next fun _ z3 l1 => .next fun _ z4 l2 => ?_
  have who : readPubkey z2 (AccountView.keyPtr (role s arr 0)) = user := (kz 0 (by decide)).trans mine'
  rw [who, kz 7 (by decide)] at good1
  rw [who, kz 8 (by decide)] at good2
  have good1 (z : _) := (good1 z).same u (n 5 (by decide))
  have good2 (z : _) := (good2 z).same u (n 6 (by decide))
  have r4 : Ran 416 s z4 := by
    rw [(lower_ok l2).2, (lower_ok l1).2]
    exact ran_field (ran_field u.ran (ac 1 (by decide)) (by decide)) (ac 1 (by decide)) (by decide)
  have q4 := r4.room; have q4' := r4.low
  have r4' (j : UInt64) (l : j.toNat < 10) : z4.readU64 (arr + 8 * j) = role s arr j := i.same r4 j l
  refine next_acc <| next_acc <| next_acc ?_
  rw [r4' 3 (by decide), r4' 5 (by decide), r4' 7 (by decide)]
  have p1 := component_pays (s := s) (i.keep r4) (by decide) (r4' 9 (by decide)) (r4' 1 (by decide)) (by omega)
    (ac 3 (by decide)) (ac 7 (by decide)) (ac 5 (by decide)) good1
  refine .part p1.1 fun _ z5 y1 => ?_
  have r5 := r4.trans (p1.2 _ _ y1)
  have q5 := r5.room
  have r5' (j : UInt64) (l : j.toNat < 10) : z5.readU64 (arr + 8 * j) = role s arr j := i.same r5 j l
  refine next_acc <| next_acc <| next_acc ?_
  rw [r5' 4 (by decide), r5' 6 (by decide), r5' 8 (by decide), ← List.append_nil (paying _ _ _)]
  have p2 := component_pays (s := s) (i.keep r5) (by decide) (r5' 9 (by decide)) (r5' 1 (by decide)) (by omega)
    (ac 4 (by decide)) (ac 8 (by decide)) (ac 6 (by decide)) good2
  refine .part p2.1 fun _ z6 y2 => .done fun _ t cl => ?_
  have np := (n 1 (by decide)).2
  rw [k1 3 (by decide), u1.name np (by decide)] at c3
  rw [k1 4 (by decide), u1.name np (by decide)] at c4
  rw [k1 7 (by decide)] at c7
  rw [k1 8 (by decide), u1.name np (by decide)] at c8
  rw [k1 9 (by decide)] at c9
  refine ⟨signed, mine', isPool, asks.same u1 n2 (n 1 (by decide)).1 own, ?_, ⟨c3, c4⟩, ⟨c7, c8⟩, c9,
    (request_closed cl (ac 2 (by decide)) (ac 0 (by decide)) (i.apart 2 0 (by decide) (by decide))).1⟩
  have k := eq_of_beq ready
  rw [u.byte n2.2 (by decide)] at k
  exact UInt8.toNat_inj.mp (by simpa [stateCollectible] using congrArg UInt64.toNat k)
end

/-! ### CancelLpRequest -/

/-- The request at `x` is a receipt that is marked collectible, for `quote` and `shares`, with `person` as its user. That a
    collection is accepted, or that the escrows cover it, is not said. -/
structure Owes (t : SvmState) (x : UInt64) (person : Pubkey) (quote shares : UInt64) : Prop where
  collectible : t.readU8 (x + 88 + Req.state) = 3
  user : readPubkey t (x + 88 + Req.user) = person
  quote_ : t.readU64 (x + 88 + Req.owedQuote) = quote
  shares_ : t.readU64 (x + 88 + Req.owedShares) = shares

section
variable {way p x q m : UInt64} {s t : SvmState}

/-- What `recordEnd` leaves in the request: nothing new if nothing is owed, otherwise a receipt. -/
theorem record_noted (h : recordEnd way q m s = .ok () t) (hp : s.readU64 (way + Way.pool) = p)
    (hr : s.readU64 (way + Way.request) = x) (ap : Account p) (ax : Account x) (d : Aside p x) (n : x ≠ p) :
    (q = 0 ∧ m = 0 → t.readU8 (x + 88 + Req.state) = s.readU8 (x + 88 + Req.state)) ∧
      (¬ (q = 0 ∧ m = 0) → Owes t x (readPubkey s (x + 88 + Req.user)) q m) := by
  have put {z : SvmState} {o v : UInt64} (g : Same x s z) (l : o.toNat ≤ 4096) : Same x s (z.writeU64 (p + 88 + o) v) :=
    g.trans fun _ k => write_far z ap l (inside_far d n k)
  unfold recordEnd at h
  have h := past_load h
  have h := past_load h
  rw [hp, hr] at h
  simp only [data_at] at h
  obtain ⟨_, s1, r1, h⟩ := bind_ok.mp h
  obtain ⟨_, s2, r2, h⟩ := bind_ok.mp h
  steps [raise] at r1
  steps [raise] at r2
  have g2 : Same x s s2 := by rw [r2.2, r1.2]; exact put (put (Same.refl _ _) (by decide)) (by decide)
  have h := past_byte (past_load h)
  have last {s3 : SvmState} (g : Same x s s3) (k : (if (q != 0 || m != 0) = true then do
        storeU8 (x + 88) Req.state stateCollectible.toUInt8
        storeU64 (x + 88) Req.owedQuote q
        storeU64 (x + 88) Req.owedShares m
      else pure ()) s3 = .ok () t) : (q = 0 ∧ m = 0 → t.readU8 (x + 88 + Req.state) = s.readU8 (x + 88 + Req.state)) ∧
      (¬ (q = 0 ∧ m = 0) → Owes t x (readPubkey s (x + 88 + Req.user)) q m) := by
    by_cases z : q = 0 ∧ m = 0
    · rw [ite_eq_right (by simp [z.1, z.2])] at k
      rw [(pure_ok.mp k).2]
      exact ⟨fun _ => byte_at g ax (by decide), fun c => absurd z c⟩
    · have c : (q != 0 || m != 0) = true := by
        by_cases k0 : q = 0
        · have : m ≠ 0 := fun e => z ⟨k0, e⟩
          simp [this]
        · simp [k0]
      rw [ite_eq_left c] at k
      obtain ⟨_, _, k1, k⟩ := bind_ok.mp k
      rw [store8_ok.mp k1] at k
      obtain ⟨_, _, k2, k⟩ := bind_ok.mp k
      rw [store64_ok.mp k2] at k
      refine ⟨fun c => absurd c z, fun _ => ?_⟩
      rw [store64_ok.mp k]
      have big := ax.2
      have e0 := field_at ax (o := Req.state) (by decide)
      have e1 := field_at ax (o := Req.owedQuote) (by decide)
      have e2 := field_at ax (o := Req.owedShares) (by decide)
      have e3 := field_at ax (o := Req.user) (by decide)
      have n0 : Req.state.toNat = 11 := rfl
      have n1 : Req.owedQuote.toNat = 184 := rfl
      have n2 : Req.owedShares.toNat = 192 := rfl
      have n3 : Req.user.toNat = 48 := rfl
      refine ⟨?_, ?_, ?_, SvmState.readU64_writeU64_same ..⟩
      · rw [other_byte ax (by decide) (by decide) (by decide), other_byte ax (by decide) (by decide) (by decide)]
        simp [SvmState.readU8, SvmState.writeU8, stateCollectible]
      · refine (key_same (by omega) fun b y l => ?_).trans (name_at g ax (by decide))
        exact ((wrote64 _ (by omega)).mem b (by omega)).trans (((wrote64 _ (by omega)).mem b (by omega)).trans
          ((wrote8 _).mem b (by omega)))
      · rw [other_word _ ax (by decide) (by decide) (by decide)]
        exact SvmState.readU64_writeU64_same ..
  split at h <;>
  · obtain ⟨_, s3, r3, h⟩ := bind_ok.mp h
    exact last (by rw [(lower_ok r3).2]; exact put g2 (by decide)) h
end

/-- What an accepted cancellation has checked and done, with `owed` of the request's amount unpaid: nothing, or all of it.
    Account 6 is the user of the request, account 7 the pool's escrow for the asset, account 9 the mint of the asset. -/
structure RequestCancelled (s t : SvmState) (arr program owed : UInt64) : Prop where
  pool : IsPool s (role s arr 1) program
  request : IsRequest s (role s arr 5) (role s arr 1) program
  pending : s.readU8 (role s arr 5 + 88 + Req.state) = 0
  user : nameOf s arr 6 = readPubkey s (role s arr 5 + 88 + Req.user)
  asset : if s.readU8 (role s arr 5 + 88 + Req.kind) = 0 then
      nameOf s arr 7 = readPubkey s (role s arr 1 + 88 + Pool.depositEscrow) ∧ nameOf s arr 9 = quoteMint
    else nameOf s arr 7 = readPubkey s (role s arr 1 + 88 + Pool.shareEscrow) ∧
      nameOf s arr 9 = readPubkey s (role s arr 1 + 88 + Pool.shareMint)
  /-- What stays owed is on the receipt, for the same user. -/
  receipt : owed ≠ 0 → Owes t (role s arr 5) (readPubkey s (role s arr 5 + 88 + Req.user))
    (if s.readU8 (role s arr 5 + 88 + Req.kind) = 0 then owed else 0)
    (if s.readU8 (role s arr 5 + 88 + Req.kind) = 0 then 0 else owed)

instance (arr g c : UInt64) : Silent (cancelling arr g c) := by silent [cancelling]

section
variable {arr program count : UInt64} {s z : SvmState}

theorem asset_pays {way token escrow dest mint pool amount : UInt64} {person : Pubkey} (ht : z.readU64 way = token)
    (hp : z.readU64 (way + Way.pool) = pool) (stack : 528 ≤ z.stackSp.toNat) (low : z.stackSp.toNat ≤ way.toNat)
    (high : way.toNat + 40 ≤ ACC_MEM_LO.toNat) (top : z.stackSp.toNat < ACC_MEM_LO.toNat) (a1 : Account escrow)
    (a2 : Account mint) (a3 : Account dest) (a4 : Account pool)
    (good : amount ≠ 0 → Usable s dest (readPubkey s (mint + 8)) person) :
    Runs (paying s person ⟨token, escrow, mint, dest, pool, amount⟩)
      (fun t => Ran 528 z t ∧ (amount = 0 → ∀ b : UInt64, ACC_MEM_LO.toNat ≤ b.toNat → t.mem b = z.mem b))
      (payAsset way escrow dest mint amount) z := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  unfold payAsset
  refine .next fun args z0 al => .next fun _ z1 w1 => .next fun _ z2 w2 => next_load64 <| next_load64 ?_
  obtain ⟨us, sp, e, m1, m2⟩ := prepared (mint := mint) (amount := amount) al (by omega)
  have e2 : z2 = (z0.writeU64 (args + 0) mint).writeU64 (args + 8) amount := by rw [store64_ok.mp w2, store64_ok.mp w1]
  rw [← e2] at us sp m1 m2
  have q := us.room; have q' := us.low
  have o8 : (way + Way.pool).toNat = way.toNat + 8 := plus (n := 8) (by simp; omega)
  have e0 : way + Way.token = way := by unfold Way.token; exact UInt64.add_zero _
  rw [e0, us.r64 (by omega) (by omega), us.r64 (by omega) (by omega), hp, ht]
  have go := escrow_pays (token := token) m1 m2 (by omega) (by omega) (by rw [sp]; omega) a1 a2 a3 a4 good
  refine ⟨go.1, fun _ t r => ⟨Ran.wide (us.ran.trans (go.2 _ _ r).1) (by decide), fun n b l => ?_⟩⟩
  rw [(go.2 _ _ r).2 n]
  exact us.mem b (by omega)

/-- **The cancellation of a request**, by its user or, where the program allows it, by anybody else. At most one order goes out:
    the whole amount of the request, from the pool's escrow for the asset to account 8. At the entry this is a token account of
    the asset's mint, not frozen, with the user that the request records as its authority. If `owed` is the whole amount, no order
    goes out, and an accepted run leaves the request as a receipt over it for the same user. Nothing is assumed about the called
    program. -/
theorem cancel_orders (i : Input s arr 12) (own : Near s program) (stack : 4096 ≤ s.stackSp.toNat) :
    ∃ owed, (owed = 0 ∨ owed = s.readU64 (role s arr 5 + 88 + Req.amount)) ∧
      Runs (paying s (readPubkey s (role s arr 5 + 88 + Req.user)) ⟨role s arr 10, role s arr 7, role s arr 9, role s arr 8,
          role s arr 1, s.readU64 (role s arr 5 + 88 + Req.amount) - owed⟩)
        (fun t => RequestCancelled s t arr program owed) (cancelLpRequest arr program count) s := by
  suffices all : ∃ owed : { o // o = 0 ∨ o = s.readU64 (role s arr 5 + 88 + Req.amount) },
      Runs (paying s (readPubkey s (role s arr 5 + 88 + Req.user)) ⟨role s arr 10, role s arr 7, role s arr 9, role s arr 8,
          role s arr 1, s.readU64 (role s arr 5 + 88 + Req.amount) - owed.1⟩)
        (fun t => RequestCancelled s t arr program owed.1) (cancelLpRequest arr program count) s by
    obtain ⟨g, h⟩ := all
    exact ⟨g.1, g.2, h⟩
  haveI : Nonempty { o // o = 0 ∨ o = s.readU64 (role s arr 5 + 88 + Req.amount) } := ⟨⟨0, .inl rfl⟩⟩
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  have ac (j : UInt64) (l : j.toNat < 12) : Account (role s arr j) := i.acc j l
  have n5 := near (ac 5 (by decide)) top
  rw [cancel_split]
  refine Runs.pass fun x e op => ?_
  obtain ⟨er, c⟩ := cancel_opened op i own stack
  obtain ⟨way, r, b⟩ := x
  dsimp only at er c ⊢
  rw [er]
  clear er op
  have ce := c.uses.room; have ce' := c.uses.low; have w1 := c.low; have w2 := c.high
  have re (j : UInt64) (l : j.toNat < 12) : e.readU64 (arr + 8 * j) = role s arr j := i.same c.uses.ran j l
  have two : role s arr 5 ≠ role s arr 1 := fun q => by
    have y := c.request.size
    rw [q, c.pool.2.1] at y
    exact absurd y (by decide)
  have ea : e.readU64 (role s arr 5 + 88 + Req.amount) = s.readU64 (role s arr 5 + 88 + Req.amount) :=
    c.uses.word n5.2 (by decide)
  have ek : e.readU8 (role s arr 5 + 88 + Req.kind) = s.readU8 (role s arr 5 + 88 + Req.kind) := c.uses.byte n5.2 (by decide)
  have eu : readPubkey e (role s arr 5 + 88 + Req.user) = readPubkey s (role s arr 5 + 88 + Req.user) :=
    c.uses.name n5.2 (by decide)
  have named (j : UInt64) (l : j.toNat < 12) : readPubkey e (role s arr j + 8) = nameOf s arr j :=
    c.uses.name (near (ac j l) top).1 (by decide)
  suffices back : ∃ owed : { o // o = 0 ∨ o = s.readU64 (role s arr 5 + 88 + Req.amount) },
        Runs (paying s (readPubkey s (role s arr 5 + 88 + Req.user)) ⟨role s arr 10, role s arr 7, role s arr 9,
        role s arr 8, role s arr 1, s.readU64 (role s arr 5 + 88 + Req.amount) - owed.1⟩)
      (fun t => RequestCancelled s t arr program owed.1)
      (giveAssetBack way (role s arr 7) (role s arr 8) (role s arr 9)) e by
    unfold returnCancelled
    refine Runs.pass fun _ _ l1 => ?_
    obtain ⟨e1, e2⟩ := acc_ok.mp l1
    rw [e1, e2, re 8 (by decide)]
    refine Runs.pass fun _ _ l1 => ?_
    obtain ⟨e1, e2⟩ := acc_ok.mp l1
    rw [e1, e2, re 9 (by decide)]
    have escrow : ∃ owed : { o // o = 0 ∨ o = s.readU64 (role s arr 5 + 88 + Req.amount) },
        Runs (paying s (readPubkey s (role s arr 5 + 88 + Req.user)) ⟨role s arr 10, role s arr 7,
          role s arr 9, role s arr 8, role s arr 1, s.readU64 (role s arr 5 + 88 + Req.amount) - owed.1⟩)
        (fun t => RequestCancelled s t arr program owed.1)
        (acc arr 7 >>= fun x => giveAssetBack way x (role s arr 8) (role s arr 9)) e := by
      refine Runs.pass fun _ _ l1 => ?_
      obtain ⟨e1, e2⟩ := acc_ok.mp l1
      rw [e1, e2, re 7 (by decide)]
      exact back
    split
    · refine Runs.pass fun _ _ k1 => Runs.pass fun _ _ k2 => Runs.pass fun _ _ k3 => ?_
      rw [(require_ok.mp k3).2, (usable_ok k2).1, reads k1]
      exact escrow
    · refine Runs.pass fun _ _ k1 => Runs.pass fun _ _ k2 => ?_
      rw [(key_ok.mp k2).2, (load8_ok.mp k1).2]
      exact escrow
  unfold giveAssetBack
  refine Runs.pass fun _ _ l1 => ?_
  obtain ⟨e1, e2⟩ := load64_ok.mp l1
  rw [e1, e2, c.request_, data_at]
  refine Runs.pass fun _ _ l1 => ?_
  obtain ⟨e1, e2⟩ := load64_ok.mp l1
  rw [e1, e2, ea]
  refine Runs.pass fun owed _ ow => ?_
  obtain ⟨e1, whole, good⟩ := owed_ok ow
  refine ⟨⟨owed, whole⟩, ?_⟩
  dsimp only
  rw [e1]
  rw [c.owner, named 6 (by decide), named 9 (by decide), c.user] at good
  have good' (n : s.readU64 (role s arr 5 + 88 + Req.amount) - owed ≠ 0) := (good fun q => n (by rw [q, UInt64.sub_self])).same
    c.uses (near (ac 8 (by decide)) top)
  refine next_load8 ?_
  rw [ek]
  have rest {q m : UInt64} (both : q = 0 ∧ m = 0 → owed = 0)
      (eq : q = if s.readU8 (role s arr 5 + 88 + Req.kind) = 0 then owed else 0)
      (em : m = if s.readU8 (role s arr 5 + 88 + Req.kind) = 0 then 0 else owed) :
      Runs (paying s (readPubkey s (role s arr 5 + 88 + Req.user)) ⟨role s arr 10, role s arr 7, role s arr 9, role s arr 8,
        role s arr 1, s.readU64 (role s arr 5 + 88 + Req.amount) - owed⟩) (fun t => RequestCancelled s t arr program owed) (do
          recordEnd way q m
          payAsset way (role s arr 7) (role s arr 8) (role s arr 9) (s.readU64 (role s arr 5 + 88 + Req.amount) - owed)
          closeEnded way) e := by
    refine .next fun _ z rec' => ?_
    have o8 : (way + Way.pool).toNat = way.toNat + 8 := plus (n := 8) (by simp; omega)
    have o16 : (way + Way.owner).toNat = way.toNat + 16 := plus (n := 16) (by simp; omega)
    have o24 : (way + Way.request).toNat = way.toNat + 24 := plus (n := 24) (by simp; omega)
    have o32 : (way + Way.lot).toNat = way.toNat + 32 := plus (n := 32) (by simp; omega)
    have rz := record_ran rec' c.pool_ c.request_ (ac 1 (by decide)) (ac 5 (by decide))
    have noted := (record_noted rec' c.pool_ c.request_ (ac 1 (by decide)) (ac 5 (by decide)) (i.apart 1 5 (by decide) (by decide))
      two).2
    rw [eu] at noted
    have q1 := rz.room; have q2 := rz.low
    have pay := asset_pays (s := s) ((rz.r64 (by omega) (by omega)).trans c.token) ((rz.r64 (by omega) (by omega)).trans c.pool_)
      (by omega) (by omega) (by omega) (by omega) (ac 7 (by decide)) (ac 9 (by decide)) (ac 8 (by decide)) (ac 1 (by decide)) good'
    rw [← List.append_nil (paying _ _ _)]
    refine .part pay.1 fun _ y ey => .done fun _ t et => ⟨c.pool, c.request, c.pending, c.user, c.asset, fun n => ?_⟩
    obtain ⟨ry, still⟩ := pay.2 _ _ ey
    have mem := still (by rcases whole with k | k; exact absurd k n; rw [k, UInt64.sub_self])
    have all := rz.trans ry
    have back {q : UInt64} (g1 : way.toNat ≤ q.toNat) (g2 : q.toNat + 8 ≤ way.toNat + 40) : y.readU64 q = e.readU64 q :=
      all.r64 (by omega) (by omega)
    have shut := ended_ok et ((back (by omega) (by omega)).trans c.request_) ((back (by omega) (by omega)).trans c.owner)
      ((back (by omega) (by omega)).trans c.lot_) (ac 11 (by decide)) (ac 5 (by decide)) (ac 6 (by decide))
      (i.apart 11 6 (by decide) (by decide)) (i.apart 5 6 (by decide) (by decide)) (i.apart 11 5 (by decide) (by decide))
    have o := noted fun k => n (both k)
    have a5 := ac 5 (by decide)
    have l5 := a5.1
    have sy : Same (role s arr 5) z y := fun b k => mem b (by have := k.1; omega)
    have oy : y.readU8 (role s arr 5 + 88 + Req.state) = 3 := (byte_at sy a5 (by decide)).trans o.collectible
    have st : Same (role s arr 5) y t := fun b k => by
      have k1 := k.1; have k2 := k.2.1; have k3 := k.2.2
      refine shut.rest b (fun ne => ?_) (fun z => absurd (oy.symm.trans z) (by decide)) ?_
      · rcases i.apart 11 5 (by decide) (by decide) with q | q | q
        · exact absurd q ne
        · change (role s arr 11).toNat + 10328 ≤ (role s arr 5).toNat at q; omega
        · change (role s arr 5).toNat + 10328 ≤ (role s arr 11).toNat at q; omega
      · rcases i.apart 6 5 (by decide) (by decide) with q | q | q
        · have := congrArg UInt64.toNat (show role s arr 6 = role s arr 5 from q); omega
        · change (role s arr 6).toNat + 10328 ≤ (role s arr 5).toNat at q; omega
        · change (role s arr 5).toNat + 10328 ≤ (role s arr 6).toNat at q; omega
    have sw := sy.trans st
    rw [← eq, ← em]
    exact ⟨(byte_at sw a5 (by decide)).trans o.collectible, (name_at sw a5 (by decide)).trans o.user,
      (sw.word a5 (by decide)).trans o.quote_, (sw.word a5 (by decide)).trans o.shares_⟩
  by_cases k : s.readU8 (role s arr 5 + 88 + Req.kind) = 0
  · rw [ite_eq_left (by simpa using k)]
    exact rest (fun q => q.1) (ite_eq_left k).symm (ite_eq_left k).symm
  · rw [ite_eq_right (by simpa using k)]
    exact rest (fun q => q.2) (ite_eq_right k).symm (ite_eq_right k).symm
end

/-! ### RedeemResolved -/

/-- `Wrapper.redeemResolved` up to the reading of the values: the checks, the claim, the fee settlement and the sweep. -/
def sweeping (arr data program : UInt64) : SolanaM Unit := do
  let p ← checkRedeemer arr data program
  claimPool (arr + 8)
  settleFees (arr + 8) p
  SolanaM.require (← marketSwept (← acc arr 3) p) errNotSwept

/-- The claim of the pool's leg at `place` in the resolved market; a pool without a leg in it needs none. The refresh, which
    `opening` has for an open market, is not among the orders of this instruction. -/
def claiming (P : UInt64 → UInt64) (place : UInt64) : List Calls := if legCount ≤ place then [] else [claims P place]

theorem opening_claims {status : UInt64} (late : status ≠ 0) (P : UInt64 → UInt64) (place : UInt64) :
    ∃ q, opening P status place = claiming P q := by
  unfold opening claiming
  by_cases full : legCount ≤ place
  · exact ⟨place, by rw [ite_eq_left full, ite_eq_left full]⟩
  · by_cases two : status = 2
    · exact ⟨place, by rw [ite_eq_right full, ite_eq_right late, ite_eq_left two, ite_eq_right full]⟩
    · exact ⟨legCount, by rw [ite_eq_right full, ite_eq_right late, ite_eq_right two, ite_eq_left (UInt64.le_refl _)]⟩

/-- What the orders of one run are made of: `place` chooses the claim, and `later` to `buffer` are those of the fee settlement; no
    statement below ties these five to the accounts. `values` is the state whose values the payment is computed from, `at_` the
    place of the values and `read` the state behind their reading; `Tied` says what ties `pay` and `positioned` to them. -/
structure Plan where
  place : UInt64
  later : UInt64
  reward : UInt64
  lp : UInt64
  buffer : UInt64
  pay : UInt64
  positioned : UInt64
  at_ : UInt64
  values : SvmState
  read : SvmState

/-- The run from `s` reaches the plan's values: the steps before lead from `s` to `g.values`, and the payment is what
    `terminalPayment` returns for the values and the instruction's data, whose word for the shares is still that of the entry, the
    one that the burn names. -/
structure Tied (s : SvmState) (arr data program : UInt64) (g : Plan) : Prop where
  reached : sweeping arr data program s = .ok () g.values
  read_ : valuing (arr + 8) g.values = .ok g.at_ g.read
  shares_ : g.read.readU64 (data + 1) = s.readU64 (data + 1)
  pay_ : terminalPayment data g.at_ g.read = .ok g.pay g.read
  positioned_ : g.positioned = g.read.readU64 (g.at_ + PoolVal.positioned)

/-- The burn of `shares` out of account 14, which names account 0 as signer. When it goes out, account 15 is a token account of the
    quote mint, it is not frozen, and the signer is its authority. -/
def BurnsFor (s : SvmState) (arr shares : UInt64) : Calls := fun m j =>
  Placed (LpTerminal.burns (role s arr 11) (role s arr 14) (role s arr 2) (role s arr 0) shares) m j ∧
    Usable { s with mem := m } (role s arr 15) quoteMint (nameOf s arr 0)

/-- The orders of the instruction: the claim, the fee settlement, the burn of the shares that the instruction's data names at the
    entry, and the payment out of the pool's capital into account 15. A payment of zero is no order. -/
def redeeming (s : SvmState) (arr data : UInt64) (g : Plan) : List Calls :=
  claiming (acct s (arr + 8)) g.place ++ (fees (acct s (arr + 8)) g.later g.reward g.lp g.buffer ++
    ([BurnsFor s arr (s.readU64 (data + 1))] ++
      if g.pay = 0 then [] else [Placed (withdrawals (acct s (arr + 8)) g.positioned (role s arr 15) g.pay)]))

/-- What an accepted run has checked: account 0 signed, and it is the authority of account 14, a token account, whose shares are
    burned. -/
structure Redeemed (s : SvmState) (arr data program : UInt64) (g : Plan) : Prop where
  signed : s.readU8 (role s arr 0 + 1) ≠ 0
  pool : IsPool s (role s arr 1) program
  source : Purse s (role s arr 14) (nameOf s arr 0)
  tied : Tied s arr data program g

instance (a d g : UInt64) : Silent (checkRedeemer a d g) := by silent [checkRedeemer]
instance (d v : UInt64) : Silent (terminalPayment d v) := by silent [terminalPayment]

theorem pass_acc {α γ : Type} [Nonempty γ] {F : γ → List Calls} {R : γ → SvmState → Prop} {arr j : UInt64}
    {f : UInt64 → SolanaM α} {s : SvmState} (h : ∃ g, Runs (F g) (R g) (f (s.readU64 (arr + 8 * j))) s) :
    ∃ g, Runs (F g) (R g) (acc arr j >>= f) s := by
  obtain ⟨g, h⟩ := h
  exact ⟨g, next_acc h⟩

theorem opens_slots {n : Nat} {p : UInt64} {js : List UInt64} {s : SvmState} {arr : UInt64} (l : p.toNat < n)
    (lj : ∀ j ∈ js, j.toNat < n) : ∀ y, Opens s arr p js y → Slots s arr n y := by
  rintro y (rfl | ⟨j, m, rfl⟩)
  · exact ⟨p, l, rfl⟩
  · exact ⟨j, lj j m, rfl⟩

/-- **The redemption in a resolved market.** Whether it fails or not, it makes the orders of `redeeming` in this sequence and no
    other; a run that fails may stop early. The only payment to a person goes to account 15. When the burn is ordered, which is
    the order before it, this is an unfrozen token account of the quote mint with the signer as its authority. That the payment is
    that of `Tied` is said of accepted runs only. The premises are those of `terminal_pass` that concern the claim and the fee
    settlement, and `apart`: the instruction's data lies beside every account and is none of them, so that no called program can
    write there. Nothing is assumed about what Core and the Token program do. -/
theorem resolved_orders {arr data program : UInt64} {s : SvmState} {room : UInt64 → Nat} (i : Input s arr 16)
    (stack : 8192 ≤ s.stackSp.toNat) (spaced : Spaced room s arr 16) (lens : Lengths room s arr 16)
    (kp : KeyApart s arr 1 [3, 4, 7, 9]) (km : KeyApart s arr 3 [4, 7, 9]) (kf : KeyApart s arr 4 [3, 7, 9])
    (apart : Account data ∧ ∀ j : UInt64, j.toNat < 16 → CallFrame.Beside room (role s arr j) data ∧ data ≠ role s arr j) :
    ∃ g, Runs (redeeming s arr data g) (fun _ => Redeemed s arr data program g) (redeemResolved arr data program) s := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  haveI : Nonempty Plan := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, s, s⟩⟩
  have ac (j : UInt64) (l : j.toNat < 16) : Account (role s arr j) := i.acc j l
  have bs := block_behind i
  have eb := (behind i (by decide)).2
  have sl (j : UInt64) (l : j.toNat < 16) : Slots s arr 16 (role s arr j) := ⟨j, l, rfl⟩
  unfold redeemResolved
  refine Runs.pass fun p z1 ck => ?_
  obtain ⟨ep, u, -, isPool, ⟨signed, quote⟩, tok, status, known, late⟩ := redeemer_ok i ck (by omega)
  have q1 := u.room
  have slot1 (j : UInt64) (l : j.toNat < 13) : acct z1 (arr + 8) j = acct s (arr + 8) j := bs.same u.ran l
  have b1 := bs.keep u.ran
  have pool1 : acct z1 (arr + 8) Blk.pool = role s arr 1 := (slot1 _ (by decide)).trans (eb 0 (by decide))
  have market1 : acct z1 (arr + 8) Blk.market = role s arr 3 := (slot1 _ (by decide)).trans (eb 2 (by decide))
  have readable : marketStatus (acct z1 (arr + 8) Blk.market) (acct z1 (arr + 8) Blk.pool + 88) z1 = .ok status z1 := by
    rw [pool1, market1]
    unfold knownMarket at known
    obtain ⟨x, _, h, k⟩ := bind_ok.mp known
    obtain rfl := (reads h).symm
    obtain ⟨_, _, -, k⟩ := bind_ok.mp k
    obtain ⟨rfl, -⟩ := pure_ok.mp k
    exact h
  obtain ⟨place, first⟩ := claimPool_runs b1 (by omega) readable (fun e => absurd late (by rw [e]; decide))
  obtain ⟨place, claim⟩ := opening_claims (status := status) (fun e => absurd late (by rw [e]; decide)) (acct s (arr + 8)) place
  rw [opening_same slot1, claim] at first
  suffices ∃ g : Plan, Runs (claiming (acct s (arr + 8)) place ++ (fees (acct s (arr + 8)) g.later g.reward g.lp g.buffer ++
      ([BurnsFor s arr (s.readU64 (data + 1))] ++
        if g.pay = 0 then [] else [Placed (withdrawals (acct s (arr + 8)) g.positioned (role s arr 15) g.pay)])))
      (fun _ => Redeemed s arr data program g) _ z1 by
    obtain ⟨g, k⟩ := this
    exact ⟨{ g with place := place }, k.1, fun a t e => by
      obtain ⟨r1, r2, r3, r4⟩ := k.2 a t e
      exact ⟨r1, r2, r3, r4.1, r4.2, r4.3, r4.4, r4.5⟩⟩
  refine Runs.pick first.1 fun _ z2 cl => ?_
  have open2 := first.2 _ _ cl
  have r2 := u.ran.trans open2.ran
  have q2 := r2.room
  have slot2 (j : UInt64) (l : j.toNat < 13) : acct z2 (arr + 8) j = acct s (arr + 8) j := bs.same r2 l
  obtain ⟨later, reward, lp, buffer, second⟩ := fees_runs (bs.keep r2) (by omega)
  have pool2 : acct z2 (arr + 8) Blk.pool = role s arr 1 := (slot2 _ (by decide)).trans (eb 0 (by decide))
  rw [fees_same slot2, pool2, ← ep] at second
  suffices ∃ g : Plan, Runs (fees (acct s (arr + 8)) later reward lp buffer ++ ([BurnsFor s arr (s.readU64 (data + 1))] ++
        if g.pay = 0 then [] else [Placed (withdrawals (acct s (arr + 8)) g.positioned (role s arr 15) g.pay)]))
      (fun _ => Redeemed s arr data program g) _ z2 by
    obtain ⟨g, k⟩ := this
    exact ⟨{ g with later := later, reward := reward, lp := lp, buffer := buffer }, k.1, fun a t e => by
      obtain ⟨r1, r2, r3, r4⟩ := k.2 a t e
      exact ⟨r1, r2, r3, r4.1, r4.2, r4.3, r4.4, r4.5⟩⟩
  refine Runs.pick second.1 fun _ z3 sf => ?_
  have g3 := swept_goes i stack ck cl sf spaced lens kp km kf
  have q3 := g3.ran.room; have q3' := g3.ran.low
  have at3 (j : UInt64) (l : j.toNat < 16) : z3.readU64 (arr + 8 * j) = role s arr j := i.same g3.ran j l
  refine pass_acc ?_
  refine Runs.pass fun ok _ sw => ?_
  have e1 := reads sw
  rw [e1]
  refine Runs.pass fun _ _ rq => ?_
  have e2 := (require_ok.mp rq).2
  rw [e2]
  have swept : sweeping arr data program s = .ok () z3 := bind_ok.mpr ⟨_, _, ck, bind_ok.mpr ⟨_, _, cl, bind_ok.mpr ⟨_, _, sf,
    bind_ok.mpr ⟨_, _, acc_ok.mpr ⟨rfl, rfl⟩,
      bind_ok.mpr ⟨ok, z3, by rw [e1] at sw; exact sw, by rw [e2] at rq; exact rq⟩⟩⟩⟩⟩
  refine Runs.pass fun v z4 al => Runs.pass fun _ z5 rv => Runs.pass fun pay _ tp => ?_
  have e3 := reads tp
  rw [e3]
  rw [e3] at tp
  obtain ⟨ev, sv, us⟩ := alloc_ok al (by decide) (by change 72 ≤ _; omega)
  have n72 : PoolVal.block.toNat = 72 := rfl
  have r4 := g3.ran.trans us.ran
  have q4 := r4.room; have q4' := r4.low
  have vals := values_ok rv (by omega) (by
    rw [show acct z4 (arr + 8) Blk.portfolio = acct s (arr + 8) Blk.portfolio from bs.same r4 (by decide)]
    exact bs.acc _ (by decide))
  have g5 := goes_below (g3.trans (.uses us (setting_ok al) g3.lets.housed (by omega) (by
    rw [eb 0 (by decide)]; exact ac 1 (by decide))) (opens_slots (by decide) (small rfl)))
    vals.wrote (setting_ok rv) (by omega) top (by
      rw [eb 0 (by decide)]; exact sl 1 (by decide)) (opens_slots (by decide) (small rfl))
  have q5 := g5.ran.room; have q5' := g5.ran.low
  have at5 (j : UInt64) (l : j.toNat < 16) : z5.readU64 (arr + 8 * j) = role s arr j := i.same g5.ran j l
  refine pass_acc <| pass_acc <| pass_acc <| pass_acc ?_
  rw [at5 0 (by decide), at5 15 (by decide), at5 2 (by decide), at5 10 (by decide)]
  refine Runs.pass fun _ _ us' => ?_
  obtain ⟨e4, ok⟩ := usable_ok us'
  rw [e4]
  refine Runs.pass fun _ _ rq' => ?_
  obtain ⟨yes, e5⟩ := require_ok.mp rq'
  rw [e5]
  have mine : Usable z5 (role s arr 15) quoteMint (nameOf s arr 0) := by
    have k := ok yes
    rw [show readPubkey z5 (role s arr 10 + 8) = nameOf s arr 10 from g5.lets.names _ (sl 10 (by decide)), quote,
      show readPubkey z5 (AccountView.keyPtr (role s arr 0)) = nameOf s arr 0 from g5.lets.names _ (sl 0 (by decide))] at k
    exact k
  refine Runs.pass fun shares _ ld => ?_
  obtain ⟨e6, e7⟩ := load64_ok.mp ld
  rw [e7]
  have same : z5.readU64 (data + 1) = s.readU64 (data + 1) := by
    have k : Same data s z5 := g5.lets.spares data apart.1 (by rintro _ ⟨j, l, rfl⟩; exact (apart.2 j l).1) (by
      rintro ⟨j, l, e⟩; exact absurd e (apart.2 j l).2)
    have big := apart.1.2
    have e1 : (data + 1).toNat = data.toNat + 1 := plus (by simp; omega)
    exact read64_same (by omega) fun b l r => k b ⟨by omega, by omega, by omega⟩
  rw [← same, ← e6]
  refine pass_acc <| pass_acc ?_
  rw [at5 11 (by decide), at5 14 (by decide)]
  refine ⟨⟨0, 0, 0, 0, 0, pay, z5.readU64 (v + PoolVal.positioned), v, z3, z5⟩, ?_⟩
  have burn := burned_runs (token := role s arr 11) (account := role s arr 14) (mint := role s arr 2) (holder := role s arr 0)
    (amount := shares) (c := BurnsFor s arr shares) (s := z5) (by omega) (by omega) (ac 14 (by decide)) (ac 2 (by decide))
    (ac 0 (by decide)) fun m j k p => ⟨p, usable_moved mine (fun b l => k b (by
      have := l.1; have := (ac 15 (by decide)).1; omega)) (ac 15 (by decide))⟩
  refine .part burn.1 fun _ z6 bn => next_load64 <| .next fun _ _ sp => ?_
  rw [reads sp]
  refine next_require fun _ => ?_
  have r6 := (burn.2 _ _ bn).ran
  have all := g5.ran.trans r6
  have q6 := all.room
  have low : z5.stackSp = v := vals.wrote.sp.trans sv
  have pos : (v + PoolVal.positioned).toNat = v.toNat + PoolVal.positioned.toNat :=
    plus (by have : PoolVal.positioned.toNat ≤ 64 := by decide
             omega)
  have pay' := withdraw_checked (v := v) (amount := pay) (bs.keep all) (ac 15 (by decide)) (by omega)
  rw [withdrawals_same fun j l => bs.same all l, r6.r64 (by rw [low]; omega) (by
    have : PoolVal.positioned.toNat ≤ 64 := by decide
    omega)] at pay'
  exact ⟨pay'.1, fun _ _ _ => ⟨signed, isPool, tok.back u (near (ac 14 (by decide)) top), swept,
    bind_ok.mpr ⟨_, _, al, bind_ok.mpr ⟨_, _, rv, rfl⟩⟩, same, tp, rfl⟩⟩

end PerpUpG0004.LpPayees
