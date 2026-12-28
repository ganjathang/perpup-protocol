/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Who receives a payout, in one statement for the six ways in which the Wrapper pays a holder or a user (`paid_or_owed`). It says
  nothing new about any of them: it puts the six single results into one form, each with its own premises. The form has the
  person who is entitled, the orders that pay this person, all other orders, and what stays owed to the same person. For each
  payout it names the point at which the paid account is known to be the person's, because the six results do not agree in this.
-/
import PerpUpG0004.LpCollected
import PerpUpG0004.LpRequested
import PerpUpG0004.LpPayees
import PerpUpG0004.LpDepositValue

set_option autoImplicit false

namespace PerpUpG0004.LpPayouts

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0004.Wrapper
open PerpUpG0004.LpSteps PerpUpG0004.LpFeeCalls PerpUpG0004.LpFeesSettled PerpUpG0004.LpCohortCalls PerpUpG0004.LpCohortStages
open PerpUpG0004.LpRedeemSteps PerpUpG0004.LpExecuteSteps
open PerpUpG0004.LpCollected (role)
open PerpUpG0004.LpBank (nameOf)
open PerpUpG0004.LpRedeemed (paidTo)
open PerpUpG0004.LpExecuted (sharesOf)
open PerpUpG0004.LpDepositValue (amountOf userOf)
open PerpUpG0004.LpPayees (Owes)
open PerpUpG0004.CallRules (KeyApart)
open PerpUpG0004.CallFrame (Spaced Lengths)

/-! ### A payout -/

/-- The point at which the paid account is known to be the person's: a token account of the payout's mint, not frozen, with the
    person as its authority. -/
inductive Seen where
  /-- At the entry of the instruction, in every run that makes the order. -/
  | entry
  /-- At the order itself, in every run that makes it. -/
  | order
  /-- At the order `first`, which goes out before the payout, in every run that makes `first`. -/
  | before (first : Calls)
  /-- At the entry, but said of accepted runs only. -/
  | accepted

/-- `amount` of the token `mint` goes to the account `dest` by the call `order`. An amount of zero is no order. -/
structure Payout where
  mint : Pubkey
  dest : UInt64
  amount : UInt64
  order : Calls
  seen : Seen

/-- In the state `u` the paid account is the person's. -/
def Payout.Theirs (x : Payout) (u : SvmState) (person : Pubkey) : Prop := Usable u x.dest x.mint person

/-- The orders of a payout to `person` from the entry `s`, with what is known when they go out. -/
def Payout.calls (x : Payout) (s : SvmState) (person : Pubkey) : List Calls :=
  match x.seen with
  | .entry => if x.amount = 0 then [] else [fun m j => x.order m j ∧ x.Theirs s person]
  | .order => if x.amount = 0 then [] else [fun m j => x.order m j ∧ x.Theirs { s with mem := m } person]
  | .before first => (fun m j => first m j ∧ x.Theirs { s with mem := m } person) :: if x.amount = 0 then [] else [x.order]
  | .accepted => if x.amount = 0 then [] else [x.order]

/-- What one run pays: first the orders `other`, which `Paying.payments` lists for each instruction, then the payouts. `quote` and
    `shares` stay owed, on the receipt at `receipt`; if both are zero there is none, and `receipt` means nothing. -/
structure Payments where
  other : List Calls
  paid : List Payout
  quote : UInt64
  shares : UInt64
  receipt : UInt64

def Payments.calls (g : Payments) (s : SvmState) (person : Pubkey) : List Calls := g.other ++ g.paid.flatMap (·.calls s person)

/-- What an accepted run from `s` to `t` adds: the paid accounts of which only accepted runs say it were the person's at the
    entry, and what is owed is on a receipt for the same person. -/
structure Settled (s t : SvmState) (person : Pubkey) (g : Payments) : Prop where
  paid : ∀ x ∈ g.paid, x.seen = .accepted → x.amount ≠ 0 → x.Theirs s person
  owed : ¬ (g.quote = 0 ∧ g.shares = 0) → Owes t g.receipt person g.quote g.shares

/-! ### The six instructions -/

/-- The instructions that pay a holder or a user; `ExecuteLpRequest` once for each kind of request. -/
inductive Paying where
  | collectLocked | collectRequest | cancelRequest | executeRedemption | executeDeposit | redeemResolved

section
variable (room : UInt64 → Nat) (s t : SvmState) (arr data program count : UInt64)

def Paying.run : Paying → SolanaM Unit
  | .collectLocked => Wrapper.collectLocked arr program
  | .collectRequest => Wrapper.collectRequest arr program
  | .cancelRequest => cancelLpRequest arr program count
  | .executeRedemption | .executeDeposit => executeLpRequest arr program count
  | .redeemResolved => Wrapper.redeemResolved arr data program

/-- The premises of the single results, unchanged. -/
def Paying.Premises : Paying → Prop
  | .collectLocked => Input s arr 8 ∧ Near s program ∧ 2048 ≤ s.stackSp.toNat
  | .collectRequest => Input s arr 10 ∧ Near s program ∧ 4096 ≤ s.stackSp.toNat
  | .cancelRequest => Input s arr 12 ∧ Near s program ∧ 4096 ≤ s.stackSp.toNat
  | .executeRedemption => LpRequested.Entry room s arr program count
  | .executeDeposit => LpDepositValue.Entry room s arr program count
  | .redeemResolved => Input s arr 16 ∧ 8192 ≤ s.stackSp.toNat ∧ Spaced room s arr 16 ∧ Lengths room s arr 16 ∧
      KeyApart s arr 1 [3, 4, 7, 9] ∧ KeyApart s arr 3 [4, 7, 9] ∧ KeyApart s arr 4 [3, 7, 9] ∧
      Account data ∧ ∀ j : UInt64, j.toNat < 16 → CallFrame.Beside room (role s arr j) data ∧ data ≠ role s arr j

/-- What `Settled` needs beyond the premises: for a redemption the keys of the owner's two token accounts and of the deposit
    escrow differ from those that `Payees` lists. The other instructions need nothing. -/
def Paying.Distinct : Paying → Prop
  | .executeRedemption => LpRequested.Payees s arr
  | _ => True

/-- Who is entitled, read at the entry: the holder that the lot records, the user that the request records, or account 0, which
    the burn in a resolved market names as signer. -/
def Paying.person : Paying → Pubkey
  | .collectLocked => readPubkey s (role s arr 2 + 88 + Lot.holder)
  | .collectRequest => readPubkey s (role s arr 2 + 88 + Req.user)
  | .cancelRequest => readPubkey s (role s arr 5 + 88 + Req.user)
  | .executeRedemption | .executeDeposit => userOf s arr
  | .redeemResolved => nameOf s arr 0

/-- What the program decides in a run, as the single results have it. -/
def Paying.Plan : Paying → Type
  | .collectLocked | .collectRequest => Unit
  | .cancelRequest => { owed : UInt64 // owed = 0 ∨ owed = s.readU64 (role s arr 5 + 88 + Req.amount) }
  | .executeRedemption => LpRequested.Ending
  | .executeDeposit => LpDepositValue.Plan (amountOf s arr)
  | .redeemResolved => LpPayees.Plan

/-- A return of `n` shares, of which `owed` stay owed: the rest goes out of the share escrow to account 17. -/
def returning (n owed : UInt64) (other : List Calls) : Payments where
  other := other
  paid := [⟨nameOf s arr 2, role s arr 17, n - owed,
    Asks ⟨role s arr 11, role s arr 19, role s arr 2, role s arr 17, role s arr 1, n - owed⟩, .accepted⟩]
  quote := 0
  shares := owed
  receipt := role s arr 14

/-- The orders of a run and what it leaves owed. Among `other` are the refresh, the claim, the fee settlement, burns, a deposit's
    cost, and a payment or shares that go into an escrow of the pool because they stay owed. -/
def Paying.payments : (p : Paying) → p.Plan s arr → Payments
  | .collectLocked, _ =>
    let due := LpCollected.dueOf s (role s arr 2) (role s arr 3)
    { other := [], quote := 0, shares := 0, receipt := 0
      paid := [⟨quoteMint, role s arr 5, due, fun m j =>
        Asks ⟨role s arr 7, role s arr 4, role s arr 6, role s arr 5, role s arr 1, due⟩ m j ∧
          ∀ b : UInt64, ACC_MEM_LO.toNat ≤ b.toNat → m b = (LpCollected.lowered s (role s arr 1) due).mem b, .order⟩] }
  | .collectRequest, _ =>
    let quote := s.readU64 (role s arr 2 + 88 + Req.owedQuote)
    let shares := s.readU64 (role s arr 2 + 88 + Req.owedShares)
    { other := [], quote := 0, shares := 0, receipt := 0
      paid := [⟨nameOf s arr 7, role s arr 5, quote,
          Asks ⟨role s arr 9, role s arr 3, role s arr 7, role s arr 5, role s arr 1, quote⟩, .entry⟩,
        ⟨nameOf s arr 8, role s arr 6, shares,
          Asks ⟨role s arr 9, role s arr 4, role s arr 8, role s arr 6, role s arr 1, shares⟩, .entry⟩] }
  | .cancelRequest, ⟨owed, _⟩ =>
    let back := s.readU64 (role s arr 5 + 88 + Req.amount) - owed
    { other := [], receipt := role s arr 5
      quote := if s.readU8 (role s arr 5 + 88 + Req.kind) = 0 then owed else 0
      shares := if s.readU8 (role s arr 5 + 88 + Req.kind) = 0 then 0 else owed
      paid := [⟨nameOf s arr 9, role s arr 8, back,
        Asks ⟨role s arr 10, role s arr 7, role s arr 9, role s arr 8, role s arr 1, back⟩, .entry⟩] }
  | .executeRedemption, .unpriced owed => returning s arr (sharesOf s arr) owed []
  | .executeRedemption, .priced g =>
    let first := opening (acct s (arr + 8)) 0 g.place ++ fees (acct s (arr + 8)) g.later g.reward g.lp g.buffer
    if g.out.returned then returning s arr (sharesOf s arr) g.out.owed first else
    let pays (i : UInt64) := Placed (withdrawals (acct s (arr + 8)) g.positioned (role s arr i) g.out.pay)
    { other := first ++ Placed (burns (acct s (arr + 8)) (role s arr 19) (sharesOf s arr)) ::
        if g.out.owed = g.out.pay ∧ g.out.pay ≠ 0 then [pays 18] else []
      paid := [⟨nameOf s arr 10, role s arr 16, if g.out.owed = g.out.pay then 0 else g.out.pay, pays 16, .accepted⟩]
      quote := g.out.owed, shares := 0, receipt := role s arr 14 }
  | .executeDeposit, g =>
    let gives (i : UInt64) := Placed (mints (acct s (arr + 8)) (role s arr i) g.out.minted)
    { other := (if g.priced = true then
          opening (acct s (arr + 8)) 0 g.place ++ fees (acct s (arr + 8)) g.later g.reward g.lp g.buffer else []) ++
        ((if g.out.minted = 0 then [] else [Placed (deposits (acct s (arr + 8)) (role s arr 18) g.out.cost)]) ++
          if g.out.owedShares = 0 then [] else [gives 19])
      paid := [⟨nameOf s arr 2, role s arr 17, if g.out.owedShares = 0 then g.out.minted else 0, gives 17, .entry⟩,
        ⟨nameOf s arr 10, role s arr 16, g.out.back,
          Asks ⟨role s arr 11, role s arr 18, role s arr 10, role s arr 16, role s arr 1, g.out.back⟩, .entry⟩]
      quote := g.out.owedQuote, shares := g.out.owedShares, receipt := role s arr 14 }
  | .redeemResolved, g =>
    { other := LpPayees.claiming (acct s (arr + 8)) g.place ++ fees (acct s (arr + 8)) g.later g.reward g.lp g.buffer
      paid := [⟨quoteMint, role s arr 15, g.pay, Placed (withdrawals (acct s (arr + 8)) g.positioned (role s arr 15) g.pay),
        .before (Placed (LpTerminal.burns (role s arr 11) (role s arr 14) (role s arr 2) (role s arr 0)
          (s.readU64 (data + 1))))⟩]
      quote := 0, shares := 0, receipt := 0 }

/-- What the single result says of an accepted run with this plan. -/
def Paying.Done : (p : Paying) → p.Plan s arr → Prop
  | .collectLocked, _ =>
    let due := LpCollected.dueOf s (role s arr 2) (role s arr 3)
    LpCollected.Collected s t (role s arr) program due ∧ ∀ room, Lengths room s arr 8 → LpCollected.Spares room s t (role s arr) due
  | .collectRequest, _ => LpPayees.RequestCollected s t (role s arr) program
  | .cancelRequest, ⟨owed, _⟩ => LpPayees.RequestCancelled s t arr program owed
  | .executeRedemption, w => LpRequested.Requested room s t arr program count w
  | .executeDeposit, g => LpDepositValue.Deposited s t arr program count g
  | .redeemResolved, g => LpPayees.Redeemed s arr data program g

end

/-! ### The orders are those of the single results -/

section
variable {room : UInt64 → Nat} {s t : SvmState} {arr data program count : UInt64}

theorem redemption_calls (w : LpRequested.Ending) (person : Pubkey) :
    ((Paying.payments s arr data .executeRedemption w).calls s person) = LpRequested.ordersOf s arr w := by
  cases w with
  | unpriced owed =>
    simp [Paying.payments, returning, Payments.calls, Payout.calls, LpRequested.ordersOf, giving]
  | priced g =>
    by_cases r : g.out.returned = true
    · simp [Paying.payments, returning, Payments.calls, Payout.calls, LpRequested.ordersOf, LpExecuted.execution, giving, r]
    · by_cases z : g.out.pay = 0 <;> by_cases o : g.out.owed = g.out.pay <;>
        simp_all [Paying.payments, Payments.calls, Payout.calls, LpRequested.ordersOf, LpExecuted.execution,
          LpRedeemed.redemption, paidTo]

theorem deposit_calls (g : LpDepositValue.Plan (amountOf s arr)) :
    ((Paying.payments s arr data .executeDeposit g).calls s (userOf s arr)) = LpDepositValue.depositing s arr (userOf s arr) g := by
  have free : g.out.minted = 0 → g.out.owedShares = 0 := fun z => g.out.shares.elim id (·.trans z)
  by_cases o : g.out.owedShares = 0
  · have e : LpDepositValue.MintsFor s arr (userOf s arr) g.out = fun m j =>
        Placed (mints (acct s (arr + 8)) (role s arr 17) g.out.minted) m j ∧
          Usable s (role s arr 17) (nameOf s arr 2) (userOf s arr) := by
      funext m j
      simp [LpDepositValue.MintsFor, LpDepositValue.Outcome.into, o]
    by_cases z : g.out.minted = 0 <;>
      simp [Paying.payments, Payments.calls, Payout.calls, Payout.Theirs, LpDepositValue.depositing, LpDepositValue.delivery,
        LpPayees.paying, e, o, z] <;> rfl
  · have z : g.out.minted ≠ 0 := fun z => o (free z)
    have e : LpDepositValue.MintsFor s arr (userOf s arr) g.out =
        Placed (mints (acct s (arr + 8)) (role s arr 19) g.out.minted) := by
      funext m j
      simp [LpDepositValue.MintsFor, LpDepositValue.Outcome.into, o]
    simp [Paying.payments, Payments.calls, Payout.calls, Payout.Theirs, LpDepositValue.depositing, LpDepositValue.delivery,
      LpPayees.paying, e, o, z] <;> rfl

/-- A receipt that keeps every byte of the request but its state and the two amounts is still for the user of the request. -/
theorem user_kept {x : UInt64} (a : Account x) (h : ∀ q : UInt64, q.toNat ≤ 4096 → q ≠ Req.state →
    (q.toNat < 184 ∨ 200 ≤ q.toNat) → t.readU8 (x + 88 + q) = s.readU8 (x + 88 + q)) :
    readPubkey t (x + 88 + Req.user) = readPubkey s (x + 88 + Req.user) := by
  have big := a.2
  have e1 : (x + 88).toNat = x.toNat + 88 := plus (by simp; omega)
  have n : Req.user.toNat = 48 := rfl
  have e : (x + 88 + Req.user).toNat = x.toNat + 136 := by rw [plus (by omega), e1, n]
  refine key_same (by omega) fun b l r => ?_
  have q : (b - (x + 88)).toNat = b.toNat - (x.toNat + 88) := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), e1]
  have back : x + 88 + (b - (x + 88)) = b := UInt64.toNat_inj.mp (by rw [plus (by omega), q, e1]; omega)
  have k := h (b - (x + 88)) (by omega) (fun z => by
    have := congrArg UInt64.toNat z
    have : Req.state.toNat = 11 := rfl
    omega) (by omega)
  rwa [back] at k

/-- An accepted return of shares has paid or owes them to the user of the request. -/
theorem returned_settled {owed : UInt64} {calm : UInt64 → Prop} {js : List UInt64} {other : List Calls}
    (a : Account (role s arr 14)) (c : LpRequestSteps.Checked s arr program count)
    (r : LpReturned.Returned room s t arr owed calm js) :
    Settled s t (userOf s arr) (returning s arr (sharesOf s arr) owed other) where
  paid := by
    intro x m _ n
    obtain rfl := List.mem_singleton.mp m
    have u := r.usable fun e => n (by change sharesOf s arr - owed = 0; rw [e]; exact UInt64.sub_self _)
    rw [c.owner] at u
    exact u
  owed := fun n => by
    obtain ⟨h1, h2, h3, h4⟩ := r.receipt fun e => n ⟨rfl, e⟩
    exact ⟨h1, user_kept a h4, h2, h3⟩

/-- An accepted redemption has paid or owes the user of the request. -/
theorem redemption_settled {w : LpRequested.Ending} (h : LpRequested.Entry room s arr program count)
    (k : LpRequested.Payees s arr) (r : LpRequested.Requested room s t arr program count w) :
    Settled s t (userOf s arr) (Paying.payments s arr data .executeRedemption w) := by
  have a := h.input.acc 14 (by decide)
  obtain ⟨c, e, way, clock, b, -, -, m⟩ := r
  cases w with
  | unpriced owed =>
    refine returned_settled a c (m.2.2 fun _ j mj => k.shares j ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mj ⊢
    rcases mj with mj | mj <;> simp [mj]
  | priced g =>
    obtain ⟨-, v, z, -, res⟩ := m
    rcases res with ⟨q, -, x⟩ | ⟨q, -, x⟩
    · simp only [Paying.payments, q, ite_true]
      exact returned_settled a c (x fun _ => k.shares)
    · have x := x (by unfold paidTo; split; exact k.escrow; exact k.quote)
      simp only [Paying.payments, q, Bool.false_eq_true, ite_false]
      refine ⟨fun y my _ n => ?_, fun n => ?_⟩
      · obtain rfl := List.mem_singleton.mp my
        have u := x.usable fun e => n (ite_eq_left e)
        rw [c.owner] at u
        exact u
      · obtain ⟨h1, h2, h3, h4⟩ := x.receipt fun e => n ⟨e, rfl⟩
        exact ⟨h1, user_kept a h4, h2, h3⟩

/-! ### The theorem -/

/-- **Who receives a payout.** For each instruction that pays a holder or a user, under the premises of its single result: every
    run, also one that fails, makes at most the orders of `Paying.payments`, in this sequence. Each payout goes to one account,
    which is the entitled person's at the point that `Seen` names. An accepted run is what the single result says for the same
    plan (`Done`), and under `Distinct`, a condition for redemptions only, it is `Settled`: what only accepted runs say of the
    paid account holds, and what is left owed is on a receipt for the same person. Nothing is assumed about the called programs.
    The common form adds no guarantee about balances; those of the single results stay in `Done`, with their conditions. -/
theorem paid_or_owed (p : Paying) (h : p.Premises room s arr data program count) : ∃ g : p.Plan s arr,
    Runs ((p.payments s arr data g).calls s (p.person s arr))
      (fun t => p.Done room s t arr data program count g ∧
        (p.Distinct s arr → Settled s t (p.person s arr) (p.payments s arr data g)))
      (p.run arr data program count) s := by
  cases p with
  | collectLocked =>
    obtain ⟨i, own, stack⟩ := h
    refine ⟨(), ?_⟩
    have k := LpCollected.collect_orders i own stack
    have e : (Paying.payments s arr data .collectLocked ()).calls s (Paying.person s arr .collectLocked) =
        if LpCollected.dueOf s (role s arr 2) (role s arr 3) = 0 then [] else
          [LpCollected.Ordered s (role s arr) (LpCollected.dueOf s (role s arr 2) (role s arr 3))] := by
      simp only [Paying.payments, Payments.calls, Payout.calls, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.nil_append]
      split
      · rfl
      · exact congrArg (fun c : Calls => [c]) (funext fun m => funext fun j => propext
          ⟨fun q => ⟨q.1.1, q.2, q.1.2⟩, fun q => ⟨⟨q.1, q.2.2⟩, q.2.1⟩⟩)
    rw [e]
    exact LpFeesSettled.Runs.imp k fun t d =>
      ⟨⟨d.1, d.2.1⟩, fun _ => {
        paid := fun x m z => by obtain rfl := List.mem_singleton.mp m; cases z
        owed := fun n => absurd ⟨rfl, rfl⟩ n }⟩
  | collectRequest =>
    obtain ⟨i, own, stack⟩ := h
    refine ⟨(), ?_⟩
    have k := LpPayees.receipt_orders i own stack
    refine LpFeesSettled.Runs.imp (P := fun t => LpPayees.RequestCollected s t (role s arr) program) ?_ fun t d =>
      ⟨d, fun _ => ⟨fun x m z => ?_, fun n => absurd ⟨rfl, rfl⟩ n⟩⟩
    · simp only [Paying.payments, Payments.calls, Payout.calls, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.nil_append]
      exact k
    · simp only [Paying.payments, List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl <;> cases z
  | cancelRequest =>
    obtain ⟨i, own, stack⟩ := h
    obtain ⟨owed, whole, k⟩ := LpPayees.cancel_orders (count := count) i own stack
    refine ⟨⟨owed, whole⟩, LpFeesSettled.Runs.imp (P := fun t => LpPayees.RequestCancelled s t arr program owed) ?_ fun t d =>
      ⟨d, fun _ => ⟨fun x m z => ?_, fun n => d.receipt fun e => n ?_⟩⟩⟩
    · simp only [Paying.payments, Payments.calls, Payout.calls, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.nil_append]
      exact k
    · obtain rfl := List.mem_singleton.mp m; cases z
    · simp [Paying.payments, e]
  | executeRedemption =>
    obtain ⟨w, k⟩ := LpRequested.request_orders h
    refine ⟨w, ?_⟩
    rw [redemption_calls]
    exact LpFeesSettled.Runs.imp k fun t d => ⟨d, fun k => redemption_settled h k d⟩
  | executeDeposit =>
    obtain ⟨g, k⟩ := LpDepositValue.deposit_orders h
    refine ⟨g, ?_⟩
    change Runs ((Paying.payments s arr data .executeDeposit g).calls s (userOf s arr)) _ _ _
    rw [deposit_calls]
    refine LpFeesSettled.Runs.imp k fun t d => ⟨d, fun _ => ⟨fun x m z => ?_, d.delivered.receipt⟩⟩
    simp only [Paying.payments, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl <;> cases z
  | redeemResolved =>
    obtain ⟨i, stack, spaced, lens, kp, km, kf, apart⟩ := h
    obtain ⟨g, k⟩ := LpPayees.resolved_orders i stack spaced lens kp km kf apart
    refine ⟨g, LpFeesSettled.Runs.imp (P := fun _ => LpPayees.Redeemed s arr data program g) ?_ fun t d =>
      ⟨d, fun _ => ⟨fun x m z => ?_, fun n => absurd ⟨rfl, rfl⟩ n⟩⟩⟩
    · simp only [Paying.payments, Payments.calls, Payout.calls, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.append_assoc]
      exact k
    · obtain rfl := List.mem_singleton.mp m; cases z
end

end PerpUpG0004.LpPayouts
