/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The parts of `Wrapper.executePriced` for a request to redeem: the return of the shares, and the decision between the return,
  the redemption and the refusal of a request that waits (`executeRedemption`). Nothing is assumed about what a called program writes.
-/
import PerpUpG0004.LpRedeemed

set_option autoImplicit false
set_option maxRecDepth 4000

namespace PerpUpG0004.LpExecuteSteps

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0004.Wrapper
open PerpUpG0004.LpSteps PerpUpG0004.LpFeeCalls
open PerpUpG0004.LpFeesSettled PerpUpG0004.LpCreated PerpUpG0004.LpPoolBlock PerpUpG0004.LpStages
open PerpUpG0004.LpRedeemSteps PerpUpG0004.LpRedeemed
open PerpUpG0004.LpAccounts (role held)

/-! ### The shares go back -/

/-- The states of an accepted return: `d` after the program's own words, `y` after the order. If the shares stay owed there is no
    order. -/
structure Returning (s t : SvmState) (arr owed : UInt64) (d y : SvmState) : Prop where
  whole : owed = 0 ∨ owed = askedFor s arr
  usable : owed ≠ askedFor s arr → Usable s (role s arr 17) (readPubkey s (role s arr 2 + 8)) (readPubkey s (role s arr 15 + 8))
  owedFits : (s.readU64 (role s arr 1 + 88 + Pool.owedShares)).toNat + owed.toNat < 2 ^ 64
  waits : askedFor s arr ≤ s.readU64 (role s arr 1 + 88 + Pool.pendingRedeemShares)
  noted : Noted s d (role s arr 1) (role s arr 14) 0 owed (askedFor s arr)
  handed : Handing (role s arr 19) (role s arr 2) (role s arr 17) (role s arr 1) (askedFor s arr - owed) d y
  closed : Closing y t (role s arr 14) (role s arr 15)

/-- **The return of the shares** of a request to redeem: at most one order, to the Token program. -/
theorem returned_runs {s : SvmState} {arr way : UInt64} (i : Input s arr 20) (p : Party s arr way) (stack : 528 ≤ s.stackSp.toNat)
    (kind : s.readU8 (role s arr 14 + 88 + Req.kind) ≠ 0) (other : role s arr 14 ≠ role s arr 1) :
    ∃ owed, Runs (giving (role s arr) (askedFor s arr - owed)) (fun t => ∃ d y, Returning s t arr owed d y)
      (returnAsset arr way (role s arr 14 + 88)) s := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high; have h3 := p.low; have h4 := p.high
  have a (j : UInt64) (l : j.toNat < 20) : Account (role s arr j) := i.acc j l
  unfold returnAsset
  refine Runs.pass fun _ _ l1 => ?_
  obtain ⟨rfl, q⟩ := load8_ok.mp l1
  obtain rfl := q.symm
  rw [ite_eq_right (by simpa using kind)]
  refine Runs.pass fun _ _ l1 => Runs.pass fun _ _ l2 => Runs.pass fun _ _ l3 => ?_
  obtain ⟨rfl, q⟩ := acc_ok.mp l1
  obtain rfl := q.symm
  obtain ⟨rfl, q⟩ := acc_ok.mp l2
  obtain rfl := q.symm
  obtain ⟨rfl, q⟩ := acc_ok.mp l3
  obtain rfl := q.symm
  unfold giveAssetBack
  refine Runs.pass fun _ _ l1 => Runs.pass fun _ _ l2 => Runs.pass fun owed _ ow => Runs.pass fun _ _ l3 => ⟨owed, ?_⟩
  obtain ⟨rfl, q⟩ := load64_ok.mp l1
  obtain rfl := q.symm
  rw [p.request, data_at] at l2 l3
  obtain ⟨rfl, q⟩ := load64_ok.mp l2
  obtain rfl := q.symm
  obtain ⟨q, whole, good⟩ := owed_ok ow
  obtain rfl := q.symm
  obtain ⟨rfl, q⟩ := load8_ok.mp l3
  obtain rfl := q.symm
  rw [p.owner] at good
  rw [ite_eq_right (by simpa using kind)]
  have d1 : Aside (role s arr 1) (role s arr 14) := i.apart 1 14 (by decide) (by decide)
  refine .next fun _ b rec' => ?_
  have rb := record_ran rec' p.pool p.request (a 1 (by decide)) (a 14 (by decide))
  obtain ⟨-, fits, waits, eb⟩ := record_ok rec' p.pool p.request (a 1 (by decide)) (a 14 (by decide)) d1 other kind
  have n : Noted s b (role s arr 1) (role s arr 14) 0 owed (askedFor s arr) := by
    rw [eb]; exact noted_of s (a 1 (by decide)) (a 14 (by decide)) d1 other
  have q1 := rb.room; have q2 := rb.low
  have sp := congrArg UInt64.toNat n.sp
  have wy (o : UInt64) (l : o.toNat ≤ 24) : (way + o).toNat = way.toNat + o.toNat := plus (by omega)
  have o8 : Way.pool.toNat = 8 := rfl
  have o16 : Way.owner.toNat = 16 := rfl
  have o24 : Way.request.toNat = 24 := rfl
  have w8 := wy Way.pool (by decide); have w16 := wy Way.owner (by decide); have w24 := wy Way.request (by decide)
  have go := asset_runs (token := role s arr 11) (pool := role s arr 1) (source := role s arr 19) (mint := role s arr 2)
    (dest := role s arr 17) (amount := askedFor s arr - owed) (way := way) (b := b)
    ((rb.r64 (by omega) (by omega)).trans p.token) ((rb.r64 (by omega) (by omega)).trans p.pool) (by omega) (by omega) (by omega)
    (a 19 (by decide)) (a 2 (by decide)) (a 17 (by decide)) (a 1 (by decide))
  rw [← List.append_nil (giving _ _)]
  refine .part go.1 fun _ y ey => .done fun _ t et => ⟨b, y, whole, good, fits, waits, n, go.2 _ _ ey, ?_⟩
  have ry := rb.trans (go.2 _ _ ey).ran
  exact ended_ok et ((ry.r64 (by omega) (by omega)).trans p.request) ((ry.r64 (by omega) (by omega)).trans p.owner)
    (a 14 (by decide)) (a 15 (by decide)) (i.apart 14 15 (by decide) (by decide))

/-! ### The decision -/

/-- What a run with these figures decides: `returned`, or `burned` shares for `pay`, with `owed` of the payment and `left` of the
    shares unpaid. A return burns nothing, and `left` is what it leaves owed. -/
structure Outcome where
  returned : Bool
  burned : UInt64
  pay : UInt64
  owed : UInt64
  left : UInt64

/-- What `n` shares get for the figures that the program has read: `T` shares, the equity `E` and the quote `Q` that is free. The
    fee stays in the pool. -/
def burnedOf (n T E Q : UInt64) : UInt64 := burnedShares n T E Q
def payOf (n T E Q : UInt64) : UInt64 :=
  shareOf (burnedOf n T E Q) E T - exitFee (shareOf (burnedOf n T E Q) E T) (burnedOf n T E Q) T

/-- What the program has checked before it burns: `n` shares were asked for, `T` shares, the equity `E`, the profit `R` and the
    quote `Q` that is free are the values at `v`. The signed bounds `minOut` and `maxForfeit` hold in proportion to the shares that
    are burned, as products of natural numbers. -/
structure Decided (n minOut maxForfeit flags T E R Q : UInt64) (g : Outcome) : Prop where
  calculated : g.burned = burnedOf n T E Q
  payment : g.pay = payOf n T E Q
  some' : g.burned ≠ 0
  least : minOut.toNat * g.burned.toNat ≤ g.pay.toNat * n.toNat
  forfeit : (forfeitOf g.burned E R T).toNat * n.toNat ≤ maxForfeit.toNat * g.burned.toNat
  unpaid : g.pay = 0 → flags &&& 1 ≠ 0
  parted : g.burned < n → flags &&& 2 ≠ 0

/-- Only a part of the shares would be burned, and the holder asked for all or nothing. -/
def scarce (n burned flags : UInt64) : Bool := decide (burned < n) && flags &&& flagTakeFree == 0

/-- For the values at `v` all shares together would miss a bound that the holder signed, however much is free. -/
def missesAll (s : SvmState) (arr v : UInt64) : Bool :=
  let n := askedFor s arr; let T := s.readU64 (v + PoolVal.total); let E := s.readU64 (v + PoolVal.equity)
  redemptionReturns n n (shareOf n E T - exitFee (shareOf n E T) n T) (forfeitOf n E (s.readU64 (v + PoolVal.profit)) T)
    (s.readU64 (role s arr 14 + 88 + Req.minOut)) (s.readU64 (role s arr 14 + 88 + Req.maxForfeit))
    (s.readU8 (role s arr 14 + 88 + Req.flags)).toUInt64

/-- **The request waits**, for the values at `v`: the holder asked for all or nothing, not all is free, and no signed bound is
    missed. -/
def Waiting (s : SvmState) (arr v : UInt64) : Prop :=
  scarce (askedFor s arr) (burnedOf (askedFor s arr) (s.readU64 (v + PoolVal.total)) (s.readU64 (v + PoolVal.equity))
    (s.readU64 (v + PoolVal.available))) (s.readU8 (role s arr 14 + 88 + Req.flags)).toUInt64 = true ∧ missesAll s arr v = false

/-- The caller, account 0, is the user of the request. -/
abbrev ByUser (s : SvmState) (arr : UInt64) : Prop :=
  readPubkey s (role s arr 0 + 8) = readPubkey s (role s arr 14 + 88 + Req.user)

/-- How the program chooses the outcome `g` in the state `s`, from the values at `v`. So `s` fixes `returned`, `burned` and `pay`
    of a run that is accepted; whether it is, for a request that waits, is `waiting_refused` and `waiting_by_user`. -/
structure Chosen (s : SvmState) (arr v : UInt64) (g : Outcome) : Prop where
  burned : g.burned = burnedOf (askedFor s arr) (s.readU64 (v + PoolVal.total)) (s.readU64 (v + PoolVal.equity))
    (s.readU64 (v + PoolVal.available))
  pay : g.pay = payOf (askedFor s arr) (s.readU64 (v + PoolVal.total)) (s.readU64 (v + PoolVal.equity))
    (s.readU64 (v + PoolVal.available))
  returned : g.returned = (scarce (askedFor s arr) g.burned (s.readU8 (role s arr 14 + 88 + Req.flags)).toUInt64 ||
    redemptionReturns (askedFor s arr) g.burned g.pay
      (forfeitOf g.burned (s.readU64 (v + PoolVal.equity)) (s.readU64 (v + PoolVal.profit)) (s.readU64 (v + PoolVal.total)))
      (s.readU64 (role s arr 14 + 88 + Req.minOut)) (s.readU64 (role s arr 14 + 88 + Req.maxForfeit))
      (s.readU8 (role s arr 14 + 88 + Req.flags)).toUInt64)

theorem Chosen.unique {s : SvmState} {arr v : UInt64} {g h : Outcome} (a : Chosen s arr v g) (b : Chosen s arr v h) :
    g.returned = h.returned ∧ g.burned = h.burned ∧ g.pay = h.pay := by
  have p : g.burned = h.burned := a.burned.trans b.burned.symm
  have q : g.pay = h.pay := a.pay.trans b.pay.symm
  exact ⟨by rw [a.returned, b.returned, q, p], p, q⟩

/-- No more shares are burned than were asked for. -/
theorem burned_le (n T E Q : UInt64) : burnedOf n T E Q ≤ n := by
  unfold burnedOf burnedShares
  split
  · exact UInt64.le_refl _
  · rw [UInt64.min_def]
    split
    · exact UInt64.le_refl _
    · rename_i h
      exact UInt64.le_of_lt (UInt64.not_le.mp h)

/-- A request that not enough is free for: the shares go back, and only if a bound is missed or the user is the caller. -/
theorem waits_runs {s : SvmState} {arr way v : UInt64} (e : Entry s arr way v) :
    ∃ owed, Runs (giving (role s arr) (askedFor s arr - owed))
      (fun t => (missesAll s arr v = true ∨ ByUser s arr) ∧ ∃ d y, Returning s t arr owed d y)
      (redemptionWaits arr way (role s arr 14 + 88) v) s := by
  have h1 := e.input.low; have h2 := e.stack
  unfold redemptionWaits
  refine Runs.pass fun _ _ l1 => Runs.pass fun _ _ l2 => Runs.pass fun _ _ l3 => ?_
  obtain ⟨rfl, q⟩ := load64_ok.mp l1
  obtain rfl := q.symm
  obtain ⟨rfl, q⟩ := load64_ok.mp l2
  obtain rfl := q.symm
  obtain ⟨rfl, q⟩ := load64_ok.mp l3
  obtain rfl := q.symm
  dsimp only
  refine Runs.pass fun _ _ l1 => Runs.pass fun _ _ l2 => Runs.pass fun _ _ l3 => Runs.pass fun _ _ l4 => ?_
  obtain ⟨rfl, q⟩ := load64_ok.mp l1
  obtain rfl := q.symm
  obtain ⟨rfl, q⟩ := load64_ok.mp l2
  obtain rfl := q.symm
  obtain ⟨rfl, q⟩ := load64_ok.mp l3
  obtain rfl := q.symm
  obtain ⟨rfl, q⟩ := load8_ok.mp l4
  obtain rfl := q.symm
  refine Runs.pass fun _ _ l1 => Runs.pass fun _ _ l2 => Runs.pass fun _ _ l3 => ?_
  steps [keyAt, acc_ok] at l1
  obtain ⟨rfl, q⟩ := l1
  obtain rfl := q.symm
  obtain ⟨rfl, q⟩ := (pubkeyEq_ok_iff ..).mp l2
  obtain rfl := q.symm
  obtain ⟨ok, q⟩ := require_ok.mp l3
  obtain rfl := q.symm
  obtain ⟨left, h⟩ := returned_runs e.input e.party (by omega) e.kind e.request
  refine ⟨left, Runs.imp h fun t r => ⟨?_, r⟩⟩
  exact (Bool.or_eq_true _ _ ▸ ok).imp id of_decide_eq_true

/-- **The decision and what follows it**, from the values at `v` on. -/
theorem execute_runs {s : SvmState} {arr way v : UInt64} (e : Entry s arr way v) :
    ∃ g : Outcome, Runs (if g.returned then giving (role s arr) (askedFor s arr - g.left)
        else redemption (acct s (arr + 8)) (role s arr) (s.readU64 (v + PoolVal.positioned)) g.burned
          (askedFor s arr - g.burned - g.left) g.pay g.owed)
      (fun t => Chosen s arr v g ∧ (g.returned = true ∧ (∃ d y, Returning s t arr g.left d y) ∨
        g.returned = false ∧ Decided (askedFor s arr) (s.readU64 (role s arr 14 + 88 + Req.minOut))
          (s.readU64 (role s arr 14 + 88 + Req.maxForfeit)) (s.readU8 (role s arr 14 + 88 + Req.flags)).toUInt64
          (s.readU64 (v + PoolVal.total)) (s.readU64 (v + PoolVal.equity)) (s.readU64 (v + PoolVal.profit))
          (s.readU64 (v + PoolVal.available)) g ∧
          Granted s arr v g.pay g.burned g.owed g.left ∧ ∃ u y w x, Stages s t arr v g.pay g.burned g.owed g.left u y w x))
      (executeRedemption arr way (role s arr 14 + 88) v) s := by
  have h1 := e.input.low; have h2 := e.stack
  haveI : Nonempty Outcome := ⟨⟨true, 0, 0, 0, 0⟩⟩
  unfold executeRedemption
  refine Runs.pass fun _ _ l1 => Runs.pass fun _ _ l2 => Runs.pass fun _ _ l3 => Runs.pass fun _ _ l4 => ?_
  obtain ⟨rfl, q⟩ := load64_ok.mp l1
  obtain rfl := q.symm
  obtain ⟨rfl, q⟩ := load64_ok.mp l2
  obtain rfl := q.symm
  obtain ⟨rfl, q⟩ := load64_ok.mp l3
  obtain rfl := q.symm
  obtain ⟨rfl, q⟩ := load64_ok.mp l4
  obtain rfl := q.symm
  dsimp only
  refine Runs.pass fun _ _ l1 => Runs.pass fun _ _ l2 => ?_
  obtain ⟨rfl, q⟩ := load64_ok.mp l1
  obtain rfl := q.symm
  obtain ⟨rfl, q⟩ := load8_ok.mp l2
  obtain rfl := q.symm
  split
  · rename_i short
    obtain ⟨left, h⟩ := waits_runs e
    exact ⟨⟨true, burnedOf (askedFor s arr) (s.readU64 (v + PoolVal.total)) (s.readU64 (v + PoolVal.equity))
        (s.readU64 (v + PoolVal.available)), payOf (askedFor s arr) (s.readU64 (v + PoolVal.total))
        (s.readU64 (v + PoolVal.equity)) (s.readU64 (v + PoolVal.available)), 0, left⟩, h.1, fun x t run =>
      ⟨⟨rfl, rfl, (Bool.or_eq_true _ _ ▸ .inl short : (scarce _ _ _ || _) = true).symm⟩, .inl ⟨rfl, (h.2 x t run).2⟩⟩⟩
  rename_i enough
  have enough : scarce (askedFor s arr) (burnedOf (askedFor s arr) (s.readU64 (v + PoolVal.total)) (s.readU64 (v + PoolVal.equity))
      (s.readU64 (v + PoolVal.available))) (s.readU8 (role s arr 14 + 88 + Req.flags)).toUInt64 = false :=
    Bool.not_eq_true _ ▸ enough
  refine Runs.pass fun _ _ l3 => Runs.pass fun _ _ l4 => ?_
  obtain ⟨rfl, q⟩ := load64_ok.mp l3
  obtain rfl := q.symm
  obtain ⟨rfl, q⟩ := load64_ok.mp l4
  obtain rfl := q.symm
  split
  · rename_i go
    obtain ⟨left, h⟩ := returned_runs e.input e.party (by omega) e.kind e.request
    exact ⟨⟨true, burnedOf (askedFor s arr) (s.readU64 (v + PoolVal.total)) (s.readU64 (v + PoolVal.equity))
        (s.readU64 (v + PoolVal.available)), payOf (askedFor s arr) (s.readU64 (v + PoolVal.total))
        (s.readU64 (v + PoolVal.equity)) (s.readU64 (v + PoolVal.available)), 0, left⟩, h.1, fun x t run =>
      ⟨⟨rfl, rfl, (Bool.or_eq_true _ _ ▸ .inr go : (_ || redemptionReturns _ _ _ _ _ _ _) = true).symm⟩, .inl ⟨rfl, h.2 x t run⟩⟩⟩
  · rename_i go
    have f5 (short : burnedOf (askedFor s arr) (s.readU64 (v + PoolVal.total)) (s.readU64 (v + PoolVal.equity))
        (s.readU64 (v + PoolVal.available)) < askedFor s arr) :
        (s.readU8 (role s arr 14 + 88 + Req.flags)).toUInt64 &&& 2 ≠ 0 := fun z => by
      have z : (s.readU8 (role s arr 14 + 88 + Req.flags)).toUInt64 &&& flagTakeFree = 0 := z
      unfold scarce at enough
      rw [decide_eq_true short, z] at enough
      exact absurd enough (by decide)
    obtain ⟨f1, f2, f3, f4⟩ := LpModel.executed_redemption _ _ _ _ _ _ _ (Bool.not_eq_true _ ▸ go)
    obtain ⟨owed, left, h⟩ := redeem_runs (burned := burnedOf (askedFor s arr) (s.readU64 (v + PoolVal.total))
      (s.readU64 (v + PoolVal.equity)) (s.readU64 (v + PoolVal.available))) (pay := payOf (askedFor s arr)
      (s.readU64 (v + PoolVal.total)) (s.readU64 (v + PoolVal.equity)) (s.readU64 (v + PoolVal.available))) e
    exact ⟨⟨false, _, _, owed, left⟩, h.1, fun x t run =>
      ⟨⟨rfl, rfl, (Bool.or_eq_false_iff.mpr ⟨enough, Bool.not_eq_true _ ▸ go⟩).symm⟩, .inr ⟨rfl, ⟨rfl, rfl, f1, f2, f3, f4, f5⟩, h.2 x t run⟩⟩⟩

/-! ### A request that waits -/

theorem bind_load64 {α : Type} (p o : UInt64) (f : UInt64 → SolanaM α) (s : SvmState) :
    (loadU64 p o >>= f) s = f (s.readU64 (p + o)) s := rfl
theorem bind_load8 {α : Type} (p o : UInt64) (f : UInt8 → SolanaM α) (s : SvmState) :
    (loadU8 p o >>= f) s = f (s.readU8 (p + o)) s := rfl
theorem bind_key {α : Type} (arr i : UInt64) (f : UInt64 → SolanaM α) (s : SvmState) :
    (keyAt arr i >>= f) s = f (s.readU64 (arr + 8 * i) + 8) s := rfl
theorem bind_run {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {a : α} {s t : SvmState} (h : m s = .ok a t) :
    (m >>= f) s = f a t := by
  simp only [Bind.bind, SolanaM.bind, h]
theorem bind_refused {α : Type} (e : UInt64) (f : Unit → SolanaM α) (s : SvmState) :
    (SolanaM.require false e >>= f) s = .err e s := rfl

/-- **A request that waits stays.** Whoever executes it, except its user, is refused with 1473 in the state behind the reading of
    the values. A refused instruction leaves no state: the runtime discards what the run wrote. -/
theorem waiting_refused {s : SvmState} {arr way v : UInt64} (w : Waiting s arr v) (other : ¬ ByUser s arr) :
    executeRedemption arr way (role s arr 14 + 88) v s = .err errNotFree s := by
  obtain ⟨w, m⟩ := w
  unfold scarce burnedOf askedFor at w
  unfold missesAll askedFor at m
  dsimp only at m
  have eq : pubkeyEq (s.readU64 (arr + 8 * 0) + 8) (role s arr 14 + 88 + Req.user) s = .ok false s :=
    (pubkeyEq_ok_iff ..).mpr ⟨(decide_eq_false other).symm, rfl⟩
  unfold executeRedemption
  rw [bind_load64, bind_load64, bind_load64, bind_load64]
  dsimp only
  rw [bind_load64, bind_load8, ite_eq_left w]
  unfold redemptionWaits
  rw [bind_load64, bind_load64, bind_load64]
  dsimp only
  rw [bind_load64, bind_load64, bind_load64, bind_load8, bind_key, bind_run eq, m, Bool.false_or, bind_refused]

/-- So an accepted execution of a request that waits is one by its user, who gets the shares back. -/
theorem waiting_by_user {s t : SvmState} {arr way v : UInt64} (w : Waiting s arr v)
    (run : executeRedemption arr way (role s arr 14 + 88) v s = .ok () t) : ByUser s arr :=
  Classical.byContradiction fun n => by rw [waiting_refused w n] at run; cases run

end PerpUpG0004.LpExecuteSteps
