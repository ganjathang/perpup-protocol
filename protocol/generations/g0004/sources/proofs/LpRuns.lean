/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Statements about accepted runs of the program's own functions for the pool's shares: what an execution at
  a price has checked and called, in which order, and what a fee settlement demands of every call it makes.

  They are about the functions as the program runs them, on any state and whatever the called programs do.
  They say nothing about what a called program changes beyond what the Wrapper then reads and checks: that
  Core's refresh books every loss is Core's statement and is not connected here.
-/
import PerpUpG0003.Steps
import PerpUpG0004.Wrapper.LpExecute

namespace PerpUpG0004.LpRuns
open LeanSVM PerpUpG0003.Steps PerpUpG0004.Wrapper

/-! ### Functions that only read -/

instance (p : UInt64) : Reads (rawLoadU64 p) :=
  ⟨fun s a t h => (load64_ok.mp (show loadU64 p 0 s = .ok a t by simpa [loadU64] using h)).2⟩
instance (a i : UInt64) : Reads (acc a i) := by only_reads [acc]
instance (a i : UInt64) : Reads (dataAt a i) := by only_reads [dataAt]
instance (a : UInt64) : Reads (balance a) := by only_reads [balance]
instance (a : UInt64) : Reads (capital a) := by only_reads [capital]
instance (a b c d : UInt64) : Reads (seePlace a b c d) := by only_reads [seePlace]
instance (a : UInt64) : Reads (poolPlace a) := by only_reads [poolPlace]
instance (a b : UInt64) : Reads (legAt a b) := by only_reads [legAt]
instance (a : UInt64) : Reads (holdsPosition a) := by only_reads [holdsPosition]
instance (a b : UInt64) : Reads (limitIsArmed a b) := by only_reads [limitIsArmed]
instance (a b c : UInt64) : Reads (evidenceUsable a b c) := by only_reads [evidenceUsable]
instance (a b : UInt64) : Reads (overdue a b) := by only_reads [overdue]
instance (a b c : UInt64) (d : Bool) : Reads (checkValuation a b c d) := by only_reads [checkValuation]

theorem acc_ok {b i a : UInt64} {s t : SvmState} (h : acc b i s = .ok a t) : a = s.readU64 (b + 8 * i) ∧ t = s :=
  load64_ok.mp h
theorem dataAt_ok {b i d : UInt64} {s t : SvmState} (h : dataAt b i s = .ok d t) :
    d = AccountView.dataPtr (s.readU64 (b + 8 * i)) ∧ t = s := by
  unfold dataAt at h
  obtain ⟨a, u, one, h⟩ := bind_ok.mp h
  obtain ⟨rfl, e⟩ := acc_ok one
  obtain rfl := e.symm
  exact pure_ok.mp h
theorem balance_ok {a v : UInt64} {s t : SvmState} (h : balance a s = .ok v t) :
    v = s.readU64 (AccountView.dataPtr a + tokenAmount) ∧ t = s := load64_ok.mp h
theorem capital_ok {a v : UInt64} {s t : SvmState} (h : capital a s = .ok v t) :
    v = s.readU64 (AccountView.dataPtr a + Pfl.capital) ∧ t = s := load64_ok.mp h

/-! ### Accepted evidence -/

/-- The round in the price account whose data is at `e` is the one of the reference at `f`, it is recent by
    its time and by its signed slot at the slot and time of the clock at `c`, and no movement limit is
    armed. -/
structure Usable (s : SvmState) (e f c : UInt64) : Prop where
  digest : s.readU64 (e + Price.digest) = s.readU64 (f + Ref.digest) ∧
    s.readU64 (e + 8 + Price.digest) = s.readU64 (f + 8 + Ref.digest) ∧
    s.readU64 (e + 16 + Price.digest) = s.readU64 (f + 16 + Ref.digest)
  round : s.readU64 (e + Price.publishTime) = s.readU64 (f + Ref.time)
  time : timeUsable (s.readU64 (e + Price.publishTime)) (s.readU64 (c + 32)) = true
  slot : slotUsable (s.readU64 (e + Price.signedSlot)) (s.readU64 (c + 0)) = true
  notArmed : limitArmed (s.readU8 (f + Ref.armed)).toUInt64 (s.readU64 (f + Ref.armedAt)) (s.readU64 (c + 32)) = false

theorem usable_ok {price mintRef clock : UInt64} {s t : SvmState} (h : evidenceUsable price mintRef clock s = .ok true t) :
    Usable s (AccountView.dataPtr price) (AccountView.dataPtr mintRef) clock := by
  unfold evidenceUsable limitIsArmed at h
  generalize AccountView.dataPtr price = e at h ⊢
  generalize AccountView.dataPtr mintRef = f at h ⊢
  have no {u v : SvmState} (x : (pure false : SolanaM Bool) u = .ok true v) : False := by
    have := (pure_ok.mp x).1
    exact Bool.noConfusion this
  obtain ⟨d0, _, o, h⟩ := bind_ok.mp h
  obtain ⟨rfl, e⟩ := load64_ok.mp o
  obtain rfl := e.symm
  obtain ⟨r0, _, o, h⟩ := bind_ok.mp h
  obtain ⟨rfl, e⟩ := load64_ok.mp o
  obtain rfl := e.symm
  split at h
  · exact (no h).elim
  rename_i g0
  obtain ⟨d1, _, o, h⟩ := bind_ok.mp h
  obtain ⟨rfl, e⟩ := load64_ok.mp o
  obtain rfl := e.symm
  obtain ⟨r1, _, o, h⟩ := bind_ok.mp h
  obtain ⟨rfl, e⟩ := load64_ok.mp o
  obtain rfl := e.symm
  split at h
  · exact (no h).elim
  rename_i g1
  obtain ⟨d2, _, o, h⟩ := bind_ok.mp h
  obtain ⟨rfl, e⟩ := load64_ok.mp o
  obtain rfl := e.symm
  obtain ⟨r2, _, o, h⟩ := bind_ok.mp h
  obtain ⟨rfl, e⟩ := load64_ok.mp o
  obtain rfl := e.symm
  split at h
  · exact (no h).elim
  rename_i g2
  obtain ⟨published, _, o, h⟩ := bind_ok.mp h
  obtain ⟨rfl, e⟩ := load64_ok.mp o
  obtain rfl := e.symm
  obtain ⟨known, _, o, h⟩ := bind_ok.mp h
  obtain ⟨rfl, e⟩ := load64_ok.mp o
  obtain rfl := e.symm
  split at h
  · exact (no h).elim
  rename_i g3
  obtain ⟨now, _, o, h⟩ := bind_ok.mp h
  obtain ⟨rfl, e⟩ := load64_ok.mp o
  obtain rfl := e.symm
  split at h
  · exact (no h).elim
  rename_i g4
  obtain ⟨signed, _, o, h⟩ := bind_ok.mp h
  obtain ⟨rfl, e⟩ := load64_ok.mp o
  obtain rfl := e.symm
  obtain ⟨slot, _, o, h⟩ := bind_ok.mp h
  obtain ⟨rfl, e⟩ := load64_ok.mp o
  obtain rfl := e.symm
  split at h
  · exact (no h).elim
  rename_i g5
  obtain ⟨armed, _, o, h⟩ := bind_ok.mp h
  obtain ⟨flag, _, o1, o⟩ := bind_ok.mp o
  obtain ⟨rfl, e⟩ := load8_ok.mp o1
  obtain rfl := e.symm
  obtain ⟨at', _, o2, o⟩ := bind_ok.mp o
  obtain ⟨rfl, e⟩ := load64_ok.mp o2
  obtain rfl := e.symm
  obtain ⟨now', _, o3, o⟩ := bind_ok.mp o
  obtain ⟨rfl, e⟩ := load64_ok.mp o3
  obtain rfl := e.symm
  obtain ⟨rfl, e⟩ := pure_ok.mp o
  obtain rfl := e.symm
  have quiet := (pure_ok.mp h).1
  exact ⟨⟨by simpa using g0, by simpa using g1, by simpa using g2⟩, by simpa using g3, by simpa using g4,
    by simpa using g5, by simpa using quiet.symm⟩

/-- **What an accepted valuation at a price has checked**: the evidence, and for a pool with a position that
    the market's mark is the price shown. -/
theorem valuation_ok {block clock : UInt64} {s t : SvmState} (h : checkValuation block clock 0 true s = .ok () t) :
    t = s
    ∧ Usable s (AccountView.dataPtr (s.readU64 (block + 8 * Blk.price))) (AccountView.dataPtr (s.readU64 (block + 8 * Blk.mintRef))) clock
    ∧ ∀ positioned u, holdsPosition block s = .ok positioned u → positioned ≠ 0 →
        s.readU64 (AccountView.dataPtr (s.readU64 (block + 8 * Blk.market)) + Mkt.markPrice)
          = s.readU64 (AccountView.dataPtr (s.readU64 (block + 8 * Blk.price)) + Price.price) := by
  refine ⟨reads h, ?_⟩
  unfold checkValuation at h
  obtain ⟨price, _, o, h⟩ := bind_ok.mp h
  obtain ⟨rfl, e⟩ := acc_ok o
  obtain rfl := e.symm
  obtain ⟨positioned, _, held, h⟩ := bind_ok.mp h
  have e := reads held
  subst e
  have c : ((0 : UInt64) == 0 && (true || positioned != 0)) = true := by simp
  rw [ite_eq_left c] at h
  obtain ⟨ref, _, o, h⟩ := bind_ok.mp h
  obtain ⟨rfl, e⟩ := acc_ok o
  obtain rfl := e.symm
  obtain ⟨usable, _, evidence, h⟩ := bind_ok.mp h
  have e := reads evidence
  subst e
  obtain ⟨_, _, o, h⟩ := bind_ok.mp h
  obtain ⟨good, e⟩ := require_ok.mp o
  obtain rfl := e.symm
  subst good
  refine ⟨usable_ok evidence, fun p u hp np => ?_⟩
  rw [held] at hp
  injection hp with same _
  subst same
  have nz : (positioned != 0) = true := by simpa using np
  rw [ite_eq_left nz] at h
  obtain ⟨_, _, again, h⟩ := bind_ok.mp h
  obtain ⟨-, e⟩ := require_ok.mp again
  obtain rfl := e.symm
  obtain ⟨market, _, o, h⟩ := bind_ok.mp h
  obtain ⟨rfl, e⟩ := acc_ok o
  obtain rfl := e.symm
  obtain ⟨mark, _, o, h⟩ := bind_ok.mp h
  obtain ⟨rfl, e⟩ := load64_ok.mp o
  obtain rfl := e.symm
  obtain ⟨shown, _, o, h⟩ := bind_ok.mp h
  obtain ⟨rfl, e⟩ := load64_ok.mp o
  obtain rfl := e.symm
  obtain ⟨eq, -⟩ := require_ok.mp h
  simpa using eq

/-! ### An execution at a price -/

/-- The steps of an accepted execution at a price, in their order. `v` is the block for the pool values,
    `a` the state when it has been set aside. -/
structure Priced (arr way r clock v : UInt64) (s a b c d t : SvmState) : Prop where
  memory : a.mem = s.mem
  qualifies : priceQualifies (s.readU64 (AccountView.dataPtr (s.readU64 (arr + 8 * 5)) + Price.postedSlot))
      (s.readU64 (AccountView.dataPtr (s.readU64 (arr + 8 * 5)) + Price.publishTime))
      (s.readU64 (r + Req.requestSlot)) (s.readU64 (r + Req.requestTime)) = true
  valued : checkValuation (arr + 8) clock 0 true a = .ok () a
  refreshed : refreshPool (arr + 8) 0 a = .ok () b
  settled : ∃ p, dataAt arr 1 b = .ok p b ∧ settleFees (arr + 8) p b = .ok () c
  read : readValues (arr + 8) v c = .ok () d
  executed : (if s.readU8 (r + Req.kind) == 0 then executeDeposit arr way r v else executeRedemption arr way r v) d = .ok () t

theorem priced_ok {arr way r clock : UInt64} {s t : SvmState} (h : executePriced arr way r clock s = .ok () t) :
    ∃ v a b c d, Priced arr way r clock v s a b c d t := by
  unfold executePriced at h
  obtain ⟨v, a, alloc, h⟩ := bind_ok.mp h
  have mem : a.mem = s.mem := by
    have x := (LeanSVM.Verify.stackAlloc_ok_iff _ _ _ _).mp alloc
    rw [x.2]
  have r64 (x : UInt64) : a.readU64 x = s.readU64 x := by simp only [SvmState.readU64, SvmState.readU32, mem]
  have r8 (x : UInt64) : a.readU8 x = s.readU8 x := by simp only [SvmState.readU8, mem]
  obtain ⟨price, _, o, h⟩ := bind_ok.mp h
  obtain rfl := (reads o).symm
  simp only [dataAt, acc, bind_ok, load64_ok, pure_ok] at o
  obtain ⟨_, _, ⟨rfl, -⟩, rfl, -⟩ := o
  obtain ⟨kind, _, o, h⟩ := bind_ok.mp h
  obtain ⟨rfl, e⟩ := load8_ok.mp o
  obtain rfl := e.symm
  obtain ⟨posted, _, o, h⟩ := bind_ok.mp h
  obtain ⟨rfl, e⟩ := load64_ok.mp o
  obtain rfl := e.symm
  obtain ⟨time, _, o, h⟩ := bind_ok.mp h
  obtain ⟨rfl, e⟩ := load64_ok.mp o
  obtain rfl := e.symm
  obtain ⟨slot, _, o, h⟩ := bind_ok.mp h
  obtain ⟨rfl, e⟩ := load64_ok.mp o
  obtain rfl := e.symm
  obtain ⟨asked, _, o, h⟩ := bind_ok.mp h
  obtain ⟨rfl, e⟩ := load64_ok.mp o
  obtain rfl := e.symm
  obtain ⟨_, _, o, h⟩ := bind_ok.mp h
  obtain ⟨good, e⟩ := require_ok.mp o
  obtain rfl := e.symm
  obtain ⟨_, _, valued, h⟩ := bind_ok.mp h
  obtain rfl := (reads valued).symm
  have q : priceQualifies (s.readU64 (AccountView.dataPtr (s.readU64 (arr + 8 * 5)) + Price.postedSlot))
      (s.readU64 (AccountView.dataPtr (s.readU64 (arr + 8 * 5)) + Price.publishTime))
      (s.readU64 (r + Req.requestSlot)) (s.readU64 (r + Req.requestTime)) = true := by
    simpa only [r64] using good
  split at h
  all_goals rename_i k
  · obtain ⟨_, _, o, h⟩ := bind_ok.mp h
    obtain rfl := (reads o).symm
    obtain ⟨_, _, o, h⟩ := bind_ok.mp h
    obtain rfl := (reads o).symm
    obtain ⟨_, _, o, h⟩ := bind_ok.mp h
    obtain rfl := (reads o).symm
    obtain ⟨_, _, o, h⟩ := bind_ok.mp h
    obtain rfl := (reads o).symm
    obtain ⟨_, b, fresh, h⟩ := bind_ok.mp h
    obtain ⟨p, _, pool, h⟩ := bind_ok.mp h
    obtain rfl := (reads pool).symm
    obtain ⟨_, c, fees, h⟩ := bind_ok.mp h
    obtain ⟨_, d, values, h⟩ := bind_ok.mp h
    exact ⟨v, a, b, c, d, mem, q, valued, fresh, ⟨p, pool, fees⟩, values, by rw [← r8, ite_eq_left k]; exact h⟩
  · obtain ⟨_, b, fresh, h⟩ := bind_ok.mp h
    obtain ⟨p, _, pool, h⟩ := bind_ok.mp h
    obtain rfl := (reads pool).symm
    obtain ⟨_, c, fees, h⟩ := bind_ok.mp h
    obtain ⟨_, d, values, h⟩ := bind_ok.mp h
    exact ⟨v, a, b, c, d, mem, q, valued, fresh, ⟨p, pool, fees⟩, values, by rw [← r8, ite_eq_right k]; exact h⟩

/-- **An execution prices a request only on current evidence.** The round was posted after the request,
    and the price account shows the current round of the mint reference, recent by time and by slot, with
    no movement limit armed; a pool with a position is priced only when the market's mark is that price. -/
theorem executeLpRequest_current {arr way r clock : UInt64} {s t : SvmState} (h : executePriced arr way r clock s = .ok () t) :
    ∃ a : SvmState, a.mem = s.mem
      ∧ priceQualifies (s.readU64 (AccountView.dataPtr (s.readU64 (arr + 8 * 5)) + Price.postedSlot))
          (s.readU64 (AccountView.dataPtr (s.readU64 (arr + 8 * 5)) + Price.publishTime))
          (s.readU64 (r + Req.requestSlot)) (s.readU64 (r + Req.requestTime)) = true
      ∧ Usable a (AccountView.dataPtr (a.readU64 (arr + 8 + 8 * Blk.price))) (AccountView.dataPtr (a.readU64 (arr + 8 + 8 * Blk.mintRef))) clock
      ∧ ∀ positioned u, holdsPosition (arr + 8) a = .ok positioned u → positioned ≠ 0 →
          a.readU64 (AccountView.dataPtr (a.readU64 (arr + 8 + 8 * Blk.market)) + Mkt.markPrice)
            = a.readU64 (AccountView.dataPtr (a.readU64 (arr + 8 + 8 * Blk.price)) + Price.price) := by
  obtain ⟨v, a, b, c, d, p⟩ := priced_ok h
  obtain ⟨-, usable, mark⟩ := valuation_ok p.valued
  exact ⟨a, p.memory, p.qualifies, usable, mark⟩

/-- An accepted `callRefresh` ends in a call that the runtime accepted and recorded. -/
theorem refresh_accepted {block : UInt64} {s t : SvmState} (h : callRefresh block s = .ok () t) :
    ∃ buf u, sysInvokeSignedC buf (buf + 88) 3 0 0 u = .ok 0 t ∧ t.cpiTrace = u.cpiTrace ++ [callOf u buf (buf + 88) 3 0 0] := by
  unfold callRefresh at h
  obtain ⟨buf, _, -, k⟩ := bind_ok.mp h; clear h; have h := k; clear k
  iterate 9 (obtain ⟨_, _, -, k⟩ := bind_ok.mp h; clear h; have h := k; clear k)
  obtain ⟨rc, u, called, k⟩ := bind_ok.mp h
  obtain ⟨good, e⟩ := require_ok.mp k
  have zero : rc = 0 := by simpa using good
  subst zero
  obtain rfl := e.symm
  exact ⟨buf, _, called, (call_recorded called rfl).1⟩

/-- **The pool is refreshed before it is valued.** In an accepted execution at a price, if the pool has a
    position, Core's Refresh of the pool's portfolio was called and accepted before the fees were settled
    and before any pool value was read. -/
theorem current_after_refresh {arr way r clock : UInt64} {s t : SvmState} (h : executePriced arr way r clock s = .ok () t) :
    ∃ v a b c d, Priced arr way r clock v s a b c d t
      ∧ ∀ place u, poolPlace (arr + 8) a = .ok place u → place < legCount → callRefresh (arr + 8) a = .ok () b := by
  obtain ⟨v, a, b, c, d, p⟩ := priced_ok h
  refine ⟨v, a, b, c, d, p, fun place u found inside => ?_⟩
  have f := p.refreshed
  unfold refreshPool at f
  have active : ¬ ((0 : UInt64) ≥ 2) := by decide
  simp only [active, ite_false] at f
  obtain ⟨x, _, one, f⟩ := bind_ok.mp f
  obtain rfl := (reads one).symm
  have same : x = place := by
    rw [one] at found
    injection found
  subst same
  have no : ¬ x ≥ legCount := UInt64.not_le.mpr inside
  simp only [no, ite_false] at f
  exact f

/-! ### The instruction -/

/-- An accepted ExecuteLpRequest ends in an execution at a price or in the return of what was escrowed. -/
theorem executed_or_returned {arr program : UInt64} {s t : SvmState} (h : executeLpRequest arr program s = .ok () t) :
    ∃ way r clock a, executePriced arr way r clock a = .ok () t ∨ returnAsset arr way r a = .ok () t := by
  unfold executeLpRequest at h
  have last : ∀ {way r clock : UInt64} {a : SvmState}, priceOrReturn arr way r clock a = .ok () t →
      ∃ b, executePriced arr way r clock b = .ok () t ∨ returnAsset arr way r b = .ok () t := by
    intro way r clock a h
    unfold priceOrReturn at h
    obtain ⟨prices, u, -, h⟩ := bind_ok.mp h
    refine ⟨u, ?_⟩
    split at h
    · exact .inl h
    · exact .inr h
  repeat' (first
    | with_reducible exact ⟨_, _, _, last h⟩
    | split at h
    | (obtain ⟨_, _, -, k⟩ := bind_ok.mp h; clear h; have h := k; clear k))

/-! ### A fee settlement -/

/-- The fee escrow's balance, when `block` names its accounts in `s`. -/
abbrev escrowIn (block : UInt64) (s : SvmState) : UInt64 :=
  AccountView.dataPtr (s.readU64 (block + 8 * Blk.feeEscrow)) + tokenAmount
abbrev capitalIn (block : UInt64) (s : SvmState) : UInt64 :=
  AccountView.dataPtr (s.readU64 (block + 8 * Blk.portfolio)) + Pfl.capital
abbrev marketData (block : UInt64) (s : SvmState) : UInt64 := AccountView.dataPtr (s.readU64 (block + 8 * Blk.market))

/-- **The reward is taken whole**: after the call the escrow holds exactly `reward` more and the market's
    reward pot is empty. -/
theorem collected_ok {block reward : UInt64} {s t : SvmState} (h : collectReward block reward s = .ok () t) (some : reward ≠ 0) :
    claimReward block reward s = .ok () t ∧ t.readU64 (escrowIn block s) - s.readU64 (escrowIn block s) = reward
      ∧ t.readU64 (marketData block s + Mkt.rewardAccrued) = 0 := by
  unfold collectReward at h
  have z : (reward == 0) = false := by simpa using some
  simp only [z, Bool.false_eq_true, ite_false] at h
  obtain ⟨m, _, o, h⟩ := bind_ok.mp h
  obtain ⟨rfl, e⟩ := dataAt_ok o
  obtain rfl := e.symm
  obtain ⟨escrow, _, o, h⟩ := bind_ok.mp h
  obtain ⟨rfl, e⟩ := acc_ok o
  obtain rfl := e.symm
  obtain ⟨before, _, o, h⟩ := bind_ok.mp h
  obtain ⟨rfl, e⟩ := balance_ok o
  obtain rfl := e.symm
  obtain ⟨_, u, called, h⟩ := bind_ok.mp h
  obtain ⟨now, _, o, h⟩ := bind_ok.mp h
  obtain ⟨rfl, e⟩ := balance_ok o
  obtain rfl := e.symm
  obtain ⟨accrued, _, o, h⟩ := bind_ok.mp h
  obtain ⟨rfl, e⟩ := load64_ok.mp o
  obtain rfl := e.symm
  obtain ⟨good, e⟩ := require_ok.mp h
  obtain rfl := e.symm
  rw [Bool.and_eq_true] at good
  exact ⟨called, eq_of_beq good.1, eq_of_beq good.2⟩

/-- **What goes into the pool's capital leaves the escrow**: the escrow holds `amount` less and the pool's
    capital is `amount` more. -/
theorem deposited_ok {block amount : UInt64} {s t : SvmState} (h : depositEscrowed block amount s = .ok () t) (some : amount ≠ 0) :
    moveCollateral block (s.readU64 (block + 8 * Blk.feeEscrow)) 6 amount s = .ok () t
      ∧ s.readU64 (escrowIn block s) - t.readU64 (escrowIn block s) = amount
      ∧ t.readU64 (capitalIn block s) - s.readU64 (capitalIn block s) = amount := by
  unfold depositEscrowed at h
  have z : (amount == 0) = false := by simpa using some
  simp only [z, Bool.false_eq_true, ite_false] at h
  obtain ⟨escrow, _, o, h⟩ := bind_ok.mp h
  obtain ⟨rfl, e⟩ := acc_ok o
  obtain rfl := e.symm
  obtain ⟨portfolio, _, o, h⟩ := bind_ok.mp h
  obtain ⟨rfl, e⟩ := acc_ok o
  obtain rfl := e.symm
  obtain ⟨held, _, o, h⟩ := bind_ok.mp h
  obtain ⟨rfl, e⟩ := balance_ok o
  obtain rfl := e.symm
  obtain ⟨before, _, o, h⟩ := bind_ok.mp h
  obtain ⟨rfl, e⟩ := capital_ok o
  obtain rfl := e.symm
  obtain ⟨_, u, called, h⟩ := bind_ok.mp h
  obtain ⟨now, _, o, h⟩ := bind_ok.mp h
  obtain ⟨rfl, e⟩ := balance_ok o
  obtain rfl := e.symm
  obtain ⟨cap, _, o, h⟩ := bind_ok.mp h
  obtain ⟨rfl, e⟩ := capital_ok o
  obtain rfl := e.symm
  obtain ⟨good, e⟩ := require_ok.mp h
  obtain rfl := e.symm
  rw [Bool.and_eq_true] at good
  exact ⟨called, eq_of_beq good.1, eq_of_beq good.2⟩

/-- The buffer is taken only when the market is resolved, and then whole: after the withdrawal the escrow
    holds exactly it more, the pot is empty, and it goes into the pool's capital. -/
theorem taken_ok {block status : UInt64} {s t : SvmState} (h : takeBuffer block status s = .ok () t) :
    bufferDue status (s.readU64 (marketData block s + Mkt.buffer)) = 0 ∧ t = s
    ∨ ∃ u, status = 2
        ∧ withdrawBuffer block (s.readU64 (marketData block s + Mkt.buffer)) s = .ok () u
        ∧ u.readU64 (escrowIn block s) - s.readU64 (escrowIn block s) = s.readU64 (marketData block s + Mkt.buffer)
        ∧ u.readU64 (marketData block s + Mkt.buffer) = 0
        ∧ depositEscrowed block (s.readU64 (marketData block s + Mkt.buffer)) u = .ok () t := by
  unfold takeBuffer at h
  obtain ⟨m, _, o, h⟩ := bind_ok.mp h
  obtain ⟨rfl, e⟩ := dataAt_ok o
  obtain rfl := e.symm
  obtain ⟨buffer, _, o, h⟩ := bind_ok.mp h
  obtain ⟨rfl, e⟩ := load64_ok.mp o
  obtain rfl := e.symm
  by_cases z : bufferDue status (s.readU64 (marketData block s + Mkt.buffer)) = 0
  · rw [ite_eq_left (by simpa using z)] at h
    exact .inl ⟨z, (pure_ok.mp h).2⟩
  · have resolved : status = 2 := by
      unfold bufferDue at z
      by_cases two : status = 2
      · exact two
      · exact absurd (by simp [two]) z
    have due : bufferDue status (s.readU64 (marketData block s + Mkt.buffer)) = s.readU64 (marketData block s + Mkt.buffer) := by
      simp [bufferDue, resolved]
    rw [ite_eq_right (by simpa using z), due] at h
    obtain ⟨escrow, _, o, h⟩ := bind_ok.mp h
    obtain ⟨rfl, e⟩ := acc_ok o
    obtain rfl := e.symm
    obtain ⟨before, _, o, h⟩ := bind_ok.mp h
    obtain ⟨rfl, e⟩ := balance_ok o
    obtain rfl := e.symm
    obtain ⟨_, u, called, h⟩ := bind_ok.mp h
    obtain ⟨now, _, o, h⟩ := bind_ok.mp h
    obtain ⟨rfl, e⟩ := balance_ok o
    obtain rfl := e.symm
    obtain ⟨left, _, o, h⟩ := bind_ok.mp h
    obtain ⟨rfl, e⟩ := load64_ok.mp o
    obtain rfl := e.symm
    obtain ⟨_, _, o, h⟩ := bind_ok.mp h
    obtain ⟨good, e⟩ := require_ok.mp o
    obtain rfl := e.symm
    rw [Bool.and_eq_true] at good
    exact .inr ⟨_, resolved, called, eq_of_beq good.1, eq_of_beq good.2, h⟩

/-- **A fee settlement in its order**: nothing for a closed market; otherwise the treasury's part is
    recorded, the reward is collected, the pool's part is deposited and the carry kept, and then the
    released buffer is taken. -/
theorem settle_runs {block p : UInt64} {s t : SvmState} (h : settleFees block p s = .ok () t) :
    ∃ status, knownMarket (s.readU64 (block + 8 * Blk.market)) p s = .ok status s ∧ (status = marketGone ∧ t = s ∨
      status ≠ marketGone ∧ ∃ a b c : SvmState,
        let reward := s.readU64 (marketData block s + Mkt.rewardAccrued)
        creditTreasury p (treasuryFee reward (s.readU64 (p + Pool.feeCarry))) s = .ok () a
        ∧ collectReward block reward a = .ok () b
        ∧ depositEscrowed block (lpFee reward (b.readU64 (p + Pool.feeCarry))) b = .ok () c
        ∧ takeBuffer block status (c.writeU64 (p + Pool.feeCarry) (nextCarry reward (b.readU64 (p + Pool.feeCarry)))) = .ok () t) := by
  have keep : Reads (knownMarket (s.readU64 (block + 8 * Blk.market)) p) := by
    have : ∀ q a b c d, Reads (keyIs q a b c d) := fun q a b c d => by only_reads [keyIs]
    have : ∀ a, Reads (ownedByCore a) := fun a => by only_reads [ownedByCore]
    have : ∀ a q, Reads (marketStatus a q) := fun a q => by only_reads [marketStatus]
    only_reads [knownMarket]
  have fees : ∀ a, Reads (checkFeeAccounts a) := fun a => by
    have : ∀ a i, Reads (keyAt a i) := fun a i => by only_reads [keyAt]
    have : ∀ a m, Reads (holdsMint a m) := fun a m => by only_reads [holdsMint, keyIs]
    have : ∀ a, Reads (initialised a) := fun a => by only_reads [initialised]
    have : ∀ a m o, Reads (tokensOf a m o) := fun a m o => by only_reads [tokensOf]
    only_reads [checkFeeAccounts]
  unfold settleFees at h
  obtain ⟨market, _, o, k⟩ := bind_ok.mp h
  clear h; have h := k; clear k
  obtain ⟨rfl, e⟩ := acc_ok o
  obtain rfl := e.symm
  obtain ⟨status, _, known, k⟩ := bind_ok.mp h
  clear h; have h := k; clear k
  have e := reads known
  subst e
  refine ⟨status, known, ?_⟩
  by_cases gone : status = marketGone
  · rw [ite_eq_left (by simpa using gone)] at h
    exact .inl ⟨gone, (pure_ok.mp h).2⟩
  rw [ite_eq_right (by simpa using gone)] at h
  refine .inr ⟨gone, ?_⟩
  obtain ⟨_, _, checked, k⟩ := bind_ok.mp h
  clear h; have h := k; clear k
  have e := reads checked
  subst e
  obtain ⟨m, _, o, k⟩ := bind_ok.mp h
  clear h; have h := k; clear k
  obtain ⟨rfl, e⟩ := dataAt_ok o
  obtain rfl := e.symm
  obtain ⟨reward, _, o, k⟩ := bind_ok.mp h
  clear h; have h := k; clear k
  obtain ⟨rfl, e⟩ := load64_ok.mp o
  obtain rfl := e.symm
  obtain ⟨carry, _, o, k⟩ := bind_ok.mp h
  clear h; have h := k; clear k
  obtain ⟨rfl, e⟩ := load64_ok.mp o
  obtain rfl := e.symm
  obtain ⟨_, a, credited, k⟩ := bind_ok.mp h
  clear h; have h := k; clear k
  obtain ⟨_, b, collected, k⟩ := bind_ok.mp h
  clear h; have h := k; clear k
  obtain ⟨_, c, split, taken⟩ := bind_ok.mp h
  unfold splitReward at split
  obtain ⟨later, _, o, split⟩ := bind_ok.mp split
  obtain ⟨rfl, e⟩ := load64_ok.mp o
  obtain rfl := e.symm
  obtain ⟨_, d, deposit, split⟩ := bind_ok.mp split
  have stored := store64_ok.mp split
  subst stored
  exact ⟨a, b, d, credited, collected, deposit, taken⟩

/-! ### A request that cannot be filled as signed -/

open LeanSVM.CPI LeanSVM.Verify in
/-- The return that only the user of the request gets: if it is accepted, the caller, account 0, is this user, and the run is
    that of the return from the same state. -/
theorem holder_ok {arr way r : UInt64} {s t : SvmState} (h : returnToHolder arr way r s = .ok () t) :
    readPubkey s (s.readU64 (arr + 8 * 0) + 8) = readPubkey s (r + Req.user) ∧ returnAsset arr way r s = .ok () t := by
  unfold returnToHolder at h
  change (pubkeyEq (s.readU64 (arr + 8 * 0) + 8) (r + Req.user) >>= fun b => SolanaM.require b errNotFree >>= fun _ =>
    returnAsset arr way r) s = .ok () t at h
  obtain ⟨_, _, l2, h⟩ := bind_ok.mp h
  obtain ⟨rfl, q⟩ := (pubkeyEq_ok_iff ..).mp l2
  obtain rfl := q.symm
  obtain ⟨_, _, l3, h⟩ := bind_ok.mp h
  obtain ⟨ok, q⟩ := require_ok.mp l3
  obtain rfl := q.symm
  exact ⟨of_decide_eq_true ok, h⟩

open LeanSVM.CPI LeanSVM.Verify in
/-- For any other caller it is refused with 1473. -/
theorem holder_only {arr way r : UInt64} {s : SvmState}
    (other : readPubkey s (s.readU64 (arr + 8 * 0) + 8) ≠ readPubkey s (r + Req.user)) :
    returnToHolder arr way r s = .err errNotFree s := by
  have eq : pubkeyEq (s.readU64 (arr + 8 * 0) + 8) (r + Req.user) s = .ok false s :=
    (pubkeyEq_ok_iff ..).mpr ⟨(decide_eq_false other).symm, rfl⟩
  have key : keyAt arr 0 s = .ok (s.readU64 (arr + 8 * 0) + 8) s := rfl
  unfold returnToHolder
  simp only [Bind.bind, SolanaM.bind, key, eq]
  rfl

end PerpUpG0004.LpRuns
