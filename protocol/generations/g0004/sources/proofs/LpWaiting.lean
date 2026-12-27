/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  How long locked shares can wait. While the pool has margin locked for a position and no ordinary share is left, their settlement is
  refused (`all_locked_refused`), and no deadline ends that: from every state as in `Waiting`, and for every number of slots that the clock
  can still count, there is a run of accepted price updates of Core, with a fresh price every `gap` slots, after which
  every account but the market is as it was, a refresh of the pool changes nothing, and the settlement is still refused
  (`locked_shares_wait`). LpWaitingChecks.lean has a state with the figures of a tested run.
  The run is one of Core's program on a chain. The settlement is the Wrapper's function; that it reads the locked margin which Core's
  refresh leaves is the premise `Reads`.
-/
import PerpUpG0004.LpCohortSettled
import PerpUpG0004.LpModel
import Percolator.Core.Proofs.Price
import Percolator.Core.Proofs.PortfolioAgain
import Percolator.Core.Proofs.PortfolioWorkable
import LeanSVM.Verify.ConstructiveChainAuto

set_option autoImplicit false

namespace PerpUpG0004.LpWaiting

open LeanSVM LeanSVM.Verify PerpUpG0004.Wrapper PerpUpG0004.LpCohortSettled
open PerpUpG0003.Steps PerpUpG0003.Payment
open PerpUpG0004.LpCollected (role)
open PerpUpG0004.LpFeesSettled (capitalOf)
open PerpUpG0004.CallFrame (Lengths)

/-! ### The Wrapper: with every share locked, the settlement needs a pool without margin -/

section
variable {room : UInt64 → Nat} {s : SvmState} {arr data program : UInt64}

/-- **With no ordinary share, no settlement is accepted while margin of the pool is locked**, whatever the called programs do and
    however much money the pool has. The locked shares would get the whole equity, and the locked margin is part of the equity but not
    free. `m` is the state that the values are read in. -/
theorem all_locked_refused (i : Input s arr 17) (stack : 8192 ≤ s.stackSp.toNat) (own : Near s program) (lens : Lengths room s arr 17)
    (lay : Layout room s arr data program) (none : supplyOf s (role s arr) = 0)
    (margin : ∀ x m, started arr program s = .ok x m → marginOf m (role s arr) ≠ 0) :
    ∀ t, settleLocked arr data program s ≠ .ok () t := by
  intro t run
  obtain ⟨g, -, c, ⟨v, z, tr⟩, k⟩ := Accepted.outcome ⟨i, stack, own, run, lens, lay⟩
  obtain ⟨x, reached⟩ := tr.reached
  have mm := margin x _ reached
  have locked : lockedOf g.values (role s arr) ≠ 0 := k.shares.1 ▸ c.some_
  have supply : supplyOf g.values (role s arr) = 0 := k.shares.2.trans none
  have pay := c.pay
  have least := UInt64.le_iff_toNat_le.mp c.least
  have fits := c.equityFits
  rw [supply, UInt64.zero_add] at pay
  generalize lockedOf g.values (role s arr) = L at pay locked
  generalize capitalOf g.values (role s arr 4) = F at pay least fits
  generalize marginOf g.values (role s arr) = M at pay least fits mm
  have pos {a : UInt64} (h : a ≠ 0) : 0 < a.toNat := Nat.pos_of_ne_zero fun e => h (UInt64.toNat_inj.mp e)
  have equity : (F + M).toNat = F.toNat + M.toNat := by rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt fits
  have whole : g.pay.toNat = F.toNat + M.toNat := by
    rw [pay, LpModel.share_exact L (F + M) L (pos locked) (Nat.le_refl _), Nat.mul_div_cancel_left _ (pos locked), equity]
  rw [whole, LpModel.available_exact, equity] at least
  have := pos mm
  unfold LpModel.available at least
  split at least <;> omega
end

/-! ### Core: a new price that is the old one -/

open Percolator (Rec.Market Rec.Portfolio Rec.Leg STATUS_ACTIVE IxOp.updateOracle IxOp.refreshLeg PREM_ZERO)
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Cranks

/-- Two chains hold the same at every address but `mkt`. -/
def OnlyAt (mkt : Pubkey) (c c' : Chain) : Prop := ∀ k, k ≠ mkt → c'.acctOrEmpty k = c.acctOrEmpty k

/-- `m'` is `m` with another slot of the last price and other remainders of the two indexes, which belong to no position. -/
def Aged (m m' : Rec.Market) : Prop :=
  m' = { m with lastOracleSlot := m'.lastOracleSlot, remLong := m'.remLong, remShort := m'.remShort }

theorem Aged.trans {a b c : Rec.Market} (x : Aged a b) (y : Aged b c) : Aged a c := by
  unfold Aged at *
  rw [x] at y
  exact y

/-- An active market with a price and without funding. `Policy.MARKET_FUNDING_CFG` is 0, so ours have none. -/
structure Calm (m : Rec.Market) : Prop where
  limits : Limits m
  active : m.status = STATUS_ACTIVE
  priced : m.markPrice ≠ 0
  free : Funding.top m = 0

theorem Calm.nothing_owed {m : Rec.Market} (h : Calm m) : Funding.premium m = 0 ∧ Funding.owed m = 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, premium, owed, -⟩ := h.limits
  rw [h.free] at premium owed
  rw [Nat.zero_mul] at owed
  exact ⟨Int.natAbs_eq_zero.mp (Nat.le_zero.mp premium), Int.natAbs_eq_zero.mp (Nat.le_zero.mp owed)⟩

/-- The clock `gap` slots later. -/
def later (c : Chain) (gap : UInt64) : Chain := { c with slot := c.slot + gap }

/-- An update that repeats the price moves no index and charges nothing. -/
theorem same_price (d : Price) (calm : Calm d.mkt.before) (same : d.new = d.mkt.before.markPrice) :
    d.diff = 0 ∧ d.step = 0 ∧ d.left = 0 ∧ d.kLong = d.mkt.before.kLong.toNat ∧ d.kShort = d.mkt.before.kShort.toNat := by
  obtain ⟨premium, owed⟩ := calm.nothing_owed
  have none : d.owed = 0 := by
    unfold Price.owed Funding.owedAt
    rw [premium, owed]
    simp
  have diff : d.diff = 0 := by unfold Price.diff; rw [same]; omega
  have gain : d.gain = 0 := by unfold Price.gain; rw [same, none]; simp
  have step : d.step = 0 := by unfold Price.step; rw [gain]; rfl
  have index (w : Bool) (oi raw k rem : UInt64) : d.exact w oi raw k rem / (max 1 raw.toNat : Nat) = k.toNat := by
    unfold Price.exact
    rw [step]
    simp only [Nat.mul_zero, Int.natCast_zero, Int.mul_zero, Int.add_zero]
    have pos : 0 < max 1 raw.toNat := by omega
    rw [← Int.natCast_ediv, Nat.mul_add_div pos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
  refine ⟨diff, step, ?_, index .., index ..⟩
  unfold Price.left
  rw [none]
  simp

/-- **Core accepts the old price again in every later slot**, and then only the slot of the last price and the remainders change. -/
theorem price_again (d : Price) (calm : Calm d.mkt.before) (same : d.new = d.mkt.before.markPrice)
    (count : d.metas.length = 2) (distinct : d.Distinct) (size : d.ix.size = 9) (writable : d.mkt.writable) (signed : d.oracle.signed)
    (record : MarketAt d.mkt.old d.pid) (auth : d.mkt.before.oracleAuth = d.oracle.key) (young : d.mkt.before.lastOracleSlot < d.c.slot) :
    d.ok ∧ Aged d.mkt.before d.mkt.after ∧ d.mkt.after.lastOracleSlot = d.c.slot := by
  obtain ⟨diff, step, left, kLong, kShort⟩ := same_price d calm same
  have lim := calm.limits
  obtain ⟨-, -, -, -, -, -, -, notional, -, -, -, -, -, move, most, -⟩ := lim
  have top := UInt64.le_iff_toNat_le.mp most
  have few := UInt64.le_iff_toNat_le.mp move
  have max_ : Percolator.MAX_PRICE.toNat = 1000000000000 := rfl
  have scale : Percolator.POS_SCALE.toNat = 1000000 := rfl
  have digits : Percolator.K_SCALE.toNat = 10000 := rfl
  have bps : (1500 : UInt64).toNat = 1500 := rfl
  have budget : d.budget ≤ 150000000000 := by
    unfold Price.budget
    dsimp only
    refine Nat.div_le_of_le_mul (Nat.le_trans (Nat.mul_le_mul (max_ ▸ top) (?_ : _ ≤ 1500)) (by decide))
    split <;> omega
  have ok : d.ok := by
    refine (price_works d calm.limits).mpr ⟨count, distinct, size, writable, signed, record, calm.active, auth, young, ?_, ?_, .inr ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [same]
      refine UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun e => calm.priced (UInt64.toNat_inj.mp e))
    · rw [same]; exact most
    · unfold Fits; omega
    · omega
    · unfold Fits; rw [digits]; omega
    · rw [same, scale]
      rw [scale] at notional
      omega
    · unfold Fits; omega
    · rw [kLong]; exact Int.natCast_nonneg _
    · rw [kShort]; exact Int.natCast_nonneg _
    · rw [kLong]; exact UInt64.toNat_lt _
    · rw [kShort]; exact UInt64.toNat_lt _
  have effect := (price_effect d calm.limits ok).1
  have owed : UInt64.ofNat (PREM_ZERO.toNat + d.left).toNat = d.mkt.before.fundingOwed := by
    have zero := calm.nothing_owed.2
    unfold Funding.owed at zero
    rw [left, show ((PREM_ZERO.toNat : Int) + 0).toNat = d.mkt.before.fundingOwed.toNat by omega, UInt64.ofNat_toNat]
  rw [same, owed, kLong, kShort, Int.toNat_natCast, Int.toNat_natCast, UInt64.ofNat_toNat, UInt64.ofNat_toNat] at effect
  refine ⟨ok, ?_, by rw [effect]⟩
  unfold Aged
  rw [effect]

/-! ### The state in which shares wait -/

/-- The state: Core's books are in order, the vault covers what they owe, and the pool's portfolio `pool` holds the one position
    `leg`, in the market `mkt`, settled at the present price and with margin. -/
structure Waiting (c : Chain) (pid dex vault mkt pool : Pubkey) (leg : Rec.Leg) : Prop where
  sane : Sane c pid dex
  covers : VaultCovers c pid dex vault
  few : tokens c vault < most
  isDex : DexOf c pid dex
  market : MarketOf c pid dex mkt
  calm : Calm (marketAt c mkt)
  past : (marketAt c mkt).lastOracleSlot ≤ c.slot
  portfolio : PortfolioOf c pid dex pool
  one : positions c pool = [leg]
  place : leg.market = mkt
  settled : UpToDate c pool
  locked : (portfolioAt c pool).totalLockedMm ≠ 0
  /-- The price key is an account of its own, of a size that Solana allows. -/
  oracle : (marketAt c mkt).oracleAuth ≠ mkt ∧ (c.acctOrEmpty (marketAt c mkt).oracleAuth).data.size ≤ MAX_PERMITTED_DATA_LENGTH
  vaultApart : vault ≠ mkt

/-- `n` price updates of Core after each other: `gap` slots after the one before, each is accepted, repeats the price of the market
    and starts from the accounts that the one before has left. No other instruction runs. -/
inductive Prices (pid mkt : Pubkey) (gap : UInt64) : Nat → Chain → Chain → Prop
  | start (c : Chain) : Prices pid mkt gap 0 c c
  | next {n : Nat} {c c' : Chain} (before : Prices pid mkt gap n c c') (d : Price) (from_ : d.c = later c' gap) (program : d.pid = pid)
      (market : d.mkt.key = mkt) (price : d.new = (marketAt c' mkt).markPrice) (accepted : d.ok) : Prices pid mkt gap (n + 1) c d.after

section
variable {c c' : Chain} {pid dex vault mkt pool : Pubkey} {leg : Rec.Leg}

theorem portfolio_apart (p : PortfolioOf c pid dex pool) (m : MarketOf c pid dex mkt) : pool ≠ mkt := by
  rintro rfl
  exact absurd (p.2.1.symm.trans m.2.1) (by decide)

/-- What a position needs of its market is the same in a market that has only aged. -/
theorem upToDate_aged (only : OnlyAt mkt c c') (aged : Aged (marketAt c mkt) (marketAt c' mkt)) (apart : pool ≠ mkt) (up : UpToDate c pool) :
    UpToDate c' pool := by
  have mine : positions c' pool = positions c pool := by unfold positions; rw [only pool apart]
  have header : portfolioAt c' pool = portfolioAt c pool := by unfold portfolioAt; rw [only pool apart]
  have either (k : Pubkey) : Aged (marketAt c k) (marketAt c' k) := by
    by_cases e : k = mkt
    · rw [e]; exact aged
    · unfold marketAt Aged; rw [only k e]
  obtain ⟨settled, each, locks⟩ := up
  refine ⟨fun l member side => ?_, fun l member => ?_, by rw [mine, header]; exact locks⟩
  · rw [mine] at member
    have h := settled l member side
    dsimp only at h ⊢
    rw [either l.market]
    exact h
  · rw [mine] at member
    have h := each l member
    rw [either l.market]
    exact h

theorem later_slot {gap : UInt64} (room : c.slot.toNat + gap.toNat < 2 ^ 64) : (later c gap).slot.toNat = c.slot.toNat + gap.toNat := by
  change (c.slot + gap).toNat = _
  rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt room

/-- The call that repeats the price, signed by the market's price key, is accepted. -/
theorem price_made (w : Waiting c pid dex vault mkt pool leg) {gap : UInt64} (some_ : gap ≠ 0) (room : c.slot.toNat + gap.toNat < 2 ^ 64) :
    ∃ d : Price, d.c = later c gap ∧ d.pid = pid ∧ d.mkt.key = mkt ∧ d.new = (marketAt c mkt).markPrice ∧ d.ok := by
  generalize isKey : (marketAt c mkt).oracleAuth = key
  have oracle := isKey ▸ w.oracle
  have fits : AgaveTxBounds (later c gap) [⟨mkt, true⟩, ⟨key, false⟩] [key] (TxBuilderAuto.mkIxU8U64 IxOp.updateOracle (marketAt c mkt).markPrice) := by
    refine TxBuilderAuto.agaveTxBounds_of_slot_sizes (Nat.le_of_ble_eq_true rfl) (by simp; decide) fun m member => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact Nat.le_trans (Nat.le_of_eq w.market.2.1) (by decide)
    · exact oracle.2
  let d : Price :=
    { c := later c gap, pid := pid, sg := [key], ix := TxBuilderAuto.mkIxU8U64 IxOp.updateOracle (marketAt c mkt).markPrice,
      metas := [⟨mkt, true⟩, ⟨key, false⟩], cpi := defaultCpiHandler, linked := [], returns := fun _ _ => none,
      enough := Nat.le_of_ble_eq_true rfl, fits := fits, opcode := ⟨by simp, TxBuilderAuto.mkIxU8U64_tag ..⟩,
      policy := defaultCpiHandler_satisfies_cpiPolicyNested _, unlinked := unlinked_nil }
  have price : d.new = (marketAt c mkt).markPrice := TxBuilderAuto.mkIxU8U64_arg ..
  have pos : 0 < gap.toNat := Nat.pos_of_ne_zero fun e => some_ (UInt64.toNat_inj.mp e)
  have live : (c.acctOrEmpty mkt).lamports ≠ 0 := w.sane.2.2.2 mkt (.inr (.inl w.market))
  have young : (marketAt c mkt).lastOracleSlot < (later c gap).slot := by
    refine UInt64.lt_iff_toNat_lt.mpr ?_
    have := UInt64.le_iff_toNat_le.mp w.past
    rw [later_slot room]
    omega
  refine ⟨d, rfl, rfl, rfl, price, (price_again d w.calm price rfl ?_ ?_ ?_ (List.mem_singleton.mpr rfl)
    ⟨live, w.market.1, w.market.2.1, w.market.2.2.1⟩ isKey young).1⟩
  · unfold Attempt.Distinct
    change [mkt, key].Nodup
    simpa using Ne.symm oracle.1
  · exact TxBuilderAuto.mkIxU8U64_size ..
  · change metaIsWritable [⟨mkt, true⟩, ⟨key, false⟩] mkt = true
    simp [metaIsWritable]

/-- Every accepted call that repeats the price keeps the state, and changes no account but the market. -/
theorem price_keeps (w : Waiting c pid dex vault mkt pool leg) {gap : UInt64} (room : c.slot.toNat + gap.toNat < 2 ^ 64)
    (d : Price) (from_ : d.c = later c gap) (program : d.pid = pid) (market : d.mkt.key = mkt)
    (price : d.new = (marketAt c mkt).markPrice) (ok : d.ok) :
    d.after.slot.toNat = c.slot.toNat + gap.toNat ∧ (marketAt d.after mkt).lastOracleSlot = d.after.slot ∧
      OnlyAt mkt c d.after ∧ Aged (marketAt c mkt) (marketAt d.after mkt) ∧ Waiting d.after pid dex vault mkt pool leg := by
  have slot := later_slot room
  have before : d.mkt.before = marketAt c mkt := by
    change marketAt d.c d.mkt.key = _
    rw [from_, market]; rfl
  have calm : Calm d.mkt.before := before ▸ w.calm
  obtain ⟨count, distinct, size, writable, signed, record, -, auth, young, -⟩ := (price_works d calm.limits).mp ok
  obtain ⟨-, aged, last⟩ := price_again d calm (before ▸ price) count distinct size writable signed record auth young
  obtain ⟨-, -, record', only⟩ := price_effect d calm.limits ok
  have limits := limits_after d calm.limits ok
  have after : d.after.slot = (later c gap).slot := from_ ▸ slot_after d
  have sane : Sane (later c gap) pid dex :=
    ⟨w.sane.1, w.sane.2.1, fun k is => ⟨(w.sane.2.2.1 k is).1, Nat.le_trans (w.sane.2.2.1 k is).2 (by omega)⟩, w.sane.2.2.2⟩
  have sane := price_sane d ok dex (by rw [from_, program]; exact sane)
  rw [program] at sane
  have only : OnlyAt mkt c d.after := fun k ne => by
    refine (d.after_of_onlyChanges ok only (by rw [market]; simpa using ne)).trans ?_
    rw [from_]; rfl
  have now : d.mkt.after = marketAt d.after mkt := market ▸ rfl
  have there : d.mkt.new = d.after.acctOrEmpty mkt := market ▸ rfl
  rw [before, now] at aged
  rw [now, from_] at last
  rw [now] at limits
  rw [there, program] at record'
  generalize d.after = c1 at *
  have apart := portfolio_apart w.portfolio w.market
  have market : MarketOf c1 pid dex mkt := ⟨record'.2.1, record'.2.2.1, record'.2.2.2, by rw [aged]; exact w.market.2.2.2⟩
  have dexApart : dex ≠ mkt := by
    rintro rfl
    exact absurd (w.isDex.2.1.symm.trans w.market.2.1) (by decide)
  have sameTokens : tokens c1 vault = tokens c vault := by unfold tokens; rw [only vault w.vaultApart]
  have pools : portfolioAt c1 pool = portfolioAt c pool := by unfold portfolioAt; rw [only pool apart]
  have auth : (marketAt c1 mkt).oracleAuth = (marketAt c mkt).oracleAuth := by rw [aged]
  refine ⟨by rw [after, slot], by rw [last, after], only, aged, ?_⟩
  exact {
    sane := sane
    covers := fun ks once => by
      have each (k : Pubkey) : owedBy c1 pid dex k = owedBy c pid dex k := by
        by_cases e : k = mkt
        · subst e
          unfold owedBy
          rw [ite_eq_left market, ite_eq_left w.market, aged]
        · have a : marketAt c1 k = marketAt c k := by unfold marketAt; rw [only k e]
          have b : portfolioAt c1 k = portfolioAt c k := by unfold portfolioAt; rw [only k e]
          have isM : MarketOf c1 pid dex k ↔ MarketOf c pid dex k := by unfold MarketOf; rw [a, only k e]
          have isP : PortfolioOf c1 pid dex k ↔ PortfolioOf c pid dex k := by unfold PortfolioOf; rw [b, only k e]
          simp only [owedBy, a, b, isM, isP]
      unfold owedByAll
      rw [sameTokens, List.map_congr_left fun k _ => each k]
      exact w.covers ks once
    few := by rw [sameTokens]; exact w.few
    isDex := by unfold DexOf; rw [only dex dexApart]; exact w.isDex
    market := market
    calm := ⟨limits, by rw [aged]; exact w.calm.active, by rw [aged]; exact w.calm.priced, by rw [aged]; exact w.calm.free⟩
    past := by rw [last, after]; exact UInt64.le_refl _
    portfolio := by unfold PortfolioOf; rw [pools, only pool apart]; exact w.portfolio
    one := by unfold positions; rw [only pool apart]; exact w.one
    place := w.place
    settled := upToDate_aged only aged apart w.settled
    locked := by rw [pools]; exact w.locked
    oracle := by rw [auth, only _ w.oracle.1]; exact w.oracle
    vaultApart := w.vaultApart }

/-- **Prices can keep arriving for any number of updates**, and the state stays. -/
theorem prices_go_on (w : Waiting c pid dex vault mkt pool leg) {gap : UInt64} (some_ : gap ≠ 0) (n : Nat)
    (room : c.slot.toNat + n * gap.toNat < 2 ^ 64) :
    ∃ c', Prices pid mkt gap n c c' ∧ c'.slot.toNat = c.slot.toNat + n * gap.toNat ∧ OnlyAt mkt c c' ∧
      Aged (marketAt c mkt) (marketAt c' mkt) ∧ (n ≠ 0 → (marketAt c' mkt).lastOracleSlot = c'.slot) ∧
      Waiting c' pid dex vault mkt pool leg := by
  induction n with
  | zero => exact ⟨c, .start c, by omega, fun _ _ => rfl, rfl, fun h => absurd rfl h, w⟩
  | succ n ih =>
    have split : (n + 1) * gap.toNat = n * gap.toNat + gap.toNat := Nat.succ_mul ..
    obtain ⟨c1, run, slot, only, aged, -, w1⟩ := ih (by omega)
    obtain ⟨d, from_, program, market, price, ok⟩ := price_made w1 some_ (by omega)
    obtain ⟨slot', last, only', aged', w2⟩ := price_keeps w1 (by omega) d from_ program market price ok
    exact ⟨d.after, .next run d from_ program market price ok, by omega, fun k ne => (only' k ne).trans (only k ne), aged.trans aged',
      fun _ => last, w2⟩

/-- **A refresh of the pool is accepted in this state, from anybody, and changes nothing.** -/
theorem refresh_idle (w : Waiting c pid dex vault mkt pool leg) : ∃ r : PortfolioText.Call IxOp.refreshLeg,
    r.c = c ∧ r.pid = pid ∧ r.dex.key = dex ∧ r.portfolio.key = pool ∧ r.sg = [] ∧ r.ok ∧ PortfolioText.SameAccounts r.after c := by
  have fits : AgaveTxBounds c [⟨dex, false⟩, ⟨pool, true⟩, ⟨mkt, true⟩] [] ⟨#[IxOp.refreshLeg]⟩ := by
    refine TxBuilderAuto.agaveTxBounds_of_slot_sizes (Nat.le_of_ble_eq_true rfl) (by decide) fun m member => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact Nat.le_trans (Nat.le_of_eq w.isDex.2.1) (by decide)
    · exact Nat.le_trans (Nat.le_of_eq w.portfolio.2.1) (by decide)
    · exact Nat.le_trans (Nat.le_of_eq w.market.2.1) (by decide)
  let r : PortfolioText.Call IxOp.refreshLeg :=
    { c := c, pid := pid, sg := [], ix := ⟨#[IxOp.refreshLeg]⟩, metas := [⟨dex, false⟩, ⟨pool, true⟩, ⟨mkt, true⟩], cpi := defaultCpiHandler,
      linked := [], returns := fun _ _ => none, enough := Nat.le_of_ble_eq_true rfl, fits := fits, opcode := ⟨by decide, rfl⟩,
      policy := defaultCpiHandler_satisfies_cpiPolicyNested _, unlinked := unlinked_nil }
  have mine : r.mine = [leg] := w.one
  have markets : r.markets.map (·.key) = [mkt] := rfl
  have writes (k : Pubkey) (h : k = pool ∨ k = mkt) : metaIsWritable r.metas k = true := by
    change metaIsWritable [⟨dex, false⟩, ⟨pool, true⟩, ⟨mkt, true⟩] k = true
    rcases h with rfl | rfl <;> simp [metaIsWritable]
  have ok : r.ok := by
    refine (Percolator.Core.Proofs.PortfolioWorkable.oneOfThemWorks r vault w.sane w.covers w.few w.isDex w.portfolio ?_ ?_ (writes _ (.inl rfl)) ?_).1 rfl ?_
    · rw [markets, mine]
      simp [w.place]
    · exact List.pairwise_singleton ..
    · intro m member
      cases List.mem_singleton.mp member
      exact writes _ (.inr rfl)
    · intro l member broke
      have q := Percolator.Core.Proofs.PortfolioAgain.quiet (r := r) w.sane w.portfolio w.settled member
      unfold PortfolioText.Call.Broke PortfolioText.Call.missing PortfolioText.Call.debt at broke
      rw [q.loss] at broke
      omega
  exact ⟨r, rfl, rfl, rfl, rfl, rfl, ok, Percolator.Core.Proofs.PortfolioAgain.nothing_to_do (r := r) ⟨ok, w.sane⟩ w.settled⟩
end

/-! ### Together -/

/-- What ties the entry `s` of a settlement to the chain `c`: when the Wrapper reads its values, behind its checks, Core's refresh and
    the fee settlement, the locked margin of the pool, account 4, is the one that the chain has for the pool. -/
def Reads (s : SvmState) (arr program : UInt64) (c : Chain) (pool : Pubkey) : Prop :=
  ∀ x m, started arr program s = .ok x m → marginOf m (role s arr) = (portfolioAt c pool).totalLockedMm

/-- The entry of a settlement whose accounts have the `Layout`, while there is no ordinary share. -/
structure Asked (room : UInt64 → Nat) (s : SvmState) (arr data program : UInt64) : Prop where
  input : Input s arr 17
  stack : 8192 ≤ s.stackSp.toNat
  own : Near s program
  lens : Lengths room s arr 17
  layout : Layout room s arr data program
  none : supplyOf s (role s arr) = 0

/-- **Locked shares can wait for any number of slots.** From every state as in `Waiting`, for every distance `gap ≠ 0` of the prices and
    every number `slots` with the present slot, `slots` and `gap` together below `2 ^ 64`, there is a run in which a price arrives every `gap` slots, at least
    `slots` slots pass, and only the market changes, in its last price's slot and two remainders: so the trader keeps the position, nobody
    deposits, and nobody takes over the pool's side. Afterwards the last price is of that very slot, a refresh of the pool is accepted and changes nothing, and each
    settlement that reads the pool's locked margin from there is refused if all shares are locked. -/
theorem locked_shares_wait {c : Chain} {pid dex vault mkt pool : Pubkey} {leg : Rec.Leg} (w : Waiting c pid dex vault mkt pool leg)
    (slots : Nat) (gap : UInt64) (some_ : gap ≠ 0) (clock : c.slot.toNat + slots + gap.toNat < 2 ^ 64) :
    ∃ n c', Prices pid mkt gap n c c' ∧ c.slot.toNat + slots ≤ c'.slot.toNat ∧ (marketAt c' mkt).lastOracleSlot = c'.slot ∧
      OnlyAt mkt c c' ∧ Aged (marketAt c mkt) (marketAt c' mkt) ∧ Waiting c' pid dex vault mkt pool leg ∧
      ∃ r : PortfolioText.Call IxOp.refreshLeg, r.c = c' ∧ r.pid = pid ∧ r.dex.key = dex ∧ r.portfolio.key = pool ∧ r.ok ∧
        PortfolioText.SameAccounts r.after c' ∧
        ∀ room s arr data program, Asked room s arr data program → Reads s arr program r.after pool →
          ∀ t, settleLocked arr data program s ≠ .ok () t := by
  have pos : 0 < gap.toNat := Nat.pos_of_ne_zero fun e => some_ (UInt64.toNat_inj.mp e)
  have whole := Nat.div_add_mod slots gap.toNat
  have rest := Nat.mod_lt slots pos
  have count : (slots / gap.toNat + 1) * gap.toNat = gap.toNat * (slots / gap.toNat) + gap.toNat := by
    rw [Nat.succ_mul, Nat.mul_comm]
  obtain ⟨c', run, slot, only, aged, last, w'⟩ := prices_go_on w some_ (slots / gap.toNat + 1) (by omega)
  obtain ⟨r, rc, rp, rd, rk, -, ok, same⟩ := refresh_idle w'
  refine ⟨_, c', run, by omega, last (Nat.succ_ne_zero _), only, aged, w', r, rc, rp, rd, rk, ok, same, fun room s arr data program a reads => ?_⟩
  refine all_locked_refused a.input a.stack a.own a.lens a.layout a.none fun x m reached => ?_
  have now : portfolioAt r.after pool = portfolioAt c' pool := by unfold portfolioAt; rw [same pool]
  rw [reads x m reached, now]
  exact w'.locked

end PerpUpG0004.LpWaiting
