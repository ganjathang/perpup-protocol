/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The end of a reservation that nobody used. First the whole call with which `ReserveMarket` asks Core for the market
  (`reserve_call`): the program is Core, the list has four accounts, and the 209 bytes of data are Core's terms, with the payer as
  the one who gets the rent back. Then what Core does with a market made by such a call: once its price is too old, three calls
  that need no signature close it and pay the payer its lamports (`reservation_closes`), if nobody has paid into it. With money in
  the buffer or the insurance the last call is refused (`closes_iff_empty`).

  What Core accepts and does is not stated here again: its own proofs say when each of its calls succeeds and what it writes, for
  the pinned source. That Core runs with the program, the accounts and the bytes of the Wrapper's call is a premise (`Called`,
  `Handed`), and so is that nothing else touches the market between the calls (`Ending`).
-/
import PerpUpG0004.MarketUse
import PerpUpG0004.LpPoolBlock
import Percolator.Core.Proofs.Cranks
import Percolator.Core.Proofs.CreateMarket
import Percolator.Core.Proofs.OwnerOps
import Percolator.Core.Proofs.Resolve

set_option autoImplicit false

namespace PerpUpG0004.MarketClosing

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Wrapper PerpUpG0004.EntryProofs
open PerpUpG0004.CallFrame hiding Fits
open PerpUpG0004.LpAccounts (role nameOf)
open PerpUpG0004.LpPoolBlock (coreProgram)
open PerpUpG0004.ReservationProofs
open PerpUpG0004.MarketUse (Serves epochOf)

/-! ### The call -/

/-- `ReserveMarket` accepts only Core as account 8. -/
theorem reserve_core {arr data program keys c ceiling : UInt64} {s m : SvmState}
    (h : toCreate arr data program s = .ok (keys, c, ceiling) m) (a : Ten s arr) : nameOf s arr 8 = coreProgram := by
  have top := a.top; have room := a.room
  unfold toCreate at h
  take_step k v0 al at h
  obtain ⟨e, sp0, us⟩ := alloc_ok al (by decide) (show Keys.block.toNat ≤ _ by have : Keys.block.toNat = 184 := rfl; omega)
  have n184 : Keys.block.toNat = 184 := rfl
  rw [n184] at e us
  past h
  take_step _x v1 h1 at h
  have on : (k + Keys.number).toNat = k.toNat + 136 :=
    plus (by simp [Keys.number]; have : ACC_MEM_LO.toNat = 0x400000000 := rfl; omega)
  have u1 : Uses 184 s v1 := us.wrote (stored64 h1 (by have : ACC_MEM_LO.toNat = 0x400000000 := rfl; omega)) (by omega)
  take_step _x v q at h
  clear h
  steps [checkReserveFixed, keyAt, GraduationProofs.acc_ok, LpSteps.is_ok] at q
  obtain ⟨_, x1, q1, -, _, x2, q2, _, x3, q3, _, x4, q4, -, -, core, -⟩ := q
  obtain rfl := reads q1
  obtain rfl := reads q2
  obtain rfl := reads q3
  obtain rfl := reads q4
  rw [a.input.same u1.ran 8 (by decide)] at core
  exact (u1.name (near (a.input.acc 8 (by decide)) top).1 (by decide)).symm.trans (of_decide_eq_true core)

/-- **The whole call of a reservation to Core.** At the moment of the call, in `x`: the block names account 8, whose key is
    Core's, the list and the data (`Block`), the data is op 2 and the 26 words `terms`, and the ten accounts have the keys that they
    had at the entry. In the terms the pool is the one whose market the reservation makes (`Serves`), and the payer, account 0,
    gets the rent back; the trading fee and the leverage, which decides the margins,
    are those in the curve's record at the entry. The reward address is the one that
    `derivePool` left in the block `keys`; how it is derived is not said. -/
theorem reserve_call {arr data program keys c ceiling fee lev buf seeds : UInt64} {s m n x t : SvmState}
    (run : ReserveRun arr data program keys c ceiling fee lev buf seeds s m n x t) (a : Ten s arr) (room : 21000 ≤ s.stackSp.toNat)
    (nd : Near s data) (ng : Near s program) (spaced : Spaced (roomOf s) s arr 10) (lens : Recorded s arr 10) :
    Block s x arr buf ∧ (∀ i : UInt64, i.toNat < 10 → readPubkey x (role s arr i + 8) = nameOf s arr i) ∧
      nameOf s arr 8 = coreProgram ∧ x.mem (buf + 328) = 2 ∧ buf.toNat + 736 < 2 ^ 64 ∧ ∃ P,
        Serves (readPubkey s program) (nameOf s arr 5) (epochOf s (role s arr 5)) (s.readU64 (data + 1)) P
          (nameOf s arr 1) ∧
        Words x (buf.toNat + 329) (terms ceiling (s.readU64 (role s arr 5 + 88 + Crv.tradingFeeBps)) (s.readU64 (role s arr 5 + 88 + Crv.leverage))
          (readPubkey m (keys + Keys.reward)) P (nameOf s arr 0)) := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have top := a.top
  obtain ⟨-, serves, k1, k2, record⟩ := MarketUse.reserved_run run a nd ng
  obtain ⟨am, rm, f⟩ := ten_of_entry a room run.prefix_
  have first := create_frame am run.created
  have low := first.room; have low' := first.low; have ftop := am.top
  have names (i : UInt64) (li : i.toNat < 10) : m.readU64 (arr + 8 * i) = role s arr i := a.same f li
  have names' (i : UInt64) (li : i.toNat < 10) : n.readU64 (arr + 8 * i) = role s arr i := (am.same first li).trans (names i li)
  have an : Ten n arr :=
    { input :=
        { low := Nat.le_trans first.low am.input.low
          high := a.input.high
          acc := fun i li => by rw [names' i li]; exact a.input.acc i li
          apart := fun i j li lj => by rw [names' i li, names' j lj]; exact a.input.apart i j li lj }
      distinct := fun i j li lj q => a.distinct i j li lj (by rwa [names' i li, names' j lj] at q)
      room := by omega
      top := Nat.lt_of_le_of_lt first.low am.top }
  obtain ⟨-, op, -, -, -, -, block, words, ux, eb⟩ := create_call an run.filled
  have rule := (housed_slots a.input spaced lens.lengths).uses (to_create_uses (by omega) top run.prefix_) f.setting top
  have made : ∀ y, GraduationMoney.At m arr [0, 1] y → CallFrame.Slots s arr 10 y := fun y ⟨i, mi, q⟩ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mi
    rcases mi with rfl | rfl <;> exact ⟨_, by decide, q.trans (names _ (by decide))⟩
  have key (i : UInt64) (li : i.toNat < 10) : readPubkey n (role s arr i + 8) = nameOf s arr i := by
    have ai : Account (role s arr i) := a.input.acc i li
    have big := ai.1; have small := ai.2
    have e : (role s arr i + 8).toNat = (role s arr i).toNat + 8 := plus (by simp; omega)
    refine (key_same (by omega) fun z l r => first.keys _ ai (fun y my => ?_) (rule.sub made) z (by omega) (by omega)).trans
      ((to_create_uses (by omega) top run.prefix_).key (by omega) (by omega))
    obtain ⟨j, lj, rfl⟩ := made y my
    exact spaced j i lj li
  have stay (i : UInt64) (li : i.toNat < 10) : readPubkey x (role s arr i + 8) = nameOf s arr i := by
    have ai : Account (role s arr i) := a.input.acc i li
    have big := ai.1; have small := ai.2
    have e : (role s arr i + 8).toNat = (role s arr i).toNat + 8 := plus (by simp; omega)
    exact (ux.key (by omega) (by omega)).trans (key i li)
  have own (o : UInt64) (l : o.toNat ≤ 32) : readPubkey n (keys + o) = readPubkey m (keys + o) := by
    have e : (keys + o).toNat = keys.toNat + o.toNat := plus (by omega)
    exact key_same (by omega) fun z _ _ => first.stack z (by omega) (by omega)
  have kept (o : UInt64) (l : o.toNat ≤ 4096) : n.readU64 (c + o) = s.readU64 (role s arr 5 + 88 + o) := by
    have a5 : Account (role s arr 5) := a.input.acc 5 (by decide)
    have same : CallFrame.Same (role s arr 5) m n := first.keeps _ a5 (by
      rintro _ ⟨i, mi, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mi
      rcases mi with rfl | rfl
      · rw [names 0 (by decide)]
        exact ⟨fun q => absurd (a.distinct 0 5 (by decide) (by decide) q) (by decide), spaced 0 5 (by decide) (by decide)⟩
      · rw [names 1 (by decide)]
        exact ⟨fun q => absurd (a.distinct 1 5 (by decide) (by decide) q) (by decide), spaced 1 5 (by decide) (by decide)⟩) (rule.sub made)
    rw [record]
    exact (same.word a5 l).trans ((to_create_uses (by omega) top run.prefix_).word (near a5 top).2 l)
  have words := words ⟨by omega, by omega⟩
  rw [own _ (by decide), own _ (by decide), names' 0 (by decide), key 0 (by decide), run.fee_, run.lev_, kept _ (by decide), kept _ (by decide)] at words
  refine ⟨⟨?_, ?_⟩, stay, reserve_core run.prefix_ a, op, by omega, _, serves, words⟩
  · have h := block.head
    rwa [names' 8 (by decide)] at h
  · have h := block.list
    rwa [names' 1 (by decide), names' 2 (by decide), names' 3 (by decide), names' 4 (by decide)] at h

/-! ### The same bytes as Core reads them -/

open Percolator (Rec.Market STATUS_ACTIVE STATUS_WINDDOWN STATUS_RESOLVED)
open Percolator.Core.Audit Percolator.Core.Audit.OwnerOps Percolator.Core.Audit.Cranks Percolator.Core.Audit.Resolve

/-- The instruction data `ix` is the `n` bytes at `p`. -/
def Handed (ix : ByteArray) (x : SvmState) (p : UInt64) (n : Nat) : Prop :=
  ix.size = n ∧ ∀ i < n, byteArrayRead ix i = x.mem (p + UInt64.ofNat i)

theorem Handed.word {ix : ByteArray} {x : SvmState} {p : UInt64} {n i : Nat} (h : Handed ix x p n)
    (l : i + 8 ≤ n) : byteArrayReadU64 ix i = x.readU64 (UInt64.ofNat (p.toNat + i)) := by
  have e (k : Nat) (lk : k < 8) : byteArrayRead ix (i + k) = x.mem (UInt64.ofNat (p.toNat + i) + UInt64.ofNat k) := by
    rw [h.2 (i + k) (by omega)]
    refine congrArg x.mem (UInt64.toNat_inj.mp ?_)
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat']
    omega
  have e0 := e 0 (by decide); have e1 := e 1 (by decide); have e2 := e 2 (by decide); have e3 := e 3 (by decide)
  have e4 := e 4 (by decide); have e5 := e 5 (by decide); have e6 := e 6 (by decide); have e7 := e 7 (by decide)
  simp only [byteArrayReadU64, byteArrayReadU32, SvmState.readU64, SvmState.readU32, Nat.add_assoc, UInt64.add_assoc] at *
  simp only [Nat.reduceAdd, UInt64.reduceAdd, UInt64.reduceOfNat, Nat.add_zero, UInt64.add_zero] at *
  rw [e0, e1, e2, e3, e4, e5, e6, e7]

/-- Core's terms of a reservation: nobody holds the key of the insurance, the pool that of the buffer, and `payer` gets the
    lamports of the market back. -/
def asked (ceiling fee lev : UInt64) (reward pool payer : Pubkey) : Percolator.Core.Impl.CreateMarket.Terms where
  imBps := Policy.marketImBps lev
  mmBps := Policy.marketMmBps lev
  liqFeeBps := Policy.MARKET_LIQ_FEE_BPS
  tradeFeeBps := fee
  maxMoveBps := Policy.MARKET_MAX_MOVE_BPS
  maxOi := ceiling
  maxStaleness := Policy.MARKET_MAX_STALENESS_SLOTS
  minMm := Policy.MARKET_MIN_MM
  fundingCfg := Policy.MARKET_FUNDING_CFG
  maxFrontBps := Policy.MARKET_MAX_FRONT_BPS
  rewardRecipient := reward
  insuranceAuth := Pubkey.zero
  bufferAuth := pool
  rentTo := payer

/-- **What Core reads from the data of `reserve_call`.** -/
theorem terms_asked {d : CreateMarket.Call} {x : SvmState} {buf ceiling fee lev : UInt64} {reward pool payer : Pubkey}
    (fit : buf.toNat + 736 < 2 ^ 64) (h : Handed d.ix x (buf + 328) 209)
    (w : Words x (buf.toNat + 329) (terms ceiling fee lev reward pool payer)) : d.terms = asked ceiling fee lev reward pool payer := by
  have q : (buf + 328).toNat = buf.toNat + 328 := plus (by simp; omega)
  have r (i : Nat) (l : i < 26) : byteArrayReadU64 d.ix (1 + 8 * i) = (terms ceiling fee lev reward pool payer)[i]'l := by
    rw [h.word (by omega), q, ← w i l]
    exact congrArg (fun p => x.readU64 (UInt64.ofNat p)) (by omega)
  unfold CreateMarket.Call.terms asked byteArrayReadPubkey
  congr 1
  all_goals first
    | exact r 0 (by decide) | exact r 1 (by decide) | exact r 2 (by decide) | exact r 3 (by decide) | exact r 4 (by decide)
    | exact r 5 (by decide) | exact r 6 (by decide) | exact r 7 (by decide) | exact r 8 (by decide) | exact r 9 (by decide)
    | exact congr (congr (congr (congrArg Pubkey.mk (r 10 (by decide))) (r 11 (by decide))) (r 12 (by decide))) (r 13 (by decide))
    | exact congr (congr (congr (congrArg Pubkey.mk (r 14 (by decide))) (r 15 (by decide))) (r 16 (by decide))) (r 17 (by decide))
    | exact congr (congr (congr (congrArg Pubkey.mk (r 18 (by decide))) (r 19 (by decide))) (r 20 (by decide))) (r 21 (by decide))
    | exact congr (congr (congr (congrArg Pubkey.mk (r 22 (by decide))) (r 23 (by decide))) (r 24 (by decide))) (r 25 (by decide))

/-! ### Closing -/

/-- The market as it is stored shows no use: no contract, no unit, no position, no gain, no money in the pool and no reward. This is
    about its present state. That nobody ever traded in it is neither said nor needed. -/
structure Unused (m : Rec.Market) : Prop where
  long : m.oiLong = 0
  short : m.oiShort = 0
  unitsLong : m.rawBasisLong = 0
  unitsShort : m.rawBasisShort = 0
  legs : m.activeLegs = 0
  gains : m.totalPosPnl = 0
  pool : m.realizedPool = 0
  rewards : m.rewardAccrued = 0

/-- The market right after Core made it, in slot `slot` with the terms `t`. -/
structure Made (m : Rec.Market) (t : Percolator.Core.Impl.CreateMarket.Terms) (slot : UInt64) : Prop where
  unused : Unused m
  insurance : m.insurance = 0
  buffer : m.buffer = 0
  status : m.status = STATUS_ACTIVE
  since : m.lastOracleSlot = slot
  bound : m.maxStaleness = t.maxStaleness
  insurer : m.insuranceAuth = t.insuranceAuth
  bufferKey : m.bufferAuth = t.bufferAuth
  rent : m.rentTo = t.rentTo

theorem created {d : CreateMarket.Call} (ok : d.ok) : Made d.market.after d.terms d.c.slot := by
  obtain ⟨-, -, is⟩ := Percolator.Core.Proofs.CreateMarket.exactlyAsAsked d ok
  rw [is]
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The runtime's part of the call that a reservation makes in `x` out of the block at `buf`: `d` is a run of the program that is
    account 8 of the reservation, its four accounts are the reservation's accounts 2, 1, 3 and 4 in this order, by their keys,
    and its data is the 209 bytes behind the block's head. `reserve_call` says that the Wrapper asks for exactly this. -/
structure Called (d : CreateMarket.Call) (s x : SvmState) (arr buf : UInt64) : Prop where
  program : d.pid = nameOf s arr 8
  dex : d.dex.key = nameOf s arr 2
  market : d.market.key = nameOf s arr 1
  mint : d.mint.key = nameOf s arr 3
  oracle : d.oracle.key = nameOf s arr 4
  bytes : Handed d.ix x (buf + 328) 209

/-- Core's ops 14, 16 and 26 are sent one after the other for the market that is stored as `old`, each with the accounts and the one
    byte of data that it takes. Each finds the market as the one before left it. The last one names `payer`, whose lamports have
    room for those of the market. Nobody needs to sign. -/
structure Ending (old : ChainAcct) (pid payer : Pubkey) (down : WindDown) (over : ResolveCall) (close : CloseMkt) : Prop where
  first : down.metas.length = 1 ∧ down.ix.size = 1 ∧ down.mkt.writable ∧ down.pid = pid ∧ down.mkt.old = old
  second : over.metas.length = 1 ∧ over.ix.size = 1 ∧ over.mkt.writable ∧ over.pid = pid ∧ over.mkt.old = down.mkt.new
  third : close.metas.length = 2 ∧ close.Distinct ∧ close.ix.size = 1 ∧ close.mkt.writable ∧ close.dest.writable ∧
    close.pid = pid ∧ close.mkt.old = over.mkt.new
  paid : close.dest.key = payer
  fits : Fits (close.dest.old.lamports.toNat + old.lamports.toNat)

theorem sum_word {a b : UInt64} (h : a.toNat + b.toNat < 2 ^ 64) : (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt h

/-- What `handOn` makes of a resolved market in which only the two pots hold money: all of it is still in the market. -/
theorem handed_on {m : Rec.Market} (pool : m.realizedPool = 0) (rewards : m.rewardAccrued = 0)
    (room : Fits (m.insurance.toNat + m.buffer.toNat)) : Room m ∧ (handOn m).realizedPool = 0 ∧
      (handOn m).insurance.toNat + (handOn m).buffer.toNat + (handOn m).rewardAccrued.toNat =
        m.insurance.toNat + m.buffer.toNat := by
  unfold Fits at room
  have z : (0 : UInt64).toNat = 0 := rfl
  unfold Room handOn looseToInsurance looseBuffer
  rw [pool, rewards]
  simp only [UInt64.zero_add, z, Fits]
  by_cases a : m.insuranceAuth = Pubkey.zero <;> by_cases b : m.bufferAuth = Pubkey.zero <;>
    by_cases c : m.rewardRecipient = Pubkey.zero <;>
    simp [a, b, c, z] <;> (try rw [sum_word (by omega)]) <;> omega

section
variable {old : ChainAcct} {pid payer : Pubkey} {down : WindDown} {over : ResolveCall} {close : CloseMkt}

/-- **The end of a market without use (`Unused`).** It is active and stored as `old`, and its price is older than its terms
    allow. Then Core winds it down and resolves it, whoever asks. It closes it exactly if both pots, insurance and buffer, were
    empty, and then pays all its lamports to the account that the market names. The sum of the two pots has to fit into 64 bits.
    -/
theorem closes_iff_empty (e : Ending old pid payer down over close) (is : MarketAt old pid)
    (u : Unused (Rec.Market.readBytes old.data)) (active : (Rec.Market.readBytes old.data).status = STATUS_ACTIVE)
    (late : (Rec.Market.readBytes old.data).lastOracleSlot.toNat + (Rec.Market.readBytes old.data).maxStaleness.toNat <
      down.c.slot.toNat) (rent : (Rec.Market.readBytes old.data).rentTo = payer)
    (room : Fits ((Rec.Market.readBytes old.data).insurance.toNat + (Rec.Market.readBytes old.data).buffer.toNat)) :
    down.ok ∧ over.ok ∧
      (close.ok ↔ (Rec.Market.readBytes old.data).insurance = 0 ∧ (Rec.Market.readBytes old.data).buffer = 0) ∧
      (close.ok → close.mkt.Closed ∧ close.dest.new.lamports.toNat = close.dest.old.lamports.toNat + old.lamports.toNat) := by
  generalize hm : Rec.Market.readBytes old.data = m at u active late rent room ⊢
  obtain ⟨a1, a2, a3, a4, a5⟩ := e.first
  have b0 : down.mkt.before = m := by rw [← hm, ← a5]; rfl
  have ok1 : down.ok := (windDown_works down).mpr
    ⟨a1, a2, a3, by rw [a4, a5]; exact is, by rw [b0]; exact active, by rw [b0]; exact late⟩
  obtain ⟨r1, only1, is1, -⟩ := windDown_effect down ok1
  obtain ⟨c1, c2, c3, c4, c5⟩ := e.second
  have b1 : over.mkt.before = { m with status := STATUS_WINDDOWN } := by
    rw [← b0, ← r1]; exact congrArg (fun x : ChainAcct => Rec.Market.readBytes x.data) c5
  have res : over.resolved = { m with status := STATUS_RESOLVED, insFronted := 0, resolvedNum := min m.realizedPool m.totalPosPnl
                                      resolvedDen := m.totalPosPnl } := by
    unfold ResolveCall.resolved; rw [b1]
  obtain ⟨fits, pool, sum⟩ := handed_on (m := over.resolved) (by rw [res]; exact u.pool) (by rw [res]; exact u.rewards)
    (by rw [res]; exact room)
  have ok2 : over.ok := by
    refine resolve_works over ⟨c1, c2, c3, by rw [c4, c5, ← a4]; exact is1, ?_⟩
    rw [b1]
    exact ⟨rfl, u.long, u.short, u.unitsLong, u.unitsShort, u.legs, fun _ => fits⟩
  obtain ⟨r2, only2, is2, -⟩ := resolve_effect over ok2
  obtain ⟨d1, d2, d3, d4, d5, d6, d7⟩ := e.third
  have none_ : over.resolved.totalPosPnl = 0 := by rw [res]; exact u.gains
  have b2 : close.mkt.before = handOn over.resolved := by
    have q : over.mkt.after = handOn over.resolved := by rw [r2]; unfold settled; rw [ite_eq_left none_]
    rw [← q]; exact congrArg (fun x : ChainAcct => Rec.Market.readBytes x.data) d7
  have same : close.mkt.old.lamports = old.lamports := by
    rw [d7, only2.2.1, ← a5]
    show over.mkt.old.lamports = _
    rw [c5, only1.2.1]
  have kept : (handOn over.resolved).status = STATUS_RESOLVED ∧ (handOn over.resolved).rentTo = payer ∧
      (handOn over.resolved).activeLegs = 0 ∧ (handOn over.resolved).totalPosPnl = 0 := by
    unfold handOn
    split <;> (rw [res]; exact ⟨rfl, rent, u.legs, u.gains⟩)
  have total : over.resolved.insurance.toNat + over.resolved.buffer.toNat = m.insurance.toNat + m.buffer.toNat := by rw [res]
  rw [total] at sum
  have zero {x : UInt64} (h : x.toNat = 0) : x = 0 := UInt64.toNat_inj.mp h
  refine ⟨ok1, ok2, ⟨fun ok => ?_, fun empty => ?_⟩, fun ok => ?_⟩
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, i, b, r, -⟩ := market_onlyIf close ok
    rw [b2] at i b r
    rw [i, b, r] at sum
    have z : (0 : UInt64).toNat = 0 := rfl
    exact ⟨zero (by omega), zero (by omega)⟩
  · rw [empty.1, empty.2] at sum
    have z : (0 : UInt64).toNat = 0 := rfl
    refine market_works close ⟨d1, d2, d3, d4, d5, by rw [d6, d7, ← c4]; exact is2, ?_⟩
    rw [b2, same, e.paid]
    exact ⟨kept.1, kept.2.1, kept.2.2.1, kept.2.2.2, pool, zero (by omega), zero (by omega), zero (by omega), e.fits⟩
  · obtain ⟨closed, -, lam, -⟩ := market_closed close ok
    refine ⟨closed, ?_⟩
    rw [← same]
    exact lam

/-- **An unused reservation can be closed.** `d` is the call that made the market, with the terms of `reserve_call`. If the market
    is still as that call left it and more than the staleness bound has passed, the three calls are accepted, the market is closed
    and the payer has its lamports. -/
theorem reservation_closes {d : CreateMarket.Call} {ceiling fee lev : UInt64} {reward pool : Pubkey} (ok : d.ok)
    (t : d.terms = asked ceiling fee lev reward pool payer) (e : Ending d.market.new d.pid payer down over close)
    (late : d.c.slot.toNat + Policy.MARKET_MAX_STALENESS_SLOTS.toNat < down.c.slot.toNat) :
    down.ok ∧ over.ok ∧ close.ok ∧ close.mkt.Closed ∧
      close.dest.new.lamports.toNat = close.dest.old.lamports.toNat + d.market.new.lamports.toNat := by
  have m : Made (Rec.Market.readBytes d.market.new.data) d.terms d.c.slot := created ok
  have is := (Percolator.Core.Proofs.CreateMarket.exactlyAsAsked d ok).2.1
  obtain ⟨a, b, c, f⟩ := closes_iff_empty e is m.unused m.status (by rw [m.since, m.bound, t]; exact late)
    (by rw [m.rent, t]; rfl) (by rw [m.insurance, m.buffer]; unfold Fits; decide)
  have shut := c.mpr ⟨m.insurance, m.buffer⟩
  exact ⟨a, b, shut, f shut⟩

/-- **The same from the bytes of the reservation on.** `d` is a call of Core that got the bytes that an accepted `ReserveMarket` had
    in its memory at the call (`Handed`), and that was accepted. Then the lamports of an unused market go to account 0 of the
    reservation. Which program and which market `d` names is not said: `reserved_closes` says it, under `Called`. -/
theorem handed_closes {arr data program keys c ceiling fee lev buf seeds : UInt64} {s m n x t : SvmState}
    (run : ReserveRun arr data program keys c ceiling fee lev buf seeds s m n x t) (a : Ten s arr) (room : 21000 ≤ s.stackSp.toNat)
    (nd : Near s data) (ng : Near s program) (spaced : Spaced (roomOf s) s arr 10) (lens : Recorded s arr 10)
    {d : CreateMarket.Call} (ok : d.ok) (bytes : Handed d.ix x (buf + 328) 209)
    (e : Ending d.market.new d.pid (nameOf s arr 0) down over close)
    (late : d.c.slot.toNat + Policy.MARKET_MAX_STALENESS_SLOTS.toNat < down.c.slot.toNat) :
    down.ok ∧ over.ok ∧ close.ok ∧ close.mkt.Closed ∧
      close.dest.new.lamports.toNat = close.dest.old.lamports.toNat + d.market.new.lamports.toNat := by
  obtain ⟨-, -, -, -, fit, P, -, words⟩ := reserve_call run a room nd ng spaced lens
  exact reservation_closes ok (terms_asked fit bytes words) e late

/-- **The same from the reservation on.** `d` is the call that an accepted `ReserveMarket` made (`Called`), and Core accepted it.
    Then the three calls are calls of Core, the market that they close is account 1 of the reservation, and its lamports go to
    account 0. -/
theorem reserved_closes {arr data program keys c ceiling fee lev buf seeds : UInt64} {s m n x t : SvmState}
    (run : ReserveRun arr data program keys c ceiling fee lev buf seeds s m n x t) (a : Ten s arr) (room : 21000 ≤ s.stackSp.toNat)
    (nd : Near s data) (ng : Near s program) (spaced : Spaced (roomOf s) s arr 10) (lens : Recorded s arr 10)
    {d : CreateMarket.Call} (ok : d.ok) (call : Called d s x arr buf)
    (e : Ending d.market.new d.pid (nameOf s arr 0) down over close)
    (late : d.c.slot.toNat + Policy.MARKET_MAX_STALENESS_SLOTS.toNat < down.c.slot.toNat) :
    close.pid = coreProgram ∧ close.mkt.key = nameOf s arr 1 ∧ close.dest.key = nameOf s arr 0 ∧
      down.ok ∧ over.ok ∧ close.ok ∧ close.mkt.Closed ∧
      close.dest.new.lamports.toNat = close.dest.old.lamports.toNat + d.market.new.lamports.toNat := by
  obtain ⟨-, -, core, -⟩ := reserve_call run a room nd ng spaced lens
  have key : close.mkt.key = d.market.key :=
    calc close.mkt.key = close.mkt.old.key := (HandlerCpiWriteback.acctOrEmpty_key _ _).symm
      _ = over.mkt.new.key := congrArg ChainAcct.key e.third.2.2.2.2.2.2
      _ = over.mkt.old.key := (HandlerCpiWriteback.acctOrEmpty_key _ _).trans (HandlerCpiWriteback.acctOrEmpty_key _ _).symm
      _ = down.mkt.new.key := congrArg ChainAcct.key e.second.2.2.2.2
      _ = down.mkt.old.key := (HandlerCpiWriteback.acctOrEmpty_key _ _).trans (HandlerCpiWriteback.acctOrEmpty_key _ _).symm
      _ = d.market.new.key := congrArg ChainAcct.key e.first.2.2.2.2
      _ = d.market.key := HandlerCpiWriteback.acctOrEmpty_key _ _
  exact ⟨e.third.2.2.2.2.2.1.trans (call.program.trans core), key.trans call.market, e.paid,
    handed_closes run a room nd ng spaced lens ok call.bytes e late⟩
end

end PerpUpG0004.MarketClosing
