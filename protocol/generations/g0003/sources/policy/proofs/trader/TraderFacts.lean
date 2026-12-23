/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Three questions a trader asks, answered by joining theorems of the unmodified upstream Core
  (percolator-lean 6655750b). Read README.md first: it states the limits of each answer.
  Nothing here is a new model. "Compiled" below means `Percolator.Core.dispatch`.
-/
import Percolator.Core.Proofs.LiquidateDslHealthyReject
import Percolator.Core.Proofs.LiquidateDslModes
import Percolator.Core.Proofs.LiquidateDslMode1
import Percolator.Core.Proofs.WindDown
import Percolator.Verify.AbstractKernelSpecs
import Percolator.Core.Proofs.LiquidateDslNVFixRej
import PerpUpG0003.Policy

set_option autoImplicit false

namespace PerpUpG0003.Trader

open LeanSVM LeanSVM.Svm.Decl LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit Percolator.Core.Proofs

/-! ## Loss -/

/-- Compiled. A successful bankruptcy closing (Liquidate mode 0) takes the whole free balance and the
    one position. Every other position of the portfolio is bit for bit unchanged, the market's buffer
    pays what is missing, and no account except dex, market, this portfolio, the fee receiver and the
    vault changes its data or owner. So other portfolios of the same person and their token accounts
    are not charged. -/
theorem bankruptcy_takes_free_balance_and_one_position (c : Chain) (pid : Pubkey)
    (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (S : LocalTxSetup c ms sg ix pid) (live : VaultLive c ms) (classic : pid ≠ splToken2022ProgId)
    (pos : 0 < ix.size) (op : byteArrayRead ix 0 = IxOp.liquidate)
    (mode0 : ix.size < 2 ∨ byteArrayRead ix 1 = 0) (ok : coreOk c pid ms sg ix = true) :
    ∃ dex mkt pfl liqTok mint vault tok rest d' m' p' j,
      ms = dex :: mkt :: pfl :: liqTok :: mint :: vault :: tok :: rest ∧ j < MAX_LEGS.toNat ∧
      (runCore c pid ms sg ix).accts dex.key = some d' ∧
      liqSplFlow c (runCore c pid ms sg ix) vault.key liqTok.key
        ((Dex.readBytes (c.acctOrEmpty dex.key).data).vaultBalance - (Dex.readBytes d'.data).vaultBalance) ∧
      (runCore c pid ms sg ix).accts mkt.key = some m' ∧
      (runCore c pid ms sg ix).accts pfl.key = some p' ∧
      (PortfolioHeader.readBytes p'.data).capital = 0 ∧
      (legAt p'.data j).active = 0 ∧
      (∀ k < MAX_LEGS.toNat, k ≠ j → legAt p'.data k = legAt (c.acctOrEmpty pfl.key).data k) ∧
      (let m0 := Market.readBytes (c.acctOrEmpty mkt.key).data
       let p0 := PortfolioHeader.readBytes (c.acctOrEmpty pfl.key).data
       let l0 := legAt (c.acctOrEmpty pfl.key).data j
       let missing := Nat.min (liqRawLossNat m0 l0) (2 ^ 64 - 1) -
         (p0.capital.toNat + l0.lockedMm.toNat + l0.posPnl.toNat)
       0 < missing ∧ (Market.readBytes m'.data).buffer.toNat = m0.buffer.toNat - Nat.min missing m0.buffer.toNat) ∧
      (∀ k a, k ≠ dex.key → k ≠ mkt.key → k ≠ pfl.key → k ≠ liqTok.key → k ≠ vault.key →
        c.accts k = some a →
        ∃ a', (runCore c pid ms sg ix).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data) := by
  obtain ⟨dex, mkt, pfl, liqTok, mint, vault, tok, rest, d', m', p', hMs, -, -, hD, -, hSpl, -, hM, -, -, -, -,
      hP, -, ⟨j, hj, -, -, -, -, -, hMissing, hBuffer, -, -, -, hCap, -, hActive, -, hLegs⟩, hFrame⟩ :=
    liquidateMode0BankruptcySafety_proved c pid ms sg ix S live classic pos op mode0 ok
  exact ⟨dex, mkt, pfl, liqTok, mint, vault, tok, rest, d', m', p', j, hMs, hj, hD, hSpl, hM, hP, hCap, hActive, hLegs,
    ⟨hMissing, hBuffer⟩, hFrame⟩

/-- Compiled. A successful takeover (mode 1) changes the data of no account except dex, market, the
    liquidated portfolio, the fee receiver, the vault and the taker's portfolio, whose owner signed.
    Every other position of the liquidated portfolio is unchanged. -/
theorem takeover_touches_one_position (c : Chain) (pid : Pubkey)
    (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (S : LocalTxSetup c ms sg ix pid) (live : VaultLive c ms) (classic : pid ≠ splToken2022ProgId)
    (size : 2 ≤ ix.size) (op : byteArrayRead ix 0 = IxOp.liquidate)
    (mode1 : byteArrayRead ix 1 = 1) (ok : coreOk c pid ms sg ix = true) :
    ∃ dex mkt pfl liqTok mint vault tok liqPfl liqOwner tail d' p' j,
      ms = dex :: mkt :: pfl :: liqTok :: mint :: vault :: tok :: liqPfl :: liqOwner :: tail ∧
      liqPfl.key ≠ pfl.key ∧ liqOwner.key ∈ sg ∧
      (PortfolioHeader.readBytes (c.acctOrEmpty liqPfl.key).data).owner = liqOwner.key ∧
      (runCore c pid ms sg ix).accts dex.key = some d' ∧
      liqSplFlow c (runCore c pid ms sg ix) vault.key liqTok.key
        ((Dex.readBytes (c.acctOrEmpty dex.key).data).vaultBalance - (Dex.readBytes d'.data).vaultBalance) ∧
      (runCore c pid ms sg ix).accts pfl.key = some p' ∧ j < MAX_LEGS.toNat ∧
      (∀ k < MAX_LEGS.toNat, k ≠ j → legAt p'.data k = legAt (c.acctOrEmpty pfl.key).data k) ∧
      (∀ k a, k ≠ dex.key → k ≠ mkt.key → k ≠ pfl.key → k ≠ liqTok.key → k ≠ vault.key → k ≠ liqPfl.key →
        c.accts k = some a →
        ∃ a', (runCore c pid ms sg ix).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data) := by
  obtain ⟨dex, mkt, pfl, liqTok, mint, vault, tok, liqPfl, liqOwner, tail, d', _, p', _, hMs, -, hNe, -,
      hSigned, -, hOwner, -, hD, -, hSpl, -, -, -, -, -, -, -, -, -, hP, -, -, -,
      ⟨j, hj, _, -, _, -, -, -, -, -, -, -, hLegs, -⟩, hFrame⟩ :=
    liquidateMode1TakeoverAndPartial_proved c pid ms sg ix S live classic size op mode1 ok
  exact ⟨dex, mkt, pfl, liqTok, mint, vault, tok, liqPfl, liqOwner, tail, d', p', j, hMs, hNe, hSigned,
    hOwner, hD, hSpl, hP, hj, hLegs, hFrame⟩

open Percolator.Core.Kernels Percolator.Core.Kernels.Specs in
/-- Kernel function, not a whole instruction. Where Core settles a price loss with `settleFirewallLoss`,
    it takes it from this position's pending profit, then from the free balance, then from this
    position's locked margin, never more than is there. What is left is the shortfall. The total
    locked margin falls by exactly what this position's lock falls, so no other lock is used. -/
theorem loss_split (d m p lp : Ptr) (f : Specs.Frame d m p lp) (posPnl loss : UInt64) (allowBankrupt : Bool)
    (s s' : SvmState) (ret : UInt64 × UInt64) (D : Dex) (M : Market) (H : PortfolioHeader) (L : Leg)
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s lp = L) (run : settleFirewallLoss d m p lp posPnl loss allowBankrupt s = .ok ret s') :
    ∃ fromPnl fromFree fromLock H' L',
      fromPnl ≤ posPnl ∧ fromFree ≤ H.capital ∧ fromLock ≤ L.lockedMm ∧
      fromPnl = minU loss posPnl ∧ fromFree = minU (loss - fromPnl) H.capital ∧
      fromLock = minU (loss - fromPnl - fromFree) L.lockedMm ∧ ret.1 = posPnl - fromPnl ∧ ret.2 = loss - fromPnl - fromFree - fromLock ∧
      PortfolioHeader.read s' p = H' ∧ Leg.read s' lp = L' ∧
      H' = { H with capital := H.capital - fromFree, totalLockedMm := H.totalLockedMm - fromLock } ∧
      L' = { L with lockedMm := L.lockedMm - fromLock } ∧
      (ret.2 ≠ 0 → H'.capital = 0 ∧ L'.lockedMm = 0) := by
  obtain ⟨h1, h2, -, -, _, _, H', L', ctx, hH', hL', -, -, -, -, -, -, -, hZero⟩ :=
    settleFirewallLoss_spec f posPnl loss allowBankrupt s s' ret hD hM hH hL run
  have le : ∀ a b : UInt64, minU a b ≤ b := by
    intro a b; unfold minU; split
    · rename_i h; exact UInt64.le_of_lt h
    · exact UInt64.le_refl b
  exact ⟨_, _, _, H', L', le _ _, le _ _, le _ _, rfl, rfl, rfl, h1, h2, ctx.rh, ctx.rl, hH', hL', hZero⟩

/-! ## Profit -/

/-- `p * n / d` with `n ≤ d` is at most `p`, and less than `p` exactly when the ratio is not full. -/
theorem floor_share (p n d : Nat) (le : n ≤ d) :
    (if d = 0 then 0 else p * n / d) ≤ p ∧
      ((if d = 0 then 0 else p * n / d) < p ↔ 0 < p ∧ (d = 0 ∨ n < d)) := by
  by_cases hd : d = 0
  · simp [hd]
  have hd' : 0 < d := Nat.pos_of_ne_zero hd
  rw [ite_eq_right hd]
  simp only [hd, false_or]
  refine ⟨Nat.div_le_of_le_mul (by rw [Nat.mul_comm d]; exact Nat.mul_le_mul_left p le), ?_⟩
  rw [Nat.div_lt_iff_lt_mul hd']
  refine ⟨fun h => ⟨Nat.pos_of_ne_zero ?_, Nat.lt_of_mul_lt_mul_left h⟩, fun h => Nat.mul_lt_mul_of_pos_left h.2 h.1⟩
  rintro rfl
  simp at h

/-- Compiled. A successful claim on a resolved market credits the free balance with the pending profit
    times the market's ratio, rounded down, and sets the pending profit to zero: the rest is not owed
    later. With a ratio of at most one (resolution writes such a ratio, see `claim_after_resolution`),
    the credit is less than the profit exactly when the ratio is below one (or has no denominator). -/
theorem claim_credits_the_funded_share (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (S : LocalTxSetup c ms sg ix pid) (live : Live c ms) (pos : 0 < ix.size)
    (op : byteArrayRead ix 0 = IxOp.claimResolved) (ok : coreOk c pid ms sg ix = true) :
    ∃ dex mkt pfl rest p' i, ms = dex :: mkt :: pfl :: rest ∧ i < MAX_LEGS.toNat ∧
      (runCore c pid ms sg ix).accts pfl.key = some p' ∧
      let m0 := Market.readBytes (c.acctOrEmpty mkt.key).data
      let p0 := PortfolioHeader.readBytes (c.acctOrEmpty pfl.key).data
      let l0 := legAt (c.acctOrEmpty pfl.key).data i
      let paid := resolvedPayoutNat m0 l0
      m0.status = STATUS_RESOLVED ∧
      (PortfolioHeader.readBytes p'.data).capital.toNat = p0.capital.toNat + paid ∧
      (legAt p'.data i).posPnl = 0 ∧
      (m0.resolvedNum.toNat ≤ m0.resolvedDen.toNat →
        paid ≤ l0.posPnl.toNat ∧
        (paid < l0.posPnl.toNat ↔
          0 < l0.posPnl.toNat ∧ (m0.resolvedDen.toNat = 0 ∨ m0.resolvedNum.toNat < m0.resolvedDen.toNat))) := by
  obtain ⟨dex, mkt, pfl, rest, _, _, p', i, hMs, hi, -, -, hStatus, -, -, -, -, -, -, -, -, -, hP, -, hCap, hZero, -⟩ :=
    claimResolvedPayoutAndSolvency_proved c pid ms sg ix S live pos op ok
  refine ⟨dex, mkt, pfl, rest, p', i, hMs, hi, hP, hStatus, hCap, hZero, fun le => ?_⟩
  have eq : ∀ (m : Market) (l : Leg), resolvedPayoutNat m l =
      if m.resolvedDen.toNat = 0 then 0 else l.posPnl.toNat * m.resolvedNum.toNat / m.resolvedDen.toNat := by
    intro m l
    have : m.resolvedDen = 0 ↔ m.resolvedDen.toNat = 0 :=
      ⟨fun h => h ▸ rfl, fun h => UInt64.toNat_inj.mp h⟩
    simp only [resolvedPayoutNat, this]
  simp only [eq]
  exact floor_share _ _ _ le

/-- Compiled, two instructions. Resolution writes the ratio `min pool total / total`, where `pool` is
    the profit that losses have funded and `total` all pending profit. A claim on a market that still
    carries that ratio pays `profit * min pool total / total`, rounded down, never more than the profit. -/
theorem claim_after_resolution
    (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (S : LocalTxSetup c ms sg ix pid) (live : Live c ms) (pos : 0 < ix.size)
    (op : byteArrayRead ix 0 = IxOp.resolveMarket) (ok : coreOk c pid ms sg ix = true)
    (c₂ : Chain) (ms₂ : List TxAccMeta) (sg₂ : List Pubkey) (ix₂ : ByteArray)
    (S₂ : LocalTxSetup c₂ ms₂ sg₂ ix₂ pid) (live₂ : Live c₂ ms₂) (pos₂ : 0 < ix₂.size)
    (op₂ : byteArrayRead ix₂ 0 = IxOp.claimResolved) (ok₂ : coreOk c₂ pid ms₂ sg₂ ix₂ = true)
    (mktKey : Pubkey) (resolved : ms[1]?.map TxAccMeta.key = some mktKey)
    (claimed : ms₂[1]?.map TxAccMeta.key = some mktKey)
    (sameRatio : ∀ m', (runCore c pid ms sg ix).accts mktKey = some m' →
      (Market.readBytes (c₂.acctOrEmpty mktKey).data).resolvedNum = (Market.readBytes m'.data).resolvedNum ∧
      (Market.readBytes (c₂.acctOrEmpty mktKey).data).resolvedDen = (Market.readBytes m'.data).resolvedDen) :
    ∃ dex mkt rest dex₂ mkt₂ pfl rest₂ p' i,
      ms = dex :: mkt :: rest ∧ ms₂ = dex₂ :: mkt₂ :: pfl :: rest₂ ∧ mkt.key = mktKey ∧ mkt₂.key = mktKey ∧ i < MAX_LEGS.toNat ∧
      (runCore c₂ pid ms₂ sg₂ ix₂).accts pfl.key = some p' ∧
      let pool := (Market.readBytes (c.acctOrEmpty mkt.key).data).realizedPool.toNat
      let total := (Market.readBytes (c.acctOrEmpty mkt.key).data).totalPosPnl.toNat
      let profit := (legAt (c₂.acctOrEmpty pfl.key).data i).posPnl.toNat
      let paid := if total = 0 then 0 else profit * Nat.min pool total / total
      (PortfolioHeader.readBytes p'.data).capital.toNat =
        (PortfolioHeader.readBytes (c₂.acctOrEmpty pfl.key).data).capital.toNat + paid ∧
      paid ≤ profit ∧ (paid < profit ↔ 0 < profit ∧ (total = 0 ∨ pool < total)) := by
  obtain ⟨dex, mkt, rest, _, m', hMs, -, -, -, -, -, -, -, -, hM, -, hNum, hDen, -⟩ :=
    resolveMarketTransitions_proved.2 c pid ms sg ix S live pos op ok
  obtain ⟨dex₂, mkt₂, pfl, rest₂, p', i, hMs₂, hi, hP, -, hCap, -, -⟩ :=
    claim_credits_the_funded_share c₂ pid ms₂ sg₂ ix₂ S₂ live₂ pos₂ op₂ ok₂
  have e₁ : mkt.key = mktKey := by simpa [hMs] using resolved
  have e₂ : mkt₂.key = mktKey := by simpa [hMs₂] using claimed
  obtain ⟨eNum, eDen⟩ := sameRatio m' (e₁ ▸ hM)
  rw [← e₂] at eNum eDen
  refine ⟨dex, mkt, rest, dex₂, mkt₂, pfl, rest₂, p', i, hMs, hMs₂, e₁, e₂, hi, hP, ?_⟩
  intro pool total profit paid
  have hn : (Market.readBytes (c₂.acctOrEmpty mkt₂.key).data).resolvedNum.toNat = Nat.min pool total := by
    have least : ∀ a b : UInt64, (min a b).toNat = Nat.min a.toNat b.toNat := by
      intro a b
      change (if a ≤ b then a else b).toNat = min a.toNat b.toNat
      split <;> rename_i h <;> rw [UInt64.le_iff_toNat_le] at h <;> omega
    rw [eNum, hNum]
    exact least _ _
  have hd : (Market.readBytes (c₂.acctOrEmpty mkt₂.key).data).resolvedDen.toNat = total := by rw [eDen, hDen]
  have hPaid : resolvedPayoutNat (Market.readBytes (c₂.acctOrEmpty mkt₂.key).data)
      (legAt (c₂.acctOrEmpty pfl.key).data i) = paid := by
    have : (Market.readBytes (c₂.acctOrEmpty mkt₂.key).data).resolvedDen = 0 ↔ total = 0 :=
      ⟨fun h => by rw [← hd, h]; rfl, fun h => UInt64.toNat_inj.mp (hd.trans h)⟩
    simp only [resolvedPayoutNat, this, hn, hd, paid, profit]
  have share := floor_share profit (Nat.min pool total) total (Nat.min_le_right _ _)
  have below : Nat.min pool total < total ↔ pool < total := by
    change min pool total < total ↔ pool < total; omega
  refine ⟨hPaid ▸ hCap, share.1, share.2.trans ?_⟩
  rw [below]

/-- A resolved market with ratio 3/5, the ratio that resolving upstream's test market writes. -/
def threeFifthsMarket : ChainAcct :=
  ⟨Abi.wdMktKey, Abi.wdPid, 1, Abi.wdBytes 464
    [(0, 0x4D), (1, 0x4B), (2, 0x54), (3, 0x50), (4, STATUS_RESOLVED), (8, 7), (16, 10), (80, 100),
     (176, 10), (192, 10), (224, 1), (272, 3), (280, 5), (288, 1)], false⟩

open Percolator.Core.Abi Percolator.Verify.PromiseCoreCranksFwd Percolator.Verify.PromiseCoreWindDownCranksFwd
  Percolator.Verify.PromiseCoreWindDownOpsFwd LeanSVM.Verify.ExitViewAuto LeanSVM.Verify.CheckedDispatch in
/-- All hypotheses of `claim_after_resolution` hold together: upstream's test market is resolved with
    ratio 3/5 and a claim on the same market under that ratio succeeds (a profit of 4 gets 2). -/
theorem resolution_then_claim_satisfiable :
    ∃ (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
      (c₂ : Chain) (ms₂ : List TxAccMeta) (sg₂ : List Pubkey) (ix₂ : ByteArray) (mktKey : Pubkey),
      LocalTxSetup c ms sg ix pid ∧ Live c ms ∧ 0 < ix.size ∧ byteArrayRead ix 0 = IxOp.resolveMarket ∧
      coreOk c pid ms sg ix = true ∧
      LocalTxSetup c₂ ms₂ sg₂ ix₂ pid ∧ Live c₂ ms₂ ∧ 0 < ix₂.size ∧
      byteArrayRead ix₂ 0 = IxOp.claimResolved ∧ coreOk c₂ pid ms₂ sg₂ ix₂ = true ∧
      ms[1]?.map TxAccMeta.key = some mktKey ∧ ms₂[1]?.map TxAccMeta.key = some mktKey ∧
      (∀ m', (runCore c pid ms sg ix).accts mktKey = some m' →
        (Market.readBytes (c₂.acctOrEmpty mktKey).data).resolvedNum = (Market.readBytes m'.data).resolvedNum ∧
        (Market.readBytes (c₂.acctOrEmpty mktKey).data).resolvedDen = (Market.readBytes m'.data).resolvedDen) := by
  have ok_of : ∀ (c : Chain) (ms : List TxAccMeta) (ix : ByteArray) t,
      Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms [] ix wdPid) = .ok () t →
      coreOk c wdPid ms [] ix = true := by
    intro c ms ix t h
    unfold coreOk Contract.succeeded
    rw [h]
  have S : LocalTxSetup (wdResolveChain STATUS_WINDDOWN 0) (Percolator.Verify.PromiseCoreWindDownOpsFwd.resolveMetas wdDexKey wdMktKey) []
      (opIx IxOp.resolveMarket) wdPid := ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩
  have live : Live (wdResolveChain STATUS_WINDDOWN 0) (Percolator.Verify.PromiseCoreWindDownOpsFwd.resolveMetas wdDexKey wdMktKey) := by
    intro k _ a ha
    unfold wdResolveChain WitnessAuto.mkChain at ha
    simp only [List.find?_cons, List.find?_nil] at ha
    split at ha
    · cases ha
      decide
    · split at ha
      · cases ha
        decide
      · cases ha
  have funded : Funded (wdResolveChain STATUS_WINDDOWN 0) (Percolator.Verify.PromiseCoreWindDownOpsFwd.resolveMetas wdDexKey wdMktKey) := by
    unfold Funded
    decide +kernel
  have facts : (wdResolveMkt STATUS_WINDDOWN 0).data.size = Market.size.toNat ∧
      byteArrayReadU32 (wdResolveMkt STATUS_WINDDOWN 0).data 0 = MAGIC_MARKET ∧
      (Market.readBytes (wdResolveMkt STATUS_WINDDOWN 0).data).dex = wdDexKey ∧
      (Market.readBytes (wdResolveMkt STATUS_WINDDOWN 0).data).status = STATUS_WINDDOWN ∧
      (Market.readBytes (wdResolveMkt STATUS_WINDDOWN 0).data).oiLong = 0 ∧
      (Market.readBytes (wdResolveMkt STATUS_WINDDOWN 0).data).oiShort = 0 ∧
      (Market.readBytes (wdResolveMkt STATUS_WINDDOWN 0).data).rawBasisLong = 0 ∧
      (Market.readBytes (wdResolveMkt STATUS_WINDDOWN 0).data).rawBasisShort = 0 ∧
      (Market.readBytes (wdResolveMkt STATUS_WINDDOWN 0).data).activeLegs = 0 ∧
      (Market.readBytes (wdResolveMkt STATUS_WINDDOWN 0).data).totalPosPnl ≠ 0 := by
    decide +kernel
  obtain ⟨sM, gM, lk, wd, z1, z2, z3, z4, z5, pnl⟩ := facts
  obtain ⟨t, m', step, hm', hRead⟩ := op16_resolveMarket_constructive (P := witPolicy) S funded
    ⟨by decide, rfl⟩ rfl rfl (by decide +kernel) (by decide +kernel) rfl rfl sM gM lk wd z1 z2 z3 z4 z5 pnl
  have run : Percolator.Core.dispatch ACC_MEM_LO (serializeTx (wdResolveChain STATUS_WINDDOWN 0)
      (Percolator.Verify.PromiseCoreWindDownOpsFwd.resolveMetas wdDexKey wdMktKey) []
      (opIx IxOp.resolveMarket) wdPid) = .ok () t := step.run
  have S₂ : LocalTxSetup (wdCrankChain threeFifthsMarket (wdCrankPfl 0 0 4))
      (Percolator.Verify.PromiseCoreCranksFwd.crankMetas wdDexKey wdMktKey wdPflKey) [] (opIx IxOp.claimResolved) wdPid :=
    ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩
  have live₂ : Live (wdCrankChain threeFifthsMarket (wdCrankPfl 0 0 4))
      (Percolator.Verify.PromiseCoreCranksFwd.crankMetas wdDexKey wdMktKey wdPflKey) := by
    intro k _ a ha
    unfold wdCrankChain WitnessAuto.mkChain at ha
    simp only [List.find?_cons, List.find?_nil] at ha
    split at ha
    · cases ha
      decide
    · split at ha
      · cases ha
        decide
      · split at ha
        · cases ha
          decide
        · cases ha
  have wire : CrankWire (wdCrankChain threeFifthsMarket (wdCrankPfl 0 0 4)) wdPid wdDexKey wdMktKey wdPflKey 0 :=
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide, by decide +kernel, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  have funded₂ : Funded (wdCrankChain threeFifthsMarket (wdCrankPfl 0 0 4))
      (Percolator.Verify.PromiseCoreCranksFwd.crankMetas wdDexKey wdMktKey wdPflKey) := by
    unfold Funded
    decide +kernel
  have signed : witPolicy.Signed [] := fun _ _ => ⟨trivial, id⟩
  obtain ⟨t₂, _, step₂, -, -⟩ := op17_claimResolved_constructive (P := witPolicy) S₂ funded₂ signed
    ⟨by decide, rfl⟩ wire (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  have exec : runCore (wdResolveChain STATUS_WINDDOWN 0) wdPid (Percolator.Verify.PromiseCoreWindDownOpsFwd.resolveMetas wdDexKey wdMktKey) []
      (opIx IxOp.resolveMarket) =
      commitTx (wdResolveChain STATUS_WINDDOWN 0) (Percolator.Verify.PromiseCoreWindDownOpsFwd.resolveMetas wdDexKey wdMktKey) [] t := by
    simp [runCore, executeChainTxn, run]
  refine ⟨_, wdPid, _, [], _, _, _, [], _, wdMktKey, S, live, by decide, rfl, ok_of _ _ _ _ run,
    S₂, live₂, by decide, rfl, ok_of _ _ _ _ step₂.run, rfl, rfl, fun after h => ?_⟩
  rw [exec, hm'] at h
  cases h
  rw [hRead]
  exact ⟨by decide +kernel, by decide +kernel⟩

/-! ## Healthy positions and stale prices -/

theorem foldl_id (f : Nat → Nat → Nat) : ∀ (l : List Nat) (a : Nat),
    (∀ b k, k ∈ l → f b k = b) → l.foldl f a = a
  | [], _, _ => rfl
  | k :: l, a, h => by
    rw [List.foldl_cons, h a k (.head _)]
    exact foldl_id f l a fun b j hj => h b j (.tail _ hj)

/-- Compiled, either mode. A portfolio whose only position is slot `i` cannot be liquidated while free
    balance + locked margin + pending profit cover the price loss plus the maintenance margin. -/
theorem healthy_single_position_is_refused (c : Chain) (pid : Pubkey)
    (dex mkt pfl liqTok mint vault tok : TxAccMeta) (rest : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (i : Nat)
    (bounds : AgaveTxBounds c (dex :: mkt :: pfl :: liqTok :: mint :: vault :: tok :: rest) sg ix)
    (pos : 0 < ix.size) (op : byteArrayRead ix 0 = IxOp.liquidate)
    (only : ∀ j < MAX_LEGS.toNat, j ≠ i → (legAt (c.acctOrEmpty pfl.key).data j).active = 0)
    (minMm : 0 < (Market.readBytes (c.acctOrEmpty mkt.key).data).minMm.toNat)
    (healthy :
      let m0 := Market.readBytes (c.acctOrEmpty mkt.key).data
      let p0 := PortfolioHeader.readBytes (c.acctOrEmpty pfl.key).data
      let l0 := legAt (c.acctOrEmpty pfl.key).data i
      liqLegMmNat m0 l0.side l0.rawBasis +
          (if liqKSide m0 l0 < l0.entryK then Nat.min (liqRawLossNat m0 l0) (2 ^ 64 - 1) else 0) ≤
        p0.capital.toNat + l0.lockedMm.toNat + l0.posPnl.toNat) :
    coreOk c pid (dex :: mkt :: pfl :: liqTok :: mint :: vault :: tok :: rest) sg ix = false ∧
    (runCore c pid (dex :: mkt :: pfl :: liqTok :: mint :: vault :: tok :: rest) sg ix).accts = c.accts := by
  refine liquidateRejectsHealthyOrStale_proved c pid dex mkt pfl liqTok mint vault tok rest sg ix bounds pos op
    (Or.inr (Or.inr ?_))
  intro j hj p0Data l0 loss hActive _ hSide hRaw
  obtain rfl : j = i := Classical.byContradiction fun ne => hActive (only j hj ne)
  have mm : liqLegMmNat (Market.readBytes (c.acctOrEmpty mkt.key).data) l0.side l0.rawBasis +
      loss ≤ (PortfolioHeader.readBytes (c.acctOrEmpty pfl.key).data).capital.toNat + l0.lockedMm.toNat +
        l0.posPnl.toNat := healthy
  have positive : 0 < liqLegMmNat (Market.readBytes (c.acctOrEmpty mkt.key).data) l0.side l0.rawBasis := by
    refine Nat.lt_of_lt_of_le minMm ?_
    unfold liqLegMmNat
    rw [ite_eq_left ⟨hSide, UInt64.lt_iff_toNat_lt.mp hRaw⟩]
    exact Nat.le_max_right _ _
  have eq : liqSettledEquityMinNat (Market.readBytes (c.acctOrEmpty mkt.key).data)
      (PortfolioHeader.readBytes (c.acctOrEmpty pfl.key).data) l0 =
      (PortfolioHeader.readBytes (c.acctOrEmpty pfl.key).data).capital.toNat + l0.lockedMm.toNat +
        l0.posPnl.toNat - loss := by
    unfold liqSettledEquityMinNat
    dsimp only [loss]
    split <;> rfl
  have noMm : liqOtherMmSumNat p0Data j = 0 := foldl_id _ _ 0 fun b k hk => by
    by_cases h : k = j
    · simp [h]
    · simp [h, p0Data, only k (List.mem_range.mp hk) h]
  have noLock : liqOtherLockSumNat p0Data j = 0 := foldl_id _ _ 0 fun b k hk => by
    by_cases h : k = j
    · simp [h]
    · simp [h, p0Data, only k (List.mem_range.mp hk) h]
  have noCredit : liqOtherCredPnlSumNat c p0Data j = 0 := foldl_id _ _ 0 fun b k hk => by
    by_cases h : k = j
    · simp [h]
    · simp [h, p0Data, only k (List.mem_range.mp hk) h]
  refine ⟨Nat.le_trans (Nat.le_add_left _ _) mm, Or.inl ?_⟩
  unfold liqNearBankrupt
  rw [noMm, noLock, noCredit, eq]
  omega

set_option maxRecDepth 8000 in
/-- The hypotheses of `healthy_single_position_is_refused` hold together, on upstream's healthy test chain
    (which does not carry R1's market values). -/
theorem single_position_hypotheses_satisfiable :
    ∃ (c : Chain) (dex mkt pfl liqTok mint vault tok : TxAccMeta) (rest : List TxAccMeta)
      (sg : List Pubkey) (ix : ByteArray) (i : Nat),
      AgaveTxBounds c (dex :: mkt :: pfl :: liqTok :: mint :: vault :: tok :: rest) sg ix ∧
      0 < ix.size ∧ byteArrayRead ix 0 = IxOp.liquidate ∧
      (∀ j < MAX_LEGS.toNat, j ≠ i → (legAt (c.acctOrEmpty pfl.key).data j).active = 0) ∧
      0 < (Market.readBytes (c.acctOrEmpty mkt.key).data).minMm.toNat ∧
      (let m0 := Market.readBytes (c.acctOrEmpty mkt.key).data
       let p0 := PortfolioHeader.readBytes (c.acctOrEmpty pfl.key).data
       let l0 := legAt (c.acctOrEmpty pfl.key).data i
       liqLegMmNat m0 l0.side l0.rawBasis +
           (if liqKSide m0 l0 < l0.entryK then Nat.min (liqRawLossNat m0 l0) (2 ^ 64 - 1) else 0) ≤
         p0.capital.toNat + l0.lockedMm.toNat + l0.posPnl.toNat) := by
  refine ⟨liqHlthChain, _, _, _, _, _, _, _, _, [liqTakOwnK], liquidateIx 1 0, 0,
    liqHlth_setup.slots.hB, by decide, rfl, ?_, ?_, ?_⟩
  · change ∀ j < 8, j ≠ 0 → (legAt liqHlthPflAcct.data j).active = 0
    decide +kernel
  · change 0 < (Market.readBytes mkLiq1MktAcct.data).minMm.toNat
    decide +kernel
  · change liqLegMmNat (Market.readBytes mkLiq1MktAcct.data) (legAt liqHlthPflAcct.data 0).side
        (legAt liqHlthPflAcct.data 0).rawBasis +
      (if liqKSide (Market.readBytes mkLiq1MktAcct.data) (legAt liqHlthPflAcct.data 0) <
          (legAt liqHlthPflAcct.data 0).entryK then
        Nat.min (liqRawLossNat (Market.readBytes mkLiq1MktAcct.data) (legAt liqHlthPflAcct.data 0)) (2 ^ 64 - 1)
       else 0) ≤
      (PortfolioHeader.readBytes liqHlthPflAcct.data).capital.toNat +
        (legAt liqHlthPflAcct.data 0).lockedMm.toNat + (legAt liqHlthPflAcct.data 0).posPnl.toNat
    decide +kernel

/-- The maintenance margin of Generation 3 (release R1), for a side that was never cut by ADL:
    16.67 % of the value at Core's price, rounded up, at least 0.01 USDC. -/
theorem maintenance_margin_R1 (m : Market) (side : UInt8) (rawB : UInt64)
    (mmBps : m.mmBps = Policy.MARKET_MM_BPS) (minMm : m.minMm = Policy.MARKET_MIN_MM)
    (open_ : side ≠ SIDE_FLAT) (some_ : 0 < rawB.toNat)
    (raw : 0 < (if side = SIDE_LONG then m.rawBasisLong.toNat else m.rawBasisShort.toNat))
    (uncut : (if side = SIDE_LONG then m.rawBasisLong.toNat else m.rawBasisShort.toNat) ≤
      (if side = SIDE_LONG then m.oiLong.toNat else m.oiShort.toNat)) :
    liqLegMmNat m side rawB =
      Nat.max (ceilDiv (ceilDiv (rawB.toNat * m.markPrice.toNat) 1000000 * 1667) 10000) 10000 := by
  have eff : liqEffQtyCeilNat m side rawB = rawB.toNat := by
    simp only [liqEffQtyCeilNat]
    rw [ite_eq_right (Nat.ne_of_gt raw), ite_eq_left uncut]
  have scale : POS_SCALE.toNat = 1000000 := rfl
  have bps : BPS_DEN.toNat = 10000 := rfl
  have a : Policy.MARKET_MM_BPS.toNat = 1667 := rfl
  have b : Policy.MARKET_MIN_MM.toNat = 10000 := rfl
  simp only [liqLegMmNat, eff, mmBps, minMm, scale, bps, a, b]
  rw [ite_eq_right (Nat.ne_of_gt some_), ite_eq_left (Or.inr uncut), ite_eq_left ⟨open_, some_⟩, Nat.add_zero]
  change max (max _ 10000) 10000 = max _ 10000
  omega

/-- Compiled, either mode. Liquidate is refused when Core's price is more than 9,000 slots old. -/
theorem stale_price_is_refused (c : Chain) (pid : Pubkey)
    (dex mkt pfl liqTok mint vault tok : TxAccMeta) (rest : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray)
    (bounds : AgaveTxBounds c (dex :: mkt :: pfl :: liqTok :: mint :: vault :: tok :: rest) sg ix)
    (pos : 0 < ix.size) (op : byteArrayRead ix 0 = IxOp.liquidate)
    (maxAge : (Market.readBytes (c.acctOrEmpty mkt.key).data).maxStaleness = Policy.MARKET_MAX_STALENESS_SLOTS)
    (old : (Market.readBytes (c.acctOrEmpty mkt.key).data).lastOracleSlot.toNat + 9000 < c.slot.toNat) :
    coreOk c pid (dex :: mkt :: pfl :: liqTok :: mint :: vault :: tok :: rest) sg ix = false ∧
    (runCore c pid (dex :: mkt :: pfl :: liqTok :: mint :: vault :: tok :: rest) sg ix).accts = c.accts := by
  refine liquidateRejectsHealthyOrStale_proved c pid dex mkt pfl liqTok mint vault tok rest sg ix bounds pos op
    (Or.inl fun fresh => ?_)
  have age : Policy.MARKET_MAX_STALENESS_SLOTS.toNat = 9000 := rfl
  unfold mktOracleFresh at fresh
  rw [maxAge, age] at fresh
  omega

end PerpUpG0003.Trader
