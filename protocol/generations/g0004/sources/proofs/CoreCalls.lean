-- SPDX-License-Identifier: Apache-2.0
-- SPDX-FileCopyrightText: 2026 The PerpUp Authors
import Percolator.Core.Proofs.PayIn
import Percolator.Core.Proofs.PotPayout
import Percolator.Core.Proofs.WithdrawCollateral

/-!
Six statements of upstream about accepted calls of Core's program, which the reading of the pool's share statements relies
on (README, "What is assumed"). Each is written out here and proved by upstream's theorem of the same name, so a theorem
that is gone, or one that says less, stops the build. What is taken from a pot and what a pot or portfolio holds afterwards
is spelled out, not read from upstream's definitions. Nothing here says that the Wrapper makes such calls.
-/
set_option autoImplicit false

namespace PerpUpG0004.CoreCalls
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.Payment

/-- What an accepted payout takes: the amount in the data, and for the reward pot 0 there means all that it holds. -/
def taken : (pot : PotPayout.Pot) → PotPayout.Call pot → UInt64
  | .reward, d => if byteArrayReadU64 d.ix 1 = 0 then d.mkt.before.rewardAccrued else byteArrayReadU64 d.ix 1
  | .insurance, d => byteArrayReadU64 d.ix 1
  | .buffer, d => byteArrayReadU64 d.ix 1

theorem onlyThisPotPays (pot : PotPayout.Pot) (d : PotPayout.Call pot) (ok : d.ok) :
    d.mkt.after = (match pot, taken pot d with
      | .insurance, a => { d.mkt.before with insurance := d.mkt.before.insurance - a }
      | .buffer, a => { d.mkt.before with buffer := d.mkt.before.buffer - a }
      | .reward, a => { d.mkt.before with rewardAccrued := d.mkt.before.rewardAccrued - a }) ∧
    d.mkt.OnlyDataChanges ∧ IsRecord d.mkt.new d.pid Rec.Market.size Rec.Market.marker := by
  cases pot <;> exact PotPayout.onlyThisPotPays _ d ok

theorem potPayoutChangesNothingElse (pot : PotPayout.Pot) (d : PotPayout.Call pot) (ok : d.ok) :
    d.OnlyChanges [d.mkt.key, d.dest.key, d.vault.key] ∧
    PaysOut d.calls d.vault.key d.mint.key d.dest.key (taken pot d) d.dex.before.decimals := by
  cases pot <;> exact PotPayout.nothingElseChanges _ d ok

theorem goalGetsIt (kind : PayIn.Goal) (d : PayIn.Call kind) (ok : d.ok) :
    (match kind with
      | .portfolio => Rec.Portfolio.readBytes d.goal.new.data =
          { Rec.Portfolio.readBytes d.goal.old.data with
            capital := (Rec.Portfolio.readBytes d.goal.old.data).capital + byteArrayReadU64 d.ix 1 }
      | .insurance => Rec.Market.readBytes d.goal.new.data =
          { Rec.Market.readBytes d.goal.old.data with
            insurance := (Rec.Market.readBytes d.goal.old.data).insurance + byteArrayReadU64 d.ix 1 }
      | .buffer => Rec.Market.readBytes d.goal.new.data =
          { Rec.Market.readBytes d.goal.old.data with
            buffer := (Rec.Market.readBytes d.goal.old.data).buffer + byteArrayReadU64 d.ix 1 }) ∧
    d.goal.OnlyDataChanges ∧ kind.Takes d.goal.new d.pid d.dex.key ∧
    (kind = .portfolio → ∀ j < MAX_LEGS.toNat, positionIn d.goal.new.data j = positionIn d.goal.old.data j) := by
  cases kind <;> exact PayIn.goalGetsIt _ d ok

theorem payInChangesNothingElse (kind : PayIn.Goal) (d : PayIn.Call kind) (ok : d.ok) :
    d.OnlyChanges [d.goal.key, d.source.key, d.vault.key] ∧
    PaysIn d.calls d.source.key d.mint.key d.vault.key d.payer.key (byteArrayReadU64 d.ix 1) d.dex.before.decimals :=
  PayIn.nothingElseChanges kind d ok

theorem yourFreeMoneyPays (d : Withdraw.Call) (ok : d.ok) :
    d.pfl.after = { d.pfl.before with capital := d.pfl.before.capital - byteArrayReadU64 d.ix 1 } ∧
    d.pfl.OnlyDataChanges ∧
    (∀ j < MAX_LEGS.toNat, positionIn d.pfl.new.data j = positionIn d.pfl.old.data j) ∧
    IsRecord d.pfl.new d.pid Rec.Portfolio.accountSize Rec.Portfolio.marker :=
  Percolator.Core.Proofs.Withdraw.yourFreeMoneyPays d ok

theorem withdrawalChangesNothingElse (d : Withdraw.Call) (ok : d.ok) :
    d.OnlyChanges [d.pfl.key, d.dest.key, d.vault.key] ∧
    PaysOut d.calls d.vault.key d.mint.key d.dest.key (byteArrayReadU64 d.ix 1) d.dex.before.decimals :=
  Percolator.Core.Proofs.Withdraw.nothingElseChanges d ok

end PerpUpG0004.CoreCalls
