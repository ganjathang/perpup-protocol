/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Paying into a running pool: the execution of a deposit request.
-/
import PerpUpG0003.LpRunning

namespace PerpUpG0003.LpRunning

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0003.LpHandlers
  PerpUpG0003.LpPool PerpUpG0003.LpFees PerpUpG0003.LpExits PerpUpG0003.Wrapper
open PerpUpG0003.LpReturn (Party back_runs asset_runs ended_ok ended_named record_ok record_named Owes owed_ok paid paid_or paid_holds
  Named named_kept named_above named_uses raise_ok asset_as)

/-! ### What a transfer out of an escrow leaves alone -/

/-- The signed transfer of the Token program keeps every account that the program which signs it owns, the Token program not
    being that program. -/
theorem transfer_keeps {token source dest pool args x : UInt64} {u : Unit} {s t : SvmState} {key : Pubkey}
    (h : transferSigned token source dest pool args s = .ok u t) (room : 512 ≤ s.stackSp.toNat) (top : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (arg : s.stackSp.toNat ≤ args.toNat ∧ args.toNat + 16 ≤ ACC_MEM_LO.toNat)
    (a1 : Account source) (a2 : Account (s.readU64 args)) (a3 : Account dest) (a4 : Account pool)
    (sh : Shields s key x) (ax : Account x) (own : readPubkey s (x + 40) = key) (tk : Account token)
    (other : readPubkey s (token + 8) ≠ key) (beside : ∀ y ∈ [source, s.readU64 args, dest, pool], Aside y x) : Kept x s t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have handler : t.cpiHandler = s.cpiHandler := (transfer_makes room top arg a1 a2 a3 a4).handler h
  steps [transferSigned, signerFor] at h
  obtain ⟨b, s0, al, h⟩ := h
  obtain ⟨e, sp, us⟩ := alloc_ok al (by decide) room
  have n : (512 : UInt64).toNat = 512 := rfl
  have args8 : (args + 8).toNat = args.toNat + 8 := plus (by simp; omega)
  rw [us.r64 (p := args) (by omega) (by omega), us.r64 (p := args + 8) (by omega) (by omega)] at h
  obtain ⟨_, _, m1, _, _, i1, _, _, m2, _, _, i2, _, _, m3, _, _, i3, _, _, m4, _, s8, i4, _, s9, hd, _, _, p1, _, _, p2, sg, _, ⟨_, _, p3, -, last⟩, rc, _, call, z, rfl⟩ := h
  obtain ⟨ask, use, listed, -⟩ := ready us sp e top m1 i1 m2 i2 m3 i3 m4 i4 hd p1 p2 p3 last ⟨a1, a2, a3, a4⟩ (seeds := sg)
  have x1 := ax.1; have x2 := ax.2; have t1 := tk.1; have t2 := tk.2
  have e40 : (x + 40).toNat = x.toNat + 40 := plus (by simp; omega)
  have e8 : (token + 8).toNat = token.toNat + 8 := plus (by simp; omega)
  have hu := (call_handler call).symm.trans handler
  refine (show Kept x s _ from ⟨fun a ha => use.mem a (by have := ha.1; omega), hu⟩).trans (call_shields call (sh.of hu) ?_ ?_ (listed.mono beside))
  · exact (use.key (by omega) (by omega)).trans own
  · rw [ask.1, use.key (p := token + 8) (by omega) (by omega)]
    exact other

/-- `payAsset` keeps the accounts of this program, whether it pays or not. -/
theorem asset_keeps {way escrow dest mint amount token pool owner request lot x : UInt64} {v : Unit} {s t : SvmState} {key : Pubkey}
    (h : payAsset way escrow dest mint amount s = .ok v t) (p : Party s way token pool owner request lot)
    (room : 528 ≤ s.stackSp.toNat) (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (a1 : Account escrow) (a2 : Account dest) (a3 : Account mint)
    (sh : Shields s key x) (ax : Account x) (own : readPubkey s (x + 40) = key) (tk : Account token)
    (other : readPubkey s (token + 8) ≠ key) (beside : ∀ y ∈ [escrow, mint, dest, pool], Aside y x) : Kept x s t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have handler : t.cpiHandler = s.cpiHandler := (asset_runs (amount := amount) p room top a1 a2 a3).1.handler h
  unfold payAsset at h
  obtain ⟨args, s0, al, h⟩ := bind_ok.mp h
  obtain ⟨_, s1, st1, h⟩ := bind_ok.mp h
  obtain ⟨_, s2, st2, h⟩ := bind_ok.mp h
  obtain rfl := store64_ok.mp st1
  obtain rfl := store64_ok.mp st2
  obtain ⟨us, sp, e, r1, r2⟩ := prepared (mint := mint) (amount := amount) al (by omega)
  have w := (p.keep us.ran).words
  obtain ⟨_, _, l1, h⟩ := bind_ok.mp h
  obtain ⟨rfl, rfl⟩ := load64_ok.mp l1
  obtain ⟨_, _, l2, h⟩ := bind_ok.mp h
  obtain ⟨rfl, rfl⟩ := load64_ok.mp l2
  rw [w.1, w.2.1] at h
  have x1 := ax.1; have x2 := ax.2; have t1 := tk.1; have t2 := tk.2
  have hu : ((s0.writeU64 (args + 0) mint).writeU64 (args + 8) amount).cpiHandler = s.cpiHandler := by
    have : s0.cpiHandler = s.cpiHandler := handler_ok al
    exact this
  have before : Kept x s ((s0.writeU64 (args + 0) mint).writeU64 (args + 8) amount) :=
    ⟨fun a ha => us.mem a (by have := ha.1; omega), hu⟩
  unfold payFromEscrow at h
  obtain ⟨_, _, l3, h⟩ := bind_ok.mp h
  obtain ⟨rfl, rfl⟩ := load64_ok.mp l3
  split at h
  · have e40 : (x + 40).toNat = x.toNat + 40 := plus (by simp; omega)
    have e8 : (token + 8).toNat = token.toNat + 8 := plus (by simp; omega)
    refine before.trans (transfer_keeps h (by rw [sp]; omega) (by rw [sp]; omega) (by rw [sp]; omega) a1 (by rw [r1]; exact a3) a2
      p.accounts.1 (sh.of hu) ax ?_ tk ?_ (by rw [r1]; exact beside))
    · exact (us.key (by omega) (by omega)).trans own
    · rw [us.key (p := token + 8) (by omega) (by omega)]; exact other
  · obtain ⟨-, rfl⟩ := pure_ok.mp h
    exact before

/-! ### The deposit, from the pool's values on -/

/-- The shares and their cost. `n` is the money of the request, `least` its minimum, `T` the total of shares, `E` the
    equity and `R` the pending profit. -/
structure Amounts (n least T E R minted cost : UInt64) : Prop where
  /-- `minted` is what `depositShares` computes: `floor(n T / (E + R))`, and it is not zero. -/
  computed : minted.toNat = LpModel.mintedAt n.toNat least.toNat T.toNat E.toNat R.toNat ∧ minted ≠ 0
  /-- Never fewer shares than the request's minimum. -/
  least : least ≤ minted
  /-- The conditions of the formula: there are shares, the new total and `E + R` fit 64 bits, and the pending profit is at
      most a twentieth of `E + R`. -/
  whole : 0 < T.toNat ∧ T.toNat + minted.toNat < 2 ^ 64 ∧ E.toNat + R.toNat < 2 ^ 64 ∧ 20 * R.toNat ≤ E.toNat + R.toNat
  /-- `cost` is `ceil(minted (E + R) / T)`: more than nothing, never more than the money of the request. -/
  charged : cost.toNat = LpModel.costOf minted.toNat (E.toNat + R.toNat) T.toNat ∧ 0 < cost.toNat ∧ cost.toNat ≤ n.toNat
  /-- Rounding goes against the depositor, twice: the shares are rounded down and their cost is rounded up. -/
  rounding : minted.toNat * (E.toNat + R.toNat) ≤ n.toNat * T.toNat ∧ minted.toNat * (E.toNat + R.toNat) ≤ cost.toNat * T.toNat
  /-- How far each rounding goes: less than one share, and less than one quote atom. -/
  close : n.toNat * T.toNat < (minted.toNat + 1) * (E.toNat + R.toNat) ∧
    cost.toNat * T.toNat < minted.toNat * (E.toNat + R.toNat) + T.toNat

/-- What the program's two functions give when the shares are not zero. -/
theorem deposit_amounts (n least T E R : UInt64) (zero : depositShares n least T E R ≠ 0) :
    Amounts n least T E R (depositShares n least T E R) (depositCost (depositShares n least T E R) (E + R) T) := by
  generalize hM : depositShares n least T E R = minted at zero ⊢
  have exact' : minted.toNat = LpModel.mintedAt n.toNat least.toNat T.toNat E.toNat R.toNat := by
    rw [← hM]; exact LpModel.deposit_exact ..
  have some' : minted.toNat ≠ 0 := fun z => zero (UInt64.toNat.inj z)
  have fits : E.toNat + R.toNat < 2 ^ 64 := by
    refine Nat.lt_of_not_le fun h => some' ?_
    rw [exact']; unfold LpModel.mintedAt; rw [ite_eq_left h]
  have sum : (E + R).toNat = E.toNat + R.toNat := by rw [UInt64.toNat_add, Nat.mod_eq_of_lt fits]
  have formula : minted = mintedShares n least T (E + R) R := by
    rw [← hM]; unfold depositShares
    have no : ¬ E + R < E := by rw [UInt64.lt_iff_toNat_lt, sum]; omega
    simp only [no, ite_false]
  have nat : minted.toNat = LpModel.minted n.toNat least.toNat T.toNat (E.toNat + R.toNat) R.toNat := by
    rw [formula, LpModel.minted_exact, sum]
  have z' : LpModel.minted n.toNat least.toNat T.toNat (E.toNat + R.toNat) R.toNat ≠ 0 := nat ▸ some'
  have bounds := LpModel.minted_bounds z'
  have costs := LpModel.cost_bounds z'
  rw [← nat] at bounds costs
  have charged : (depositCost minted (E + R) T).toNat = LpModel.costOf minted.toNat (E.toNat + R.toNat) T.toNat := by
    have q := LpModel.cost_exact n least T (E + R) R (formula ▸ zero)
    rw [← formula, sum] at q
    exact q
  have floor : minted.toNat = n.toNat * T.toNat / (E.toNat + R.toNat) := by
    have z := z'; rw [nat]; unfold LpModel.minted at z ⊢
    split at z
    · exact absurd rfl z
    · rename_i no; rw [ite_eq_right no]
  have pos : 0 < E.toNat + R.toNat := bounds.2.1
  have short : n.toNat * T.toNat < (minted.toNat + 1) * (E.toNat + R.toNat) := by
    rw [floor, Nat.mul_comm (_ + 1)]; exact Nat.lt_mul_div_succ _ pos
  have over : (depositCost minted (E + R) T).toNat * T.toNat < minted.toNat * (E.toNat + R.toNat) + T.toNat := by
    have t := bounds.1
    rw [charged]; unfold LpModel.costOf
    have d := Nat.div_mul_le_self (minted.toNat * (E.toNat + R.toNat) + T.toNat - 1) T.toNat
    omega
  rw [← charged] at costs
  exact ⟨⟨exact', zero⟩, UInt64.le_iff_toNat_le.mpr bounds.2.2.2.2.1, ⟨bounds.1, bounds.2.2.2.1, fits, bounds.2.2.1⟩,
    ⟨charged, costs.2.1, costs.1⟩, ⟨bounds.2.2.2.2.2, costs.2.2⟩, ⟨short, over⟩⟩

/-- The three comparisons that the program makes after its calls (1447), in its own 64-bit arithmetic. `m` is the state in
    which it orders the move, `c` the state that the move left, `u` the state that the mint left. `held`, `free` and
    `ordinary` are the escrow's balance, the capital and the share supply as the program had them before. -/
def Compared (s : SvmState) (way arr dest cost minted owedQ owedS held free ordinary : UInt64) : Prop :=
  ∃ m c u : SvmState, recordEnd way owedQ owedS s = .ok () m ∧
    moveCollateral (arr + 8) (s.readU64 (arr + 8 * 18)) 6 cost m = .ok () c ∧
    changeShares (arr + 8) dest 7 minted c = .ok () u ∧
    held - c.readU64 (s.readU64 (arr + 8 * 18) + 88 + tokenAmount) = cost ∧
    c.readU64 (s.readU64 (arr + 8 * 4) + 88 + Pfl.capital) - free = cost ∧
    u.readU64 (s.readU64 (arr + 8 * 2) + 88 + mintSupply) - ordinary = minted

/-! ### Whose the two destinations are at their orders -/

/-- A payment of nothing is no call; `Q` holds of the memory in which the order of any other is given. -/
def restTo (c : Transfer) (Q : (UInt64 → UInt8) → Prop) : List Calls := if c.amount = 0 then [] else [fun m i => Asks c m i ∧ Q m]

/-- Every byte of the account at `x` is in `t` as in `s`. -/
def Same (x : UInt64) (s t : SvmState) : Prop := ∀ a : UInt64, x.toNat ≤ a.toNat → a.toNat < x.toNat + extent → t.mem a = s.mem a

theorem Same.trans {x : UInt64} {s t u : SvmState} (a : Same x s t) (b : Same x t u) : Same x s u :=
  fun y l h => (b y l h).trans (a y l h)

theorem Same.owner {x : UInt64} {s t : SvmState} (h : Same x s t) (ax : Account x) :
    readPubkey t (x + 88 + Tok.owner) = readPubkey s (x + 88 + Tok.owner) := by
  have big := ax.2
  have xe : extent = 10328 := rfl
  have e88 : (x + 88).toNat = x.toNat + 88 := plus (by simp; omega)
  have e : (x + 88 + Tok.owner).toNat = x.toNat + 120 := by rw [plus (by rw [e88]; change x.toNat + 88 + 32 < 2 ^ 64; omega), e88]; rfl
  exact key_same (by omega) fun a l u => h a (by omega) (by omega)

theorem same64 {s : SvmState} {x b o v : UInt64} (ab : Account b) (d : LpFees.Apart x b) (l : o.toNat ≤ 4096) :
    Same x s (s.writeU64 (b + 88 + o) v) := by
  intro a low high
  have f := field_high (o := o) ab l
  have b2 := ab.2
  have e88 : (b + 88).toNat = b.toNat + 88 := plus (by simp; omega)
  have e : (b + 88 + o).toNat = b.toNat + 88 + o.toNat := by rw [plus (by omega), e88]
  refine (wrote64 s (p := b + 88 + o) (by omega)).mem a ?_
  simp only [LpFees.Apart, extent] at d high; omega

theorem same8 {s : SvmState} {x b o : UInt64} {v : UInt8} (ab : Account b) (d : LpFees.Apart x b) (l : o.toNat ≤ 4096) :
    Same x s (s.writeU8 (b + 88 + o) v) := by
  intro a low high
  have b2 := ab.2
  have e88 : (b + 88).toNat = b.toNat + 88 := plus (by simp; omega)
  have e : (b + 88 + o).toNat = b.toNat + 88 + o.toNat := by rw [plus (by omega), e88]
  refine (wrote8 s (p := b + 88 + o) (v := v)).mem a ?_
  simp only [LpFees.Apart, extent] at d high; omega

/-- Ending a request writes the pool and the request and no other account. -/
theorem record_same {way q h token pool owner request lot x : UInt64} {u : Unit} {s t : SvmState} (e : recordEnd way q h s = .ok u t)
    (p : Party s way token pool owner request lot) (dp : LpFees.Apart x pool) (dr : LpFees.Apart x request) : Same x s t := by
  have ap := p.accounts.1; have ar := p.accounts.2.2.1
  unfold recordEnd at e
  obtain ⟨_, _, a1, e1⟩ := bind_ok.mp e
  obtain ⟨rfl, k1⟩ := load64_ok.mp a1
  rw [k1] at e1
  obtain ⟨_, _, a2, e2⟩ := bind_ok.mp e1
  obtain ⟨rfl, k2⟩ := load64_ok.mp a2
  rw [k2, p.words.2.1, p.words.2.2.2.1] at e2
  obtain ⟨_, t1, r1, e3⟩ := bind_ok.mp e2
  obtain ⟨_, t2, r2, e4⟩ := bind_ok.mp e3
  obtain ⟨_, _, a3, e5⟩ := bind_ok.mp e4
  rw [reads a3] at e5
  obtain ⟨_, _, a4, e6⟩ := bind_ok.mp e5
  rw [reads a4] at e6
  have z1 : Same x s t1 := by rw [raise_ok r1]; exact same64 ap dp (by decide)
  have z2 : Same x s t2 := by rw [raise_ok r2]; exact z1.trans (same64 ap dp (by decide))
  have last : ∃ t3, Same x s t3 ∧ (if (q != 0 || h != 0) = true then do
      storeU8 (request + 88) Req.state stateCollectible.toUInt8
      storeU64 (request + 88) Req.owedQuote q
      storeU64 (request + 88) Req.owedShares h
      else pure () : SolanaM Unit) t3 = .ok u t := by
    dsimp only at e6
    split at e6
    · obtain ⟨_, t3, r3, e7⟩ := bind_ok.mp e6
      exact ⟨t3, by rw [(lower_ok r3).2]; exact z2.trans (same64 ap dp (by decide)), e7⟩
    · obtain ⟨_, t3, r3, e7⟩ := bind_ok.mp e6
      exact ⟨t3, by rw [(lower_ok r3).2]; exact z2.trans (same64 ap dp (by decide)), e7⟩
  obtain ⟨t3, z3, e⟩ := last
  split at e
  · steps [bind_ok] at e
    subst e
    exact ((z3.trans (same8 ar dr (by decide))).trans (same64 ar dr (by decide))).trans (same64 ar dr (by decide))
  · obtain ⟨-, rfl⟩ := pure_ok.mp e
    exact z3

/-- `KeepsOwner` is about the handler alone, which a run leaves as it is. -/
theorem keeps_eq {s t : SvmState} (h : t.cpiHandler = s.cpiHandler) : KeepsOwner t = KeepsOwner s := by
  funext c x
  unfold KeepsOwner
  rw [h]

/-- A call that was made keeps the token owner of `x`, if calls of its order do. -/
theorem called_owner {o : Order} {size : Nat} {s a b : SvmState} {x : UInt64} (k : KeepsOwner s (Placed o) x) (c : Called o size a b)
    (h : b.cpiHandler = s.cpiHandler) (top : a.stackSp.toNat < ACC_MEM_LO.toNat) (ax : Account x) (beside : Beside o x) :
    readPubkey b (x + 88 + Tok.owner) = readPubkey a (x + 88 + Tok.owner) := by
  obtain ⟨u, ix, infos, n, seeds, q, us, placed, listed, ran⟩ := c
  exact (k.owner ((call_handler ran).symm.trans h) placed ran ax (listed.mono fun y member => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp member
    exact beside b hb)).trans (us.name (o := Tok.owner) (near ax top).2 (by decide))

/-- The calls of an executed deposit: the money of the pool's part moves into the capital, the shares are minted, the rest
    is paid. `owedQ` and `owedS` are what the two destinations cannot take. At the mint order and at the payment order, the
    destination's token owner is what it is in `s`, if calls of the orders before it keep it (`KeepsOwner`). -/
theorem mint_runs {arr way vp held rest owedQ owedS cost minted dest : UInt64} {s : SvmState} {key : Pubkey} (i : Input s arr 21)
    (p : Party s way (s.readU64 (arr + 8 * 11)) (s.readU64 (arr + 8 * 1)) (s.readU64 (arr + 8 * 15)) (s.readU64 (arr + 8 * 14))
      (s.readU64 (arr + 8 * 20)))
    (above : way.toNat + 40 ≤ arr.toNat) (vlow : s.stackSp.toNat ≤ vp.toNat) (vhigh : vp.toNat + 64 ≤ way.toNat)
    (room : 1720 ≤ s.stackSp.toNat)
    (sh : Shields s key (s.readU64 (arr + 8 * 14))) (own : readPubkey s (s.readU64 (arr + 8 * 14) + 40) = key)
    (keys : AddressesKept s (fun x => x = s.readU64 (arr + 8 * 11) ∨ x = s.readU64 (arr + 8 * 12)))
    (token : readPubkey s (s.readU64 (arr + 8 * 11) + 8) = tokenProgram) (core : readPubkey s (s.readU64 (arr + 8 * 12) + 8) = coreProgram)
    (ids : key ≠ coreProgram ∧ key ≠ tokenProgram)
    (away : LpFees.Apart (s.readU64 (arr + 8 * 14)) (s.readU64 (arr + 8 * 1)))
    (hd : dest = if owedS = 0 then s.readU64 (arr + 8 * 17) else s.readU64 (arr + 8 * 19)) (dest_acc : Account dest)
    (restApart : rest - owedQ ≠ 0 → LpFees.Apart (s.readU64 (arr + 8 * 16)) (s.readU64 (arr + 8 * 1)) ∧
      LpFees.Apart (s.readU64 (arr + 8 * 16)) (s.readU64 (arr + 8 * 14)))
    (shareApart : owedS = 0 → LpFees.Apart (s.readU64 (arr + 8 * 17)) (s.readU64 (arr + 8 * 1)) ∧
      LpFees.Apart (s.readU64 (arr + 8 * 17)) (s.readU64 (arr + 8 * 14))) :
    let a := fun j : UInt64 => s.readU64 (arr + 8 * j)
    let P := fun j : UInt64 => s.readU64 (arr + 8 + 8 * j)
    Runs ([Placed (moves P (a 18) 6 cost)] ++
        ([fun m i => Placed (shares P dest 7 minted) m i ∧ (owedS = 0 → KeepsOwner s (Placed (moves P (a 18) 6 cost)) (a 17) →
            ownerIn m (a 17) = readPubkey s (a 17 + 88 + Tok.owner))] ++
          restTo ⟨a 11, a 18, a 10, a 16, a 1, rest - owedQ⟩ (fun m => KeepsOwner s (Placed (moves P (a 18) 6 cost)) (a 16) →
            KeepsOwner s (Placed (shares P dest 7 minted)) (a 16) → ownerIn m (a 16) = readPubkey s (a 16 + 88 + Tok.owner))))
      (fun t => LpReturn.Spent t (a 14) ∧ (owedQ ≠ 0 ∨ owedS ≠ 0 → Owes t (a 14) owedQ owedS ∧ Named (a 14) s t) ∧
        Compared s way arr dest cost minted owedQ owedS held (s.readU64 (vp + Val.capital)) (s.readU64 (vp + Val.ordinary)))
      (do
        recordEnd way owedQ owedS
        moveCollateral (arr + 8) (s.readU64 (arr + 8 * 18)) 6 cost
        SolanaM.require (held - (← balance (s.readU64 (arr + 8 * 18))) == cost) errAccounting
        SolanaM.require ((← capital (← acc arr 4)) - (← loadU64 vp Val.capital) == cost) errAccounting
        changeShares (arr + 8) (if (owedS == 0) = true then s.readU64 (arr + 8 * 17) else s.readU64 (arr + 8 * 19)) 7 minted
        SolanaM.require ((← supply (s.readU64 (arr + 8 * 2))) - (← loadU64 vp Val.ordinary) == minted) errAccounting
        payAsset way (s.readU64 (arr + 8 * 18)) (← acc arr 16) (← acc arr 10) (rest - owedQ)
        closeEnded way) s := by
  intro a P
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  have wl := p.low; have wh := p.high
  have in' (k : UInt64) (l : k.toNat < 21) : Account (a k) := i.acc k l
  have e8 : (arr + 8).toNat = arr.toNat + 8 := plus (by simp; omega)
  have b : Block s (arr + 8) := ⟨by omega, by omega, fun j l => by
    have j1 : (j + 1).toNat = j.toNat + 1 := plus (by simp; omega)
    rw [shift]; exact i.acc (j + 1) (by omega)⟩
  have p10 : P Blk.token = a 11 := by simp only [P, a, shift]; rfl
  have p11 : P Blk.core = a 12 := by simp only [P, a, shift]; rfl
  have apart (j k : UInt64) (lj : j.toNat < 21) (lk : k.toNat < 21) : a j = a k ∨ LpFees.Apart (a j) (a k) := i.apart j k lj lk
  have moveB {x : UInt64} (c : Clear s arr 21 x) : Beside (moves P (a 18) 6 cost) x := by
    have k := block_in (t := s) c fun _ _ => rfl
    simp only [Beside, moves, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨k _ (by decide), k _ (by decide), k _ (by decide), c 18 (by decide), k _ (by decide), k _ (by decide), k _ (by decide)⟩
  have shareB {x : UInt64} (c : Clear s arr 21 x) : Beside (shares P dest 7 minted) x :=
    beside_shares (block_in (t := s) c fun _ _ => rfl)
      (by rw [hd]; split <;> first | exact c 17 (by decide) | exact c 19 (by decide))
  have clearA (k : UInt64) (l : k.toNat < 21) : Clear s arr 21 (a k) := i.clear k l
  refine .next fun _ t2 r => ?_
  have h2' : t2.cpiHandler = s.cpiHandler := handler_ok r
  have ended := record_ok r p
  have fr (k : UInt64) (l : k.toNat < 21) : Framed (a k) s t2 :=
    record_framed r p (in' k l) (apart k 1 l (by decide)) (apart k 14 l (by decide))
  have sp2 : t2.stackSp.toNat ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ t2.stackSp.toNat := by
    have x := ended.1.low; have y := ended.1.room; omega
  have slot2 (j : UInt64) (l : j.toNat < 13) : t2.readU64 (arr + 8 + 8 * j) = P j := b.same ended.1 l
  have b2 : Block t2 (arr + 8) := b.keep ended.1
  -- the money goes into the pool's capital
  have move := move_core (block := arr + 8) (tokens := a 18) (op := 6) (amount := cost) (s := t2)
    (c := Placed (moves (fun i => t2.readU64 (arr + 8 + 8 * i)) (a 18) (6 : UInt64).toUInt8 cost)) b2 (in' 18 (by decide))
    (by have := sp2.2; omega) (fun _ _ _ p => p)
  have order : moves (fun i => t2.readU64 (arr + 8 + 8 * i)) (a 18) (6 : UInt64).toUInt8 cost = moves P (a 18) 6 cost := by
    simp only [moves]
    rw [slot2 _ (by decide), slot2 _ (by decide), slot2 _ (by decide), slot2 _ (by decide), slot2 _ (by decide),
      slot2 _ (by decide), slot2 _ (by decide), show (6 : UInt64).toUInt8 = 6 from rfl]
  rw [order] at move
  rw [show s.readU64 (arr + 8 * 18) = a 18 from rfl]
  refine .part move.1 fun _ t3 e => ?_
  obtain ⟨r3, spares3, moved3⟩ := move.2 _ t3 e
  have h3 : t3.cpiHandler = s.cpiHandler := (move.1.handler e).trans h2'
  have r03 := ended.1.trans r3
  have b3 := b.keep r03
  have slot3 (j : UInt64) (l : j.toNat < 13) : t3.readU64 (arr + 8 + 8 * j) = P j := b.same r03 l
  have arr3 (j : UInt64) (l : j.toNat < 21) : t3.readU64 (arr + 8 * j) = a j := i.same r03 j l
  have sp3 : t3.stackSp.toNat ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ t3.stackSp.toNat + 776 := by
    have x := r03.low; have y := r03.room; omega
  refine next_balance <| next_require fun left => ?_
  refine next_acc <| next_load64 <| next_load64 <| next_require fun put => ?_
  have val (o : UInt64) (l : o.toNat ≤ 56) {k : Nat} {x : SvmState} (r : Ran k s x) : x.readU64 (vp + o) = s.readU64 (vp + o) := by
    have e : (vp + o).toNat = vp.toNat + o.toNat := plus (by omega)
    exact r.r64 (by omega) (by omega)
  rw [arr3 4 (by decide), val _ (by decide) r03] at put
  -- the shares are minted
  have pick : (if (owedS == 0) = true then s.readU64 (arr + 8 * 17) else s.readU64 (arr + 8 * 19)) = dest := by
    rw [hd]; simp only [beq_iff_eq]
  rw [pick]
  have order' : shares (fun i => t3.readU64 (arr + 8 + 8 * i)) dest 7 minted = shares P dest 7 minted := by
    simp only [LpPool.shares]
    rw [slot3 _ (by decide), slot3 _ (by decide), slot3 _ (by decide)]
  have top2 : t2.stackSp.toNat < ACC_MEM_LO.toNat := by have := sp2.1; omega
  have top3 : t3.stackSp.toNat < ACC_MEM_LO.toNat := by have := sp3.1; omega
  have recorded (k : UInt64) (l : k.toNat < 21) (d : LpFees.Apart (a k) (a 1) ∧ LpFees.Apart (a k) (a 14)) :
      readPubkey t2 (a k + 88 + Tok.owner) = readPubkey s (a k + 88 + Tok.owner) := (record_same r p d.1 d.2).owner (in' k l)
  have mint := shares_as (block := arr + 8) (tokens := dest) (op := 7) (amount := minted) (s := t3)
    (c := fun m i => Placed (shares P dest 7 minted) m i ∧ (owedS = 0 → KeepsOwner s (Placed (moves P (a 18) 6 cost)) (a 17) →
      ownerIn m (a 17) = readPubkey s (a 17 + 88 + Tok.owner))) b3 dest_acc (by omega)
    (fun m i un placed => by
      refine ⟨order' ▸ placed, fun none keeps => ?_⟩
      exact (ownerIn_unwritten un top3 (in' 17 (by decide))).trans
        ((called_owner keeps moved3 h3 top2 (in' 17 (by decide)) (moveB (clearA 17 (by decide)))).trans (recorded 17 (by decide) (shareApart none))))
  rw [order'] at mint
  refine .part mint.1 fun _ t4 e4 => ?_
  obtain ⟨r4, spares4, minted4⟩ := mint.2 _ t4 e4
  have h4 : t4.cpiHandler = s.cpiHandler := (mint.1.handler e4).trans h3
  have r04 := r03.trans r4
  have arr4 (j : UInt64) (l : j.toNat < 21) : t4.readU64 (arr + 8 * j) = a j := i.same r04 j l
  have sp4 : t4.stackSp.toNat ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ t4.stackSp.toNat + 1192 := by
    have x := r04.low; have y := r04.room; omega
  refine next_load64 <| next_load64 <| next_require fun raised => ?_
  rw [val _ (by decide) r04] at raised
  have compared : Compared s way arr dest cost minted owedQ owedS held (s.readU64 (vp + Val.capital))
      (s.readU64 (vp + Val.ordinary)) :=
    ⟨t2, t3, t4, r, e, e4, eq_of_beq left, eq_of_beq put, eq_of_beq raised⟩
  refine next_acc <| next_acc ?_
  rw [arr4 16 (by decide), arr4 10 (by decide)]
  generalize hback : rest - owedQ = back
  have p4 := p.keep r04
  have top4 : t4.stackSp.toNat < ACC_MEM_LO.toNat := by have := sp4.1; omega
  have pay := asset_as (escrow := a 18) (dest := a 16) (mint := a 10) (amount := back)
    (c := fun m i => Asks ⟨a 11, a 18, a 10, a 16, a 1, back⟩ m i ∧ (KeepsOwner s (Placed (moves P (a 18) 6 cost)) (a 16) →
      KeepsOwner s (Placed (shares P dest 7 minted)) (a 16) → ownerIn m (a 16) = readPubkey s (a 16 + 88 + Tok.owner)))
    p4 (by omega) (by omega) (in' 18 (by decide)) (in' 16 (by decide)) (in' 10 (by decide))
    (fun nz m i un asks => by
      refine ⟨asks, fun keepsMove keepsMint => ?_⟩
      exact (ownerIn_unwritten un top4 (in' 16 (by decide))).trans
        ((called_owner keepsMint minted4 h4 top3 (in' 16 (by decide)) (shareB (clearA 16 (by decide)))).trans
          ((called_owner keepsMove moved3 h3 top2 (in' 16 (by decide)) (moveB (clearA 16 (by decide)))).trans (recorded 16 (by decide) (restApart (hback ▸ nz))))))
  rw [← List.append_nil (restTo _ _)]
  refine .part pay.1 fun _ t5 e5 => .done fun _ t6 e6 => ?_
  obtain ⟨r5, -⟩ := pay.2 _ t5 e5
  have party5 := p4.keep r5
  have closed := ended_ok e6 party5
  have a14 := in' 14 (by decide)
  have record : owedQ ≠ 0 ∨ owedS ≠ 0 → Owes t6 (a 14) owedQ owedS ∧ Named (a 14) s t6 := by
    intro nz
    have owes2 := ended.2 nz
    have carried {x y : SvmState} (k : Steps.Kept (a 14) x y) (o : Owes x (a 14) owedQ owedS) : Owes y (a 14) owedQ owedS :=
      ⟨(k.byte a14.2 (by decide)).trans o.1, (k.word a14.2 (by decide)).trans o.2.1, (k.word a14.2 (by decide)).trans o.2.2⟩
    have own2 : readPubkey t2 (a 14 + 40) = key := ((fr 14 (by decide)).owner a14).trans own
    have core2 : readPubkey t2 (a 12 + 8) = coreProgram := ((fr 12 (by decide)).name (in' 12 (by decide))).trans core
    have token2 : readPubkey t2 (a 11 + 8) = tokenProgram := ((fr 11 (by decide)).name (in' 11 (by decide))).trans token
    have k3 : Steps.Kept (a 14) t2 t3 := by
      have z := near (in' 12 (by decide)) (s := t2) (by have := sp2.1; omega)
      have prog : (moves P (a 18) 6 cost).program = a 12 := p11
      refine spares3.1 key (a 14) (move.1.handler e) (sh.of h2') a14 (moveB (i.clear 14 (by decide))) (by rw [prog]; exact z.1) own2 ?_
      rw [prog, core2]; exact Ne.symm ids.1
    have token3 : readPubkey t3 (a 11 + 8) = tokenProgram :=
      (spares3.2 (fun x => x = a 11 ∨ x = a 12) (a 11) (move.1.handler e) (keys.of h2') (.inl rfl) (in' 11 (by decide))
        (moveB (i.clear 11 (by decide)))).trans token2
    have k4 : Steps.Kept (a 14) t3 t4 := by
      have z := near (in' 11 (by decide)) (s := t3) (by omega)
      have prog : (shares P dest 7 minted).program = a 11 := p10
      refine spares4.1 key (a 14) (mint.1.handler e4) (sh.of h3) a14 (shareB (i.clear 14 (by decide))) (by rw [prog]; exact z.1)
        ((k3.owner a14.2).trans own2) ?_
      rw [prog, token3]; exact Ne.symm ids.2
    have token4 : readPubkey t4 (a 11 + 8) = tokenProgram :=
      (spares4.2 (fun x => x = a 11 ∨ x = a 12) (a 11) (mint.1.handler e4) (keys.of h3) (.inl rfl) (in' 11 (by decide))
        (shareB (i.clear 11 (by decide)))).trans token3
    have k5 : Steps.Kept (a 14) t4 t5 :=
      asset_keeps e5 p4 (by omega) (by omega) (in' 18 (by decide)) (in' 16 (by decide)) (in' 10 (by decide)) (sh.of h4) a14
        ((k4.owner a14.2).trans ((k3.owner a14.2).trans own2)) (in' 11 (by decide)) (by rw [token4]; exact Ne.symm ids.2)
        (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
            have c := i.clear 14 (by decide)
            exact ⟨c 18 (by decide), c 10 (by decide), c 16 (by decide), c 1 (by decide)⟩)
    have owes5 := carried k5 (carried k4 (carried k3 owes2))
    exact ⟨closed.2 _ _ owes5,
      ((((record_named r p away).trans (named_kept a14 k3)).trans (named_kept a14 k4)).trans (named_kept a14 k5)).trans
        (ended_named e6 party5 owes5)⟩
  exact ⟨closed.1, record, compared⟩

/-- What an executed deposit mints and charges. `s` is the state that holds the request; `T` is the total of shares, `E` the
    equity and `R` the pending profit, as the program read them. `n` is the money of the request, `cost` the part of it that
    goes into the pool's capital, `back` what is paid back at once, `dest` the share account that the mint order names. -/
structure Minted (s t : SvmState) (request T E R shareAcc shareEscrow n minted cost back owedQuote owedShares dest : UInt64)
    (holdsQuote holdsShares : Prop) : Prop where
  /-- The shares and their cost, at the values that this execution read. -/
  amounts : Amounts n (s.readU64 (request + 88 + Req.minOut)) T E R minted cost
  /-- The rest of the money, `n - cost`, is paid back at once to the request's quote account, which its user owned as usable
      when the program looked, or all of it is recorded as owed. -/
  money : back = n - cost ∧ owedQuote = 0 ∧ holdsQuote ∨ back = 0 ∧ owedQuote = n - cost
  /-- The shares go to the request's share account, which its user owned as usable when the program looked, or into the
      pool's share escrow and all of them are recorded as owed. -/
  sharesTo : dest = shareAcc ∧ owedShares = 0 ∧ holdsShares ∨ dest = shareEscrow ∧ owedShares = minted
  /-- The request is finished. -/
  finished : LpReturn.Spent t request
  /-- What is owed stands on the request, which still has the same owner program and names the same user. -/
  record : owedQuote ≠ 0 ∨ owedShares ≠ 0 → Owes t request owedQuote owedShares ∧ SameNames s t request

/-- What the program's comparisons after the move and the mint say. `w` holds the values before them, `c` is the state that
    the move left and `u` the state that the mint left. -/
structure Moved (w c u : SvmState) (escrow portfolio mint cost minted : UInt64) : Prop where
  /-- The three differences, in 64-bit arithmetic, as the program compares them. -/
  quoteOut : w.readU64 (escrow + 88 + tokenAmount) - c.readU64 (escrow + 88 + tokenAmount) = cost
  quoteIn : c.readU64 (portfolio + 88 + Pfl.capital) - w.readU64 (portfolio + 88 + Pfl.capital) = cost
  sharesIn : u.readU64 (mint + 88 + mintSupply) - w.readU64 (mint + 88 + mintSupply) = minted
  /-- The supply did not wrap: the new shares fit, by the program's own checks before. -/
  sharesExact : (u.readU64 (mint + 88 + mintSupply)).toNat = (w.readU64 (mint + 88 + mintSupply)).toNat + minted.toNat
  /-- The program does not compare the two balances for their order, nor bound the new capital. These two differences are
      differences of integers under the condition named. -/
  quoteOutExact : cost ≤ w.readU64 (escrow + 88 + tokenAmount) →
    (c.readU64 (escrow + 88 + tokenAmount)).toNat + cost.toNat = (w.readU64 (escrow + 88 + tokenAmount)).toNat
  quoteInExact : (w.readU64 (portfolio + 88 + Pfl.capital)).toNat + cost.toNat < 2 ^ 64 →
    (c.readU64 (portfolio + 88 + Pfl.capital)).toNat = (w.readU64 (portfolio + 88 + Pfl.capital)).toNat + cost.toNat

theorem moved {w c u : SvmState} {escrow portfolio mint cost minted : UInt64}
    (e : w.readU64 (escrow + 88 + tokenAmount) - c.readU64 (escrow + 88 + tokenAmount) = cost)
    (p : c.readU64 (portfolio + 88 + Pfl.capital) - w.readU64 (portfolio + 88 + Pfl.capital) = cost)
    (m : u.readU64 (mint + 88 + mintSupply) - w.readU64 (mint + 88 + mintSupply) = minted)
    (fits : (w.readU64 (mint + 88 + mintSupply)).toNat + minted.toNat < 2 ^ 64) :
    Moved w c u escrow portfolio mint cost minted := by
  have back {a b d : UInt64} (h : a - b = d) : a = d + b := by rw [← h, UInt64.sub_add_cancel]
  refine ⟨e, p, m, ?_, fun le => ?_, fun lt => ?_⟩
  · rw [back m, UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
  · have q : c.readU64 (escrow + 88 + tokenAmount) = w.readU64 (escrow + 88 + tokenAmount) - cost := by
      rw [back e, UInt64.add_comm cost, UInt64.add_sub_cancel]
    have l := UInt64.le_iff_toNat_le.mp le
    rw [q, UInt64.toNat_sub_of_le _ _ le]; omega
  · rw [back p, UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega

theorem deposit_runs {arr way vp : UInt64} {s : SvmState} {key : Pubkey} (i : Input s arr 21)
    (p : Party s way (s.readU64 (arr + 8 * 11)) (s.readU64 (arr + 8 * 1)) (s.readU64 (arr + 8 * 15)) (s.readU64 (arr + 8 * 14))
      (s.readU64 (arr + 8 * 20)))
    (above : way.toNat + 40 ≤ arr.toNat) (vlow : s.stackSp.toNat ≤ vp.toNat) (vhigh : vp.toNat + 64 ≤ way.toNat)
    (room : 1720 ≤ s.stackSp.toNat)
    (sh : Shields s key (s.readU64 (arr + 8 * 14))) (own : readPubkey s (s.readU64 (arr + 8 * 14) + 40) = key)
    (kind : (s.readU8 (s.readU64 (arr + 8 * 14) + 88 + Req.kind) == 0) = true)
    (keys : AddressesKept s (fun x => x = s.readU64 (arr + 8 * 11) ∨ x = s.readU64 (arr + 8 * 12)))
    (token : readPubkey s (s.readU64 (arr + 8 * 11) + 8) = tokenProgram) (core : readPubkey s (s.readU64 (arr + 8 * 12) + 8) = coreProgram)
    (ids : key ≠ coreProgram ∧ key ≠ tokenProgram)
    (away : LpFees.Apart (s.readU64 (arr + 8 * 14)) (s.readU64 (arr + 8 * 1)))
    (poolOwn : readPubkey s (s.readU64 (arr + 8 * 1) + 40) = key)
    (user : Pubkey) (huser : readPubkey s (s.readU64 (arr + 8 * 15) + 8) = user) :
    let a := fun j : UInt64 => s.readU64 (arr + 8 * j)
    let P := fun j : UInt64 => s.readU64 (arr + 8 + 8 * j)
    let n := s.readU64 (a 14 + 88 + Req.amount)
    ∃ l, Runs l (fun t =>
        (∃ back, l = paidTo ⟨a 11, a 18, a 10, a 16, a 1, back⟩ user ∧ (back = n ∨ back = 0) ∧
          (back ≠ 0 → Holds s (a 16) (readPubkey s (a 10 + 8)) (readPubkey s (a 15 + 8))) ∧
          LpReturn.Kept t (a 14) (s.readU8 (a 14 + 88 + Req.kind)) (n - back) ∧ (n - back ≠ 0 → SameNames s t (a 14))) ∨
        (∃ minted cost back owedQuote owedShares dest,
          l = [Placed (moves P (a 18) 6 cost)] ++
            ([fun m i => Placed (shares P dest 7 minted) m i ∧ (owedShares = 0 → KeepsOwner s (Placed (moves P (a 18) 6 cost)) (a 17) →
                ownerIn m (a 17) = user)] ++
              restTo ⟨a 11, a 18, a 10, a 16, a 1, back⟩ (fun m => KeepsOwner s (Placed (moves P (a 18) 6 cost)) (a 16) →
                KeepsOwner s (Placed (shares P dest 7 minted)) (a 16) → ownerIn m (a 16) = user)) ∧
          Minted s t (a 14) (s.readU64 (vp + Val.total)) (s.readU64 (vp + Val.equity)) (s.readU64 (vp + Val.profit))
            (a 17) (a 19) n minted cost back owedQuote owedShares dest
            (Holds s (a 16) (readPubkey s (a 10 + 8)) (readPubkey s (a 15 + 8)))
            (Holds s (a 17) (readPubkey s (a 2 + 8)) (readPubkey s (a 15 + 8))) ∧
          Compared s way arr dest cost minted owedQuote owedShares (s.readU64 (a 18 + 88 + tokenAmount))
            (s.readU64 (vp + Val.capital)) (s.readU64 (vp + Val.ordinary))))
      (executeDeposit arr way (s.readU64 (arr + 8 * 14) + 88) vp) s := by
  intro a P n
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  have wl := p.low; have wh := p.high
  have in' (k : UInt64) (l : k.toNat < 21) : Account (a k) := i.acc k l
  have near' (k : UInt64) (l : k.toNat < 21) : Near s (a k) ∧ Near s (a k + 88) := near (in' k l) top
  have e8 : (arr + 8).toNat = arr.toNat + 8 := plus (by simp; omega)
  have b : Block s (arr + 8) := ⟨by omega, by omega, fun j l => by
    have j1 : (j + 1).toNat = j.toNat + 1 := plus (by simp; omega)
    rw [shift]; exact i.acc (j + 1) (by omega)⟩
  have p1 : P Blk.pool = a 1 := by simp only [P, a, shift]; rfl
  have p10 : P Blk.token = a 11 := by simp only [P, a, shift]; rfl
  have p11 : P Blk.core = a 12 := by simp only [P, a, shift]; rfl
  have apart (j k : UInt64) (lj : j.toNat < 21) (lk : k.toNat < 21) : a j = a k ∨ LpFees.Apart (a j) (a k) := i.apart j k lj lk
  generalize hT : s.readU64 (vp + Val.total) = T
  generalize hE : s.readU64 (vp + Val.equity) = E
  generalize hR : s.readU64 (vp + Val.profit) = R
  generalize hm : s.readU64 (a 14 + 88 + Req.minOut) = least
  generalize hM : depositShares n least T E R = minted
  have start {l : List Calls} {Q : SvmState → Prop}
      (h : Runs l Q (if (minted == 0) = true then returnAsset arr way (a 14 + 88)
        else do
          let cost := depositCost minted (E + R) T
          let escrow ← acc arr 18
          let shareAcc ← acc arr 17
          let shareEscrow ← acc arr 19
          let shareMint ← acc arr 2
          let held ← balance escrow
          let rest := n - cost
          let owedRest ← owedTo way (← acc arr 16) (← acc arr 10) rest
          let owedShares ← owedTo way shareAcc shareMint minted
          recordEnd way owedRest owedShares
          moveCollateral (arr + 8) escrow 6 cost
          SolanaM.require (held - (← balance escrow) == cost) errAccounting
          SolanaM.require ((← capital (← acc arr 4)) - (← loadU64 vp Val.capital) == cost) errAccounting
          changeShares (arr + 8) (if owedShares == 0 then shareAcc else shareEscrow) 7 minted
          SolanaM.require ((← supply shareMint) - (← loadU64 vp Val.ordinary) == minted) errAccounting
          payAsset way escrow (← acc arr 16) (← acc arr 10) (rest - owedRest)
          closeEnded way) s) :
      Runs l Q (executeDeposit arr way (a 14 + 88) vp) s := by
    unfold executeDeposit
    refine next_load64 <| next_load64 <| next_load64 <| next_load64 <| next_load64 ?_
    dsimp only
    rw [show s.readU64 (a 14 + 88 + Req.amount) = n from rfl, hT, hE, hR, hm, hM]
    exact h
  by_cases zero : minted = 0
  · have back := back_runs (escrow := a 18) (dest := a 16) (mint := a 10) p (by omega) top (in' 18 (by decide))
      (in' 16 (by decide)) (in' 10 (by decide))
      (fun pays => by
        have held := paid_holds pays
        have other (y : UInt64) (l : y.toNat < 21) (mine : readPubkey s (a y + 40) = key) : LpFees.Apart (a 16) (a y) :=
          (i.apart 16 y (by decide) l).resolve_left fun e => ids.2 (mine.symm.trans (by
            have q : a 16 = a y := e
            rw [← q]; exact held.1))
        exact ⟨other 1 (by decide) poolOwn, other 14 (by decide) own⟩)
    dsimp only at back
    rw [huser] at back
    refine ⟨paidTo ⟨a 11, a 18, a 10, a 16, a 1, paid s (a 16) (readPubkey s (a 10 + 8)) user n⟩ user,
      start (l := paidTo _ _) ?_⟩
    rw [ite_eq_left (show (minted == 0) = true by rw [zero]; rfl)]
    unfold returnAsset
    refine next_load8 ?_
    rw [ite_eq_left kind]
    refine next_acc <| next_acc <| next_acc ?_
    have holds : paid s (a 16) (readPubkey s (a 10 + 8)) user n ≠ 0 →
        Holds s (a 16) (readPubkey s (a 10 + 8)) (readPubkey s (a 15 + 8)) := fun pays => by
      rw [huser]; exact paid_holds pays
    exact ⟨back.1, fun r v e => .inl ⟨_, rfl, paid_or, holds, (back.2 r v e).1,
      fun nz => ((back.2 r v e).2 nz away).keys (in' 14 (by decide))⟩⟩
  have amounts := deposit_amounts n least T E R (hM ▸ zero)
  rw [hM] at amounts
  generalize hC : depositCost minted (E + R) T = cost at amounts
  generalize hq : (n - cost) - paid s (a 16) (readPubkey s (a 10 + 8)) (readPubkey s (a 15 + 8)) (n - cost) = owedQ
  generalize hs : minted - paid s (a 17) (readPubkey s (a 2 + 88 - 88 + 8)) (readPubkey s (a 15 + 8)) minted = owedS
  rw [show a 2 + 88 - 88 + 8 = a 2 + 8 by rw [UInt64.add_sub_cancel]] at hs
  generalize hd : (if owedS = 0 then a 17 else a 19) = dest
  generalize hb : (n - cost) - owedQ = back
  have money : back = n - cost ∧ owedQ = 0 ∧ Holds s (a 16) (readPubkey s (a 10 + 8)) (readPubkey s (a 15 + 8)) ∨
      back = 0 ∧ owedQ = n - cost := by
    by_cases h : Holds s (a 16) (readPubkey s (a 10 + 8)) (readPubkey s (a 15 + 8))
    · have q : owedQ = 0 := by rw [← hq]; unfold paid; rw [ite_eq_left h, UInt64.sub_self]
      exact .inl ⟨by rw [← hb, q, UInt64.sub_zero], q, h⟩
    · have q : owedQ = n - cost := by rw [← hq]; unfold paid; rw [ite_eq_right h, UInt64.sub_zero]
      exact .inr ⟨by rw [← hb, q, UInt64.sub_self], q⟩
  have sharesTo : dest = a 17 ∧ owedS = 0 ∧ Holds s (a 17) (readPubkey s (a 2 + 8)) (readPubkey s (a 15 + 8)) ∨
      dest = a 19 ∧ owedS = minted := by
    by_cases h : Holds s (a 17) (readPubkey s (a 2 + 8)) (readPubkey s (a 15 + 8))
    · have q : owedS = 0 := by rw [← hs]; unfold paid; rw [ite_eq_left h, UInt64.sub_self]
      exact .inl ⟨by rw [← hd, ite_eq_left q], q, h⟩
    · have q : owedS = minted := by rw [← hs]; unfold paid; rw [ite_eq_right h, UInt64.sub_zero]
      exact .inr ⟨by rw [← hd, ite_eq_right (show owedS ≠ 0 from q ▸ zero)], q⟩
  have dest_acc : Account dest := by
    rw [← hd]; split
    · exact in' 17 (by decide)
    · exact in' 19 (by decide)
  -- a destination that the user owned as usable is neither the pool nor the request, and its owner is the user
  have mine (k : UInt64) (l : k.toNat < 21) (mint : Pubkey) (held : Holds s (a k) mint (readPubkey s (a 15 + 8))) :
      (LpFees.Apart (a k) (a 1) ∧ LpFees.Apart (a k) (a 14)) ∧ readPubkey s (a k + 88 + Tok.owner) = user := by
    have other (y : UInt64) (ly : y.toNat < 21) (owned : readPubkey s (a y + 40) = key) : LpFees.Apart (a k) (a y) :=
      (i.apart k y l ly).resolve_left fun e => ids.2 (owned.symm.trans (by
        have q : a k = a y := e
        rw [← q]; exact held.1))
    exact ⟨⟨other 1 (by decide) poolOwn, other 14 (by decide) own⟩, held.2.2.2.1.trans huser⟩
  have restMine (nz : (n - cost) - owedQ ≠ 0) := mine 16 (by decide) (readPubkey s (a 10 + 8)) (by
    rcases money with ⟨-, -, h⟩ | ⟨q, -⟩
    · exact h
    · exact absurd (hb.trans q) nz)
  have shareMine (none : owedS = 0) := mine 17 (by decide) (readPubkey s (a 2 + 8)) (by
    rcases sharesTo with ⟨-, -, h⟩ | ⟨-, q⟩
    · exact h
    · exact absurd (q.symm.trans none) zero)
  refine ⟨[Placed (moves P (a 18) 6 cost)] ++
      ([fun m i => Placed (shares P dest 7 minted) m i ∧ (owedS = 0 → KeepsOwner s (Placed (moves P (a 18) 6 cost)) (a 17) →
          ownerIn m (a 17) = user)] ++
        restTo ⟨a 11, a 18, a 10, a 16, a 1, back⟩ (fun m => KeepsOwner s (Placed (moves P (a 18) 6 cost)) (a 16) →
          KeepsOwner s (Placed (shares P dest 7 minted)) (a 16) → ownerIn m (a 16) = user)), start ?_⟩
  rw [ite_eq_right (show ¬ (minted == 0) = true from fun h => zero (eq_of_beq h))]
  dsimp only
  rw [hC]
  refine next_acc <| next_acc <| next_acc <| next_acc <| next_balance <| next_acc <| next_acc ?_
  refine .next fun got u1 g => ?_
  obtain ⟨quiet1, gv⟩ := owed_ok g p
  subst u1
  change got = _ at gv
  rw [show s.readU64 (arr + 8 * 16) = a 16 from rfl, show s.readU64 (arr + 8 * 10) = a 10 from rfl, hq] at gv
  subst got
  clear g
  refine .next fun got u1 g => ?_
  obtain ⟨quiet2, gv⟩ := owed_ok g p
  subst u1
  change got = _ at gv
  rw [show s.readU64 (arr + 8 * 17) = a 17 from rfl, show s.readU64 (arr + 8 * 2) = a 2 from rfl, hs] at gv
  subst got
  clear g
  have calls := mint_runs (vp := vp) (held := s.readU64 (a 18 + 88 + tokenAmount)) (rest := n - cost) (owedQ := owedQ) (owedS := owedS)
    (cost := cost) (minted := minted) (dest := dest) i p above vlow vhigh room sh own keys token core ids away
    (by rw [← hd]) dest_acc (fun nz => (restMine nz).1) (fun none => (shareMine none).1)
  have shape : Weaker
      ([Placed (moves P (a 18) 6 cost)] ++
        ([fun m i => Placed (shares P dest 7 minted) m i ∧ (owedS = 0 → KeepsOwner s (Placed (moves P (a 18) 6 cost)) (a 17) →
            ownerIn m (a 17) = readPubkey s (a 17 + 88 + Tok.owner))] ++
          restTo ⟨a 11, a 18, a 10, a 16, a 1, (n - cost) - owedQ⟩ (fun m => KeepsOwner s (Placed (moves P (a 18) 6 cost)) (a 16) →
            KeepsOwner s (Placed (shares P dest 7 minted)) (a 16) → ownerIn m (a 16) = readPubkey s (a 16 + 88 + Tok.owner))))
      ([Placed (moves P (a 18) 6 cost)] ++
        ([fun m i => Placed (shares P dest 7 minted) m i ∧ (owedS = 0 → KeepsOwner s (Placed (moves P (a 18) 6 cost)) (a 17) →
            ownerIn m (a 17) = user)] ++
          restTo ⟨a 11, a 18, a 10, a 16, a 1, back⟩ (fun m => KeepsOwner s (Placed (moves P (a 18) 6 cost)) (a 16) →
            KeepsOwner s (Placed (shares P dest 7 minted)) (a 16) → ownerIn m (a 16) = user))) := by
    refine .cons (fun _ _ h => h) (.cons (fun _ _ h => ⟨h.1, fun none keeps => (h.2 none keeps).trans (shareMine none).2⟩) ?_)
    unfold restTo
    dsimp only
    rw [← hb]
    split
    · exact .nil
    · rename_i nz
      exact .cons (fun _ _ h => ⟨h.1, fun km ks => (h.2 km ks).trans (restMine nz).2⟩) .nil
  dsimp only [a, P] at calls shape ⊢
  have calls : Runs _ _ _ s := ⟨makes_weaker calls.1 shape, calls.2⟩
  rw [hb] at calls ⊢
  exact ⟨calls.1, fun x t e => have h := calls.2 x t e
    .inr ⟨minted, cost, back, owedQ, owedS, dest, rfl, ⟨by rw [hm]; exact amounts, money, sharesTo, h.1,
      fun nz => ⟨(h.2.1 nz).1, (h.2.1 nz).2.keys (in' 14 (by decide))⟩⟩, h.2.2⟩⟩

/-! ### 21 ExecuteLpRequest, for a deposit -/

/-- How an execution of a deposit request ends when it succeeds. `l` are the calls the program gives. -/
def DepositOutcome (s : SvmState) (arr program count : UInt64) (l : List Calls) (t : SvmState) : Prop :=
  let a := fun j : UInt64 => s.readU64 (arr + 8 * j)
  let P := fun j : UInt64 => s.readU64 (arr + 8 + 8 * j)
  let n := s.readU64 (a 14 + 88 + Req.amount)
  -- the money goes back
  (∃ pre back, l = pre ++ paidTo ⟨a 11, a 18, a 10, a 16, a 1, back⟩ (readPubkey s (a 14 + 88 + Req.user)) ∧ (back = n ∨ back = 0) ∧
    (pre = [] ∧ (back ≠ 0 → Holds s (a 16) quoteMint (readPubkey s (a 15 + 8))) ∨
      ∃ q w way vp, Settles executeDeposit s arr program count q w way vp ∧ pre = settleCalls P (arr + 8) q ∧
        (back ≠ 0 → Holds w (a 16) quoteMint (readPubkey s (a 15 + 8)))) ∧
    LpReturn.Kept t (a 14) (s.readU8 (a 14 + 88 + Req.kind)) (n - back) ∧ (n - back ≠ 0 → SameNames s t (a 14))) ∨
  -- the request is executed
  (∃ q w way vp minted cost back owedQuote owedShares dest, Settles executeDeposit s arr program count q w way vp ∧
    l = settleCalls P (arr + 8) q ++ ([Placed (moves P (a 18) 6 cost)] ++
      ([fun m i => Placed (shares P dest 7 minted) m i ∧ (owedShares = 0 → KeepsOwner s (Placed (moves P (a 18) 6 cost)) (a 17) →
          ownerIn m (a 17) = readPubkey s (a 14 + 88 + Req.user))] ++
        restTo ⟨a 11, a 18, a 10, a 16, a 1, back⟩ (fun m => KeepsOwner s (Placed (moves P (a 18) 6 cost)) (a 16) →
          KeepsOwner s (Placed (shares P dest 7 minted)) (a 16) → ownerIn m (a 16) = readPubkey s (a 14 + 88 + Req.user)))) ∧
    Minted s t (a 14) (w.readU64 (a 2 + 88 + mintSupply) + w.readU64 (a 1 + 88 + Pool.lockedShares))
      (w.readU64 (a 4 + 88 + Pfl.capital) + w.readU64 (a 4 + 88 + Pfl.lockedMm)) (profitOf w (a 4)) (a 17) (a 19) n minted cost back
      owedQuote owedShares dest (Holds w (a 16) quoteMint (readPubkey s (a 15 + 8)))
      (Holds w (a 17) (readPubkey s (a 2 + 8)) (readPubkey s (a 15 + 8))) ∧
    -- the two sums are the sums of the integers: the program refuses a wrap
    ((w.readU64 (a 2 + 88 + mintSupply) + w.readU64 (a 1 + 88 + Pool.lockedShares)).toNat =
        (w.readU64 (a 2 + 88 + mintSupply)).toNat + (w.readU64 (a 1 + 88 + Pool.lockedShares)).toNat ∧
      (w.readU64 (a 4 + 88 + Pfl.capital) + w.readU64 (a 4 + 88 + Pfl.lockedMm)).toNat =
        (w.readU64 (a 4 + 88 + Pfl.capital)).toNat + (w.readU64 (a 4 + 88 + Pfl.lockedMm)).toNat) ∧
    -- the program's comparisons after the move and the mint, in the states that its own calls left
    ∃ y m c u, readValues (arr + 8) vp w = .ok () y ∧ recordEnd way owedQuote owedShares y = .ok () m ∧
      moveCollateral (arr + 8) (a 18) 6 cost m = .ok () c ∧ changeShares (arr + 8) dest 7 minted c = .ok () u ∧
      Moved w c u (a 18) (a 4) (a 2) cost minted)

/-- **The deposit into a running pool.** The money of the request goes back to the account fixed in it, or `cost` of it goes
    into the pool's capital, then `minted` shares are minted, then the rest goes back. -/
theorem execute_deposit {arr program count : UInt64} {s : SvmState} (i : Input s arr 21) (own : Near s program)
    (room : 4096 ≤ s.stackSp.toNat)
    (poolShield : Shields s (readPubkey s program) (s.readU64 (arr + 8 * 1)))
    (requestShield : Shields s (readPubkey s program) (s.readU64 (arr + 8 * 14)))
    (keys : AddressesKept s (fun x => ∃ j : UInt64, RunningKey j ∧ x = s.readU64 (arr + 8 * j)))
    (ids : DistinctIds (readPubkey s program))
    (deposit : s.readU8 (s.readU64 (arr + 8 * 14) + 88 + Req.kind) = 0) :
    ∃ l, Runs l (fun t => Accepted s arr program ∧ DepositOutcome s arr program count l t) (executeLpRequest arr program count) s := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low
  have in' (k : UInt64) (l : k.toNat < 21) : Account (s.readU64 (arr + 8 * k)) := i.acc k l
  have a14 := in' 14 (by decide)
  have z : (s.readU8 (s.readU64 (arr + 8 * 14) + 88 + Req.kind) == 0) = true := by rw [deposit]; rfl
  refine execute_running i own room poolShield requestShield keys ids (fun accepted back t one kept stays holds => ?_)
    (fun accepted q w y way vp tie reached handler1 uq se read => ?_)
  · dsimp only
    rw [ite_eq_left z]
    refine .inl ⟨[], back, rfl, one, .inl ⟨rfl, fun pays => ?_⟩, kept, stays⟩
    have h := holds pays
    rw [ite_eq_left z, ite_eq_left z, accepted.accounts.quote] at h
    exact h
  obtain ⟨input, party, above, ysp, vhigh, -, depositRoom, hy, slot_y, values, readY, above_w, slot_w, request,
    request_byte, own14, name_y, upto, poolOwner, -, -⟩ := read
  rw [ite_eq_left z] at tie ⊢
  have checked := accepted.accounts
  have different : s.readU64 (arr + 8 * 14) ≠ s.readU64 (arr + 8 * 1) := fun e => by
    have a := accepted.request.2.1
    have b := checked.pool.2.1
    rw [e, b] at a
    exact absurd a (by decide)
  have away : LpFees.Apart (s.readU64 (arr + 8 * 14)) (s.readU64 (arr + 8 * 1)) :=
    (i.apart 14 1 (by decide) (by decide)).resolve_left different
  have slotP (j : UInt64) (l : j.toNat < 13) : y.readU64 (arr + 8 + 8 * j) = s.readU64 (arr + 8 + 8 * j) := by
    have j1 : (j + 1).toNat = j.toNat + 1 := plus (by simp; omega)
    rw [shift]; exact slot_y (j + 1) (by omega)
  have at_w (j k : UInt64) (l : j.toNat < 13) (e : j + 1 = k) : w.readU64 (arr + 8 + 8 * j) = s.readU64 (arr + 8 * k) :=
    (slot_w j l).trans (by rw [shift, e])
  have amount := request Req.amount (by decide)
  have shareMint_w := at_w Blk.shareMint 2 (by decide) (by decide)
  have pool_w := at_w Blk.pool 1 (by decide) (by decide)
  have portfolio_w := at_w Blk.portfolio 4 (by decide) (by decide)
  have vT : y.readU64 (vp + Val.total) = w.readU64 (s.readU64 (arr + 8 * 2) + 88 + mintSupply) +
      w.readU64 (s.readU64 (arr + 8 * 1) + 88 + Pool.lockedShares) := by
    rw [values.total, shareMint_w, pool_w]
  have vE : y.readU64 (vp + Val.equity) = w.readU64 (s.readU64 (arr + 8 * 4) + 88 + Pfl.capital) +
      w.readU64 (s.readU64 (arr + 8 * 4) + 88 + Pfl.lockedMm) := by
    rw [values.equity, portfolio_w]
  have vR : y.readU64 (vp + Val.profit) = profitOf w (s.readU64 (arr + 8 * 4)) := by rw [values.profit, portfolio_w]
  have low := depositRoom z
  have run := deposit_runs (arr := arr) (way := way) (vp := vp) (s := y) (key := readPubkey s program) input
    (by rw [slot_y 11 (by decide), slot_y 1 (by decide), slot_y 15 (by decide), slot_y 14 (by decide), slot_y 20 (by decide)]
        exact party)
    above ysp vhigh (by omega)
    (by rw [slot_y 14 (by decide)]; exact requestShield.of hy)
    (by rw [slot_y 14 (by decide)]; exact own14)
    (by rw [slot_y 14 (by decide), request_byte _ (by decide)]; exact z)
    (by rw [slot_y 11 (by decide), slot_y 12 (by decide)]
        refine keys_part (keys.of hy) fun x h => ?_
        rcases h with rfl | rfl
        · exact ⟨11, by decide, rfl⟩
        · exact ⟨12, by decide, rfl⟩)
    (by rw [slot_y 11 (by decide), name_y 11 (by decide)]; exact checked.token)
    (by rw [slot_y 12 (by decide), name_y 12 (by decide)]; exact checked.core)
    ids
    (by rw [slot_y 14 (by decide), slot_y 1 (by decide)]; exact away)
    (by rw [slot_y 1 (by decide)]; exact poolOwner)
    (readPubkey s (s.readU64 (arr + 8 * 14) + 88 + Req.user))
    (by rw [slot_y 15 (by decide), name_y 15 (by decide)]; exact accepted.user)
  dsimp only at run
  rw [slot_y 14 (by decide)] at run
  obtain ⟨l2, r2⟩ := run
  refine ⟨l2, r2.1, fun a u e => ?_⟩
  have out := r2.2 a u e
  have settles : Settles executeDeposit s arr program count q w way vp := ⟨reached, tie, handler1, uq, se⟩
  have stays_of (k : SameNames y u (s.readU64 (arr + 8 * 14))) : SameNames s u (s.readU64 (arr + 8 * 14)) := by
    have z := upto.keys a14
    exact ⟨k.1.trans z.1, k.2.trans z.2⟩
  have pool_P (op : UInt8) (tokens cost : UInt64) : moves (fun j => y.readU64 (arr + 8 + 8 * j)) tokens op cost =
      moves (fun j => s.readU64 (arr + 8 + 8 * j)) tokens op cost := by
    simp only [moves]
    rw [slotP _ (by decide), slotP _ (by decide), slotP _ (by decide), slotP _ (by decide), slotP _ (by decide),
      slotP _ (by decide), slotP _ (by decide)]
  have share_P (tokens op amount : UInt64) : shares (fun j => y.readU64 (arr + 8 + 8 * j)) tokens op amount =
      shares (fun j => s.readU64 (arr + 8 + 8 * j)) tokens op amount := by
    simp only [LpPool.shares]
    rw [slotP _ (by decide), slotP _ (by decide), slotP _ (by decide)]
  rcases out with ⟨back, el, one, holds, kept, stays⟩ | ⟨minted, cost, back, owedQ, owedS, dest, el, m, cmp⟩
  · rw [slot_y 11 (by decide), slot_y 18 (by decide), slot_y 10 (by decide), slot_y 16 (by decide), slot_y 1 (by decide)] at el
    rw [amount] at one stays
    rw [amount, request_byte _ (by decide)] at kept
    refine .inl ⟨_, back, by rw [el], one, .inr ⟨q, w, way, vp, settles, rfl, fun pays => ?_⟩, kept,
      fun nz' => stays_of (stays nz')⟩
    have h := holds pays
    rw [slot_y 16 (by decide), slot_y 10 (by decide), slot_y 15 (by decide), name_y 10 (by decide), name_y 15 (by decide),
      checked.quote] at h
    exact above_holds above_w (in' 16 (by decide)) h
  · rw [keeps_eq hy] at el
    rw [pool_P, share_P, slot_y 11 (by decide), slot_y 18 (by decide), slot_y 10 (by decide), slot_y 16 (by decide),
      slot_y 1 (by decide), slot_y 17 (by decide)] at el
    rw [slot_y 2 (by decide), slot_y 16 (by decide), slot_y 17 (by decide), slot_y 19 (by decide), slot_y 10 (by decide),
      slot_y 15 (by decide), amount, vT, vE, vR] at m
    refine .inr ⟨q, w, way, vp, minted, cost, back, owedQ, owedS, dest, settles, by rw [el], ?_⟩
    have least := request Req.minOut (by decide)
    have after : Minted s u (s.readU64 (arr + 8 * 14))
        (w.readU64 (s.readU64 (arr + 8 * 2) + 88 + mintSupply) + w.readU64 (s.readU64 (arr + 8 * 1) + 88 + Pool.lockedShares))
        (w.readU64 (s.readU64 (arr + 8 * 4) + 88 + Pfl.capital) + w.readU64 (s.readU64 (arr + 8 * 4) + 88 + Pfl.lockedMm))
        (profitOf w (s.readU64 (arr + 8 * 4))) (s.readU64 (arr + 8 * 17)) (s.readU64 (arr + 8 * 19))
        (s.readU64 (s.readU64 (arr + 8 * 14) + 88 + Req.amount)) minted cost back owedQ owedS dest
        (Holds w (s.readU64 (arr + 8 * 16)) quoteMint (readPubkey s (s.readU64 (arr + 8 * 15) + 8)))
        (Holds w (s.readU64 (arr + 8 * 17)) (readPubkey s (s.readU64 (arr + 8 * 2) + 8))
          (readPubkey s (s.readU64 (arr + 8 * 15) + 8))) := by
      refine ⟨by rw [← least]; exact m.amounts, ?_, ?_, m.finished,
        fun nz => ⟨(m.record nz).1, stays_of (m.record nz).2⟩⟩
      · rcases m.money with ⟨d, o, held⟩ | n
        · rw [name_y 10 (by decide), name_y 15 (by decide), checked.quote] at held
          exact .inl ⟨d, o, above_holds above_w (in' 16 (by decide)) held⟩
        · exact .inr n
      · rcases m.sharesTo with ⟨d, o, held⟩ | n
        · rw [name_y 2 (by decide), name_y 15 (by decide)] at held
          exact .inl ⟨d, o, above_holds above_w (in' 17 (by decide)) held⟩
        · exact .inr n
    -- the comparisons
    obtain ⟨mm, c, u', e1, e2, e3, left, put, raised⟩ := cmp
    have held : y.readU64 (s.readU64 (arr + 8 * 18) + 88 + tokenAmount) =
        w.readU64 (s.readU64 (arr + 8 * 18) + 88 + tokenAmount) := above_data above_w (in' 18 (by decide)) (by decide)
    have free : y.readU64 (vp + Val.capital) = w.readU64 (s.readU64 (arr + 8 * 4) + 88 + Pfl.capital) := by
      rw [values.capital, portfolio_w]
    have ordinary : y.readU64 (vp + Val.ordinary) = w.readU64 (s.readU64 (arr + 8 * 2) + 88 + mintSupply) := by
      rw [values.ordinary, shareMint_w]
    rw [slot_y 18 (by decide)] at e2 left
    rw [slot_y 4 (by decide)] at put
    rw [slot_y 2 (by decide)] at raised
    rw [held] at left
    rw [free] at put
    rw [ordinary] at raised
    have fits : (w.readU64 (s.readU64 (arr + 8 * 2) + 88 + mintSupply)).toNat + minted.toNat < 2 ^ 64 := by
      have total := values.fits
      rw [shareMint_w, vT] at total
      have := after.amounts.whole.2.1
      omega
    have sum (x z : UInt64) (l : x.toNat ≤ (x + z).toNat) : (x + z).toNat = x.toNat + z.toNat := by
      have h1 := x.toNat_lt; have h2 := z.toNat_lt
      rw [UInt64.toNat_add] at l ⊢
      omega
    have sums := sum (w.readU64 (s.readU64 (arr + 8 * 2) + 88 + mintSupply)) (w.readU64 (s.readU64 (arr + 8 * 1) + 88 + Pool.lockedShares))
      (by have q := values.fits; rw [shareMint_w, vT] at q; exact q)
    have equity := sum (w.readU64 (s.readU64 (arr + 8 * 4) + 88 + Pfl.capital)) (w.readU64 (s.readU64 (arr + 8 * 4) + 88 + Pfl.lockedMm))
      (by have q := values.equityFits; rw [portfolio_w, vE] at q; exact q)
    exact ⟨after, ⟨sums, equity⟩, y, mm, c, u', readY, e1, e2, e3, moved left put raised fits⟩

/-! ### No dilution -/

/-- What an executed deposit does to the value behind each share that already exists. `w` holds the values that the program
    reads after fee settlement, `c` is the state that Core's move left and `u` the state that the mint left. `n` is the money
    of the request.

    `V` is what Core's portfolio account of the pool reports in this run: capital plus locked margin. `S` is the supply of
    the share mint plus the pool's locked shares; the program counts no other shares. `R` is the pending profit of the
    eight legs. -/
structure Undiluted (w c u : SvmState) (pool portfolio mint n minted cost : UInt64) : Prop where
  /-- The depositor's shares are `floor(n S / (V + R))`. -/
  floor : minted.toNat = n.toNat * ((w.readU64 (mint + 88 + mintSupply)).toNat + (w.readU64 (pool + 88 + Pool.lockedShares)).toNat) /
    ((w.readU64 (portfolio + 88 + Pfl.capital)).toNat + (w.readU64 (portfolio + 88 + Pfl.lockedMm)).toNat + (profitOf w portfolio).toNat)
  /-- **Value per share does not fall**, whichever part of the pending profit is counted as value: for every `B` up to
      `V + R`, `B (S + minted) <= (B + cost) S`. -/
  priced : ∀ B : Nat,
    B ≤ (w.readU64 (portfolio + 88 + Pfl.capital)).toNat + (w.readU64 (portfolio + 88 + Pfl.lockedMm)).toNat + (profitOf w portfolio).toNat →
    B * ((w.readU64 (mint + 88 + mintSupply)).toNat + (w.readU64 (pool + 88 + Pool.lockedShares)).toNat + minted.toNat) ≤
      (B + cost.toNat) * ((w.readU64 (mint + 88 + mintSupply)).toNat + (w.readU64 (pool + 88 + Pool.lockedShares)).toNat)
  /-- **On the words the accounts hold:** `V S' <= V' S`, with `V'` the capital read after Core's move and `S'` the supply
      read after the mint. Locked margin and locked shares are those read before; the program does not read them again. The
      program does not bound the new capital, so that it did not wrap is a condition. -/
  stored : (w.readU64 (portfolio + 88 + Pfl.capital)).toNat + cost.toNat < 2 ^ 64 →
    ((w.readU64 (portfolio + 88 + Pfl.capital)).toNat + (w.readU64 (portfolio + 88 + Pfl.lockedMm)).toNat) *
        ((u.readU64 (mint + 88 + mintSupply)).toNat + (w.readU64 (pool + 88 + Pool.lockedShares)).toNat) ≤
      ((c.readU64 (portfolio + 88 + Pfl.capital)).toNat + (w.readU64 (portfolio + 88 + Pfl.lockedMm)).toNat) *
        ((w.readU64 (mint + 88 + mintSupply)).toNat + (w.readU64 (pool + 88 + Pool.lockedShares)).toNat)

theorem undiluted {s t w c u : SvmState} {request shareAcc shareEscrow escrow pool portfolio mint n minted cost back owedQ owedS dest : UInt64}
    {hq hs : Prop}
    (m : Minted s t request (w.readU64 (mint + 88 + mintSupply) + w.readU64 (pool + 88 + Pool.lockedShares))
      (w.readU64 (portfolio + 88 + Pfl.capital) + w.readU64 (portfolio + 88 + Pfl.lockedMm)) (profitOf w portfolio) shareAcc shareEscrow
      n minted cost back owedQ owedS dest hq hs)
    (shares : (w.readU64 (mint + 88 + mintSupply) + w.readU64 (pool + 88 + Pool.lockedShares)).toNat =
      (w.readU64 (mint + 88 + mintSupply)).toNat + (w.readU64 (pool + 88 + Pool.lockedShares)).toNat)
    (equity : (w.readU64 (portfolio + 88 + Pfl.capital) + w.readU64 (portfolio + 88 + Pfl.lockedMm)).toNat =
      (w.readU64 (portfolio + 88 + Pfl.capital)).toNat + (w.readU64 (portfolio + 88 + Pfl.lockedMm)).toNat)
    (mv : Moved w c u escrow portfolio mint cost minted) : Undiluted w c u pool portfolio mint n minted cost := by
  have down := m.amounts.rounding.1
  have short := m.amounts.close.1
  have up := m.amounts.rounding.2
  rw [shares, equity] at down short up
  have priced : ∀ B : Nat,
      B ≤ (w.readU64 (portfolio + 88 + Pfl.capital)).toNat + (w.readU64 (portfolio + 88 + Pfl.lockedMm)).toNat + (profitOf w portfolio).toNat →
      B * ((w.readU64 (mint + 88 + mintSupply)).toNat + (w.readU64 (pool + 88 + Pool.lockedShares)).toNat + minted.toNat) ≤
        (B + cost.toNat) * ((w.readU64 (mint + 88 + mintSupply)).toNat + (w.readU64 (pool + 88 + Pool.lockedShares)).toNat) := by
    intro B l
    have part := Nat.mul_le_mul_right minted.toNat l
    rw [Nat.mul_comm (_ + _ + _) minted.toNat] at part
    rw [Nat.mul_add, Nat.add_mul B]
    exact Nat.add_le_add_left (Nat.le_trans part up) _
  refine ⟨(Nat.div_eq_of_lt_le down short).symm, priced, fun small => ?_⟩
  have supply := mv.sharesExact
  have capital := mv.quoteInExact small
  have q := priced _ (Nat.le_add_right _ (profitOf w portfolio).toNat)
  rw [supply, capital, Nat.add_right_comm (w.readU64 (mint + 88 + mintSupply)).toNat]
  rw [Nat.add_right_comm (w.readU64 (portfolio + 88 + Pfl.capital)).toNat cost.toNat]
  exact q

/-- **A deposit does not shrink the shares that exist.** A successful execution of a deposit request either gives no order to
    move the deposited money into the pool's capital and none to mint (it gives fee settlement's calls and the payment back, or the payment
    alone), or what it moves and mints satisfies `Undiluted`: the value behind each share, read in the state `w` of
    `Settles`, does not fall. A change of the market between this transaction and another one is not covered. -/
theorem deposit_no_dilution {arr program count : UInt64} {s : SvmState} (i : Input s arr 21) (own : Near s program)
    (room : 4096 ≤ s.stackSp.toNat)
    (poolShield : Shields s (readPubkey s program) (s.readU64 (arr + 8 * 1)))
    (requestShield : Shields s (readPubkey s program) (s.readU64 (arr + 8 * 14)))
    (keys : AddressesKept s (fun x => ∃ j : UInt64, RunningKey j ∧ x = s.readU64 (arr + 8 * j)))
    (ids : DistinctIds (readPubkey s program))
    (deposit : s.readU8 (s.readU64 (arr + 8 * 14) + 88 + Req.kind) = 0) :
    let a := fun j : UInt64 => s.readU64 (arr + 8 * j)
    let P := fun j : UInt64 => s.readU64 (arr + 8 + 8 * j)
    ∃ l, Runs l (fun _ =>
        (∃ pre back, l = pre ++ paidTo ⟨a 11, a 18, a 10, a 16, a 1, back⟩ (readPubkey s (a 14 + 88 + Req.user)) ∧
          (pre = [] ∨ ∃ q, pre = settleCalls P (arr + 8) q)) ∨
        (∃ q w way vp minted cost back dest owedQuote owedShares y m c u,
          Settles executeDeposit s arr program count q w way vp ∧
          l = settleCalls P (arr + 8) q ++ ([Placed (moves P (a 18) 6 cost)] ++
            ([fun m i => Placed (shares P dest 7 minted) m i ∧ (owedShares = 0 → KeepsOwner s (Placed (moves P (a 18) 6 cost)) (a 17) →
                ownerIn m (a 17) = readPubkey s (a 14 + 88 + Req.user))] ++
              restTo ⟨a 11, a 18, a 10, a 16, a 1, back⟩ (fun m => KeepsOwner s (Placed (moves P (a 18) 6 cost)) (a 16) →
                KeepsOwner s (Placed (shares P dest 7 minted)) (a 16) → ownerIn m (a 16) = readPubkey s (a 14 + 88 + Req.user)))) ∧
          readValues (arr + 8) vp w = .ok () y ∧ recordEnd way owedQuote owedShares y = .ok () m ∧
          moveCollateral (arr + 8) (a 18) 6 cost m = .ok () c ∧ changeShares (arr + 8) dest 7 minted c = .ok () u ∧
          Undiluted w c u (a 1) (a 4) (a 2) (s.readU64 (a 14 + 88 + Req.amount)) minted cost))
      (executeLpRequest arr program count) s := by
  intro a P
  obtain ⟨l, h⟩ := execute_deposit (count := count) i own room poolShield requestShield keys ids deposit
  refine ⟨l, h.1, fun x t e => ?_⟩
  rcases (h.2 x t e).2 with ⟨pre, back, el, -, from_, -⟩ |
    ⟨q, w, way, vp, minted, cost, back, owedQ, owedS, dest, settles, el, m, sums, y, mm, c, u, r1, r2, r3, r4, mv⟩
  · refine .inl ⟨pre, back, el, ?_⟩
    rcases from_ with ⟨none, -⟩ | ⟨q, -, -, -, -, some, -⟩
    · exact .inl none
    · exact .inr ⟨q, some⟩
  · exact .inr ⟨q, w, way, vp, minted, cost, back, dest, owedQ, owedS, y, mm, c, u, settles, el, r1, r2, r3, r4,
      undiluted m sums.1 sums.2 mv⟩

/-- **A successful deposit has made every order.** As far as the machine records calls: when the instruction succeeds, the
    trace has grown by exactly the orders of `l`. So an executed deposit that succeeds has given the move, the mint and the
    payment. What the called programs did with them is not part of it, and a run that fails is taken back by the runtime. -/
theorem deposit_all_made {arr program count : UInt64} {s : SvmState} (i : Input s arr 21) (own : Near s program)
    (room : 4096 ≤ s.stackSp.toNat)
    (poolShield : Shields s (readPubkey s program) (s.readU64 (arr + 8 * 1)))
    (requestShield : Shields s (readPubkey s program) (s.readU64 (arr + 8 * 14)))
    (keys : AddressesKept s (fun x => ∃ j : UInt64, RunningKey j ∧ x = s.readU64 (arr + 8 * j)))
    (ids : DistinctIds (readPubkey s program))
    (deposit : s.readU8 (s.readU64 (arr + 8 * 14) + 88 + Req.kind) = 0) :
    ∃ l, ∀ t, executeLpRequest arr program count s = .ok () t →
      DepositOutcome s arr program count l t ∧ t.cpiTrace.length = s.cpiTrace.length + l.length := by
  obtain ⟨l, h⟩ := execute_deposit (count := count) i own room poolShield requestShield keys ids deposit
  exact ⟨l, fun t e => ⟨(h.2 () t e).2, h.1.count e⟩⟩

end PerpUpG0003.LpRunning
