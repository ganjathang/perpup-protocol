/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The payment of a redemption to the user's quote account, joined from the program's list of accounts to the order: the
  handler's theorem and the separation of accounts that the entrypoint establishes.
-/
import PerpUpG0003.LpDistinct
import PerpUpG0003.LpRunning

set_option autoImplicit false

namespace PerpUpG0003.LpOwner

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0003.LpHandlers
  PerpUpG0003.Wrapper PerpUpG0003.LpExits PerpUpG0003.LpPool PerpUpG0003.LpRunning PerpUpG0003.LpDistinct

/-- At the order that pays the pool's capital to `dest`: unless `dest` is the pool's deposit escrow `escrow`, the token
    owner of `dest` is `user`, if `lot` holds. -/
def PaysOwner (dest escrow : UInt64) (user : Pubkey) (lot : Prop) (m : UInt64 → UInt8) : Prop :=
  dest ≠ escrow → lot → ownerIn m dest = user

theorem weaker_refl : ∀ l : List Calls, Weaker l l
  | [] => .nil
  | _ :: l => .cons (fun _ _ h => h) (weaker_refl l)

theorem weaker_after (l : List Calls) {k k' : List Calls} (h : Weaker k k') : Weaker (l ++ k) (l ++ k') := by
  induction l with
  | nil => exact h
  | cons _ _ ih => exact .cons (fun _ _ q => q) ih

/-- The keys of two places of the list differ, after the entrypoint collected the accounts, and they still do when the
    slot of the twenty-first account has been filled. -/
theorem keys_apart {s0 mid s : SvmState} {a0 arr count : UInt64} (up : Upward s0 a0 count.toNat)
    (unique : UniqueKeys s0 a0 count.toNat) (i : Input s arr 21) (counted : count = 20 ∨ count = 21)
    (collected : collectPaired a0 arr count executeAliases s0 = .ok () mid)
    (entry : s = if count = 21 then mid else mid.writeU64 (arr + 8 * 20) (mid.readU64 (arr + 8 * 14)))
    (j k : UInt64) (lj : j.toNat < 20) (lk : k.toNat < 20) (other : j ≠ k) (pair : ¬ (j = 15 ∧ k = 0))
    (pair' : ¬ (j = 0 ∧ k = 15)) :
    readPubkey s (s.readU64 (arr + 8 * j) + 8) ≠ readPubkey s (s.readU64 (arr + 8 * k) + 8) := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have fits := i.high
  have low20 : 20 ≤ count.toNat ∧ count.toNat ≤ 21 := by rcases counted with rfl | rfl <;> decide
  have fit : arr.toNat + 8 * count.toNat ≤ ACC_MEM_LO.toNat := by omega
  have different := execute_apart up fit (by omega) (by omega) collected j k (by omega) (by omega) other pair pair'
  have keys := keys_distinct up sound_execute fit (by omega) collected unique j k (by omega) (by omega) different
  -- the second write changes only the slot of the twenty-first account
  have write : (∀ m : UInt64, m.toNat < 20 → s.readU64 (arr + 8 * m) = mid.readU64 (arr + 8 * m)) ∧
      ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s.mem x = mid.mem x := by
    by_cases full : count = 21
    · rw [ite_eq_left full] at entry
      subst entry
      exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    · rw [ite_eq_right full] at entry
      subst entry
      have w := slot_write (u := mid) (arr := arr) (i := 20) (count := 21) (v := mid.readU64 (arr + 8 * 14))
        (show arr.toNat + 8 * (21 : UInt64).toNat ≤ ACC_MEM_LO.toNat from fits) (by decide)
      refine ⟨fun m l => w.2.1 m (Nat.lt_trans l (by decide)) fun e => ?_, w.2.2⟩
      rw [e] at l
      exact absurd l (by decide)
  have name (m : UInt64) (l : m.toNat < 20) :
      readPubkey s (s.readU64 (arr + 8 * m) + 8) = readPubkey mid (mid.readU64 (arr + 8 * m) + 8) := by
    have account := i.acc m (Nat.lt_trans l (by decide))
    rw [← write.1 m l]
    have low := account.1
    have high := account.2
    have e : (s.readU64 (arr + 8 * m) + 8).toNat = (s.readU64 (arr + 8 * m)).toNat + 8 := plus (by simp; omega)
    exact key_same (by omega) fun y y1 _ => write.2 y (by omega)
  rw [name j lj, name k lk]
  exact keys

/-- **A redemption, from the program's list of accounts to the payment**: the entrypoint collects the `count` accounts from
    `s0`, fills the twenty-first slot with account 14 where there are twenty, and runs `ExecuteLpRequest` in `s`. Every
    successful run makes exactly the calls of the list, and where the pool's capital is paid to another account than the
    deposit escrow (18), which is then the user's quote account (16), the token owner of that account at the order is the
    user stored in the request. Besides the assumptions of `execute_redemption`: a call that is not handed account 16
    keeps its token owner (`hands`; the built-in programs do, `keepsOwner_builtin`), two entries of the input that are not repeats have different
    keys (`UniqueKeys`), and the walk over the accounts goes upwards (`Upward`). -/
theorem execute_redemption_owner {arr program count a0 : UInt64} {s0 mid s : SvmState} (up : Upward s0 a0 count.toNat)
    (unique : UniqueKeys s0 a0 count.toNat) (counted : count = 20 ∨ count = 21)
    (collected : collectPaired a0 arr count executeAliases s0 = .ok () mid)
    (entry : s = if count = 21 then mid else mid.writeU64 (arr + 8 * 20) (mid.readU64 (arr + 8 * 14)))
    (i : Input s arr 21) (own : Near s program) (room : 4096 ≤ s.stackSp.toNat)
    (poolShield : Shields s (readPubkey s program) (s.readU64 (arr + 8 * 1)))
    (requestShield : Shields s (readPubkey s program) (s.readU64 (arr + 8 * 14)))
    (keys : AddressesKept s (fun x => ∃ j : UInt64, RunningKey j ∧ x = s.readU64 (arr + 8 * j)))
    (ids : DistinctIds (readPubkey s program))
    (burns : BurnSupply s (shares (fun j => s.readU64 (arr + 8 + 8 * j)) (s.readU64 (arr + 8 * 19)) 8
      (s.readU64 (s.readU64 (arr + 8 * 14) + 88 + Req.amount))) (s.readU64 (arr + 8 * 2)))
    (redemption : s.readU8 (s.readU64 (arr + 8 * 14) + 88 + Req.kind) ≠ 0)
    (hands : KeepsOwner s (Unhanded (s.readU64 (arr + 8 * 16))) (s.readU64 (arr + 8 * 16))) :
    ∃ l, Runs l (fun t => Accepted s arr program ∧
      OutcomeWith (fun dest lot => PaysOwner dest (s.readU64 (arr + 8 * 18))
        (readPubkey s (s.readU64 (arr + 8 * 14) + 88 + Req.user)) lot) s arr program count l t)
      (executeLpRequest arr program count) s := by
  obtain ⟨l, run⟩ := execute_redemption (count := count) i own room poolShield requestShield keys ids burns redemption
  by_cases ends : ∃ a t, executeLpRequest arr program count s = .ok a t
  case neg => exact ⟨l, run.1, fun a t e => absurd ⟨a, t, e⟩ ends⟩
  obtain ⟨a, t, e⟩ := ends
  have only {a' : Unit} {t' : SvmState} (e' : executeLpRequest arr program count s = .ok a' t') : t' = t := by
    rw [e] at e'; cases e'; rfl
  obtain ⟨accepted, out⟩ := run.2 a t e
  rcases out with back | ⟨q, w, way, vp, x, pay, dest, settles, el, priced, lot⟩
  · exact ⟨l, run.1, fun a' t' e' => by rw [only e']; exact ⟨accepted, .inl back⟩⟩
  have pool : s.readU64 (arr + 8 + 8 * Blk.pool) = s.readU64 (arr + 8 * 1) := by simp only [shift]; rfl
  have mint : s.readU64 (arr + 8 + 8 * Blk.shareMint) = s.readU64 (arr + 8 * 2) := by simp only [shift]; rfl
  have weaker : Weaker l (settleCalls (fun j => s.readU64 (arr + 8 + 8 * j)) (arr + 8) q ++
      (Placed (shares (fun j => s.readU64 (arr + 8 + 8 * j)) (s.readU64 (arr + 8 * 19)) 8
          (s.readU64 (s.readU64 (arr + 8 * 14) + 88 + Req.amount))) ::
        payoutTo (fun j => s.readU64 (arr + 8 + 8 * j)) dest pay
          (PaysOwner dest (s.readU64 (arr + 8 * 18)) (readPubkey s (s.readU64 (arr + 8 * 14) + 88 + Req.user))
            (s.readU64 (s.readU64 (arr + 8 * 14) + 88 + Req.amount) - x ≠ 0 →
              Shields s (readPubkey s program) (s.readU64 (arr + 8 * 20)))))) := by
    rw [el]
    refine weaker_after _ (.cons (fun _ _ h => h) ?_)
    unfold payoutTo
    by_cases nothing : pay = 0
    · simp only [ite_eq_left nothing]; exact .nil
    simp only [ite_eq_right nothing]
    refine .cons (fun m _ h => ⟨h.1, fun notEscrow locked => ?_⟩) .nil
    have quote : dest = s.readU64 (arr + 8 * 16) := by
      rcases priced.dest with ⟨d, -⟩ | ⟨d, -⟩ | z
      · exact d
      · exact absurd d notEscrow
      · exact absurd z nothing
    refine h.2 notEscrow locked ?_
    have apart (j : UInt64) (lj : j.toNat < 20) (other : j ≠ 16) (pair : j ≠ 15) (pair' : j ≠ 0) :=
      keys_apart up unique i counted collected entry j 16 lj (by decide) other (fun h => pair h.1) (fun h => pair' h.1)
    have account (j : UInt64) (k : readPubkey s (s.readU64 (arr + 8 * j) + 8) ≠ readPubkey s (s.readU64 (arr + 8 * 16) + 8)) :
        s.readU64 (arr + 8 * j) ≠ s.readU64 (arr + 8 * 16) := fun e => k (by rw [e])
    rw [quote]
    exact keeps_shares hands (account 19 (apart 19 (by decide) (by decide) (by decide) (by decide)))
      (by rw [mint]; exact account 2 (apart 2 (by decide) (by decide) (by decide) (by decide)))
      (by rw [pool]; exact account 1 (apart 1 (by decide) (by decide) (by decide) (by decide)))
  refine ⟨_, makes_weaker run.1 weaker, fun a' t' e' => ?_⟩
  rw [only e']
  exact ⟨accepted, .inr ⟨q, w, way, vp, x, pay, dest, settles, rfl, priced, lot⟩⟩

end PerpUpG0003.LpOwner
