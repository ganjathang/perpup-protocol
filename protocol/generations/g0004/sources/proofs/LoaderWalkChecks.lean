/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Checks by evaluation for the way of the Register, the Curve and the Wrapper from the loader: which repeated accounts the
  Register's walk and that of the Curve's finalization accept, which entries they list for them, and what the Wrapper's entry point
  says to an `Identity`. These are tests, not proofs. Proved is only that the premise about the size of the input holds of them.
-/
import PerpUpG0004.LoaderChecks
import PerpUpG0004.LoaderCurve
import PerpUpG0004.LoaderRegister
import PerpUpG0004.LoaderWrapperServed

set_option autoImplicit false

namespace PerpUpG0004.LoaderWalkChecks

open LeanSVM LeanSVM.Verify PerpUpG0004.Loader PerpUpG0004.LoaderChecks

/-- What the Register's walk lists for the accounts of an instruction: for each position the entry of the input that it holds, or
    the code of the refusal. The list stands 512 bytes below the top of the stack. -/
def listedBy (accounts : List Pubkey) (alias : UInt64) : List Nat ⊕ UInt64 :=
  let x := asked (accounts.map (·, false)) [] [0] 0
  let arr : UInt64 := UInt64.ofNat (TOP - 512)
  match Register.collect (x.slot 0) arr (UInt64.ofNat accounts.length) alias x.state with
  | .ok _ s => .inl ((List.range accounts.length).map fun i =>
      ((List.range accounts.length).find? fun j => s.readU64 (arr + 8 * UInt64.ofNat i) == x.slot j).getD 99)
  | .err e _ => .inr e

/- Account 5 may repeat account 4, and need not. No other repetition passes, and with 0 none does. -/
#guard listedBy [pool, market, mint, release, self, self] Register.aliasNoLastMarket matches .inl [0, 1, 2, 3, 4, 4]
#guard listedBy [pool, market, mint, release, self, wrapper] Register.aliasNoLastMarket matches .inl [0, 1, 2, 3, 4, 5]
#guard listedBy [pool, market, mint, release, self, release] Register.aliasNoLastMarket matches .inr _
#guard listedBy [pool, market, mint, mint, self, wrapper] Register.aliasNoLastMarket matches .inr _
#guard listedBy [pool, market, mint, release, self, self] Register.noAlias matches .inr _
#guard listedBy [pool, pool, mint] Register.aliasOperatorPays matches .inl [0, 0, 2]
#guard listedBy [pool, market, pool] Register.aliasOperatorPays matches .inr _

/-- Both lists of a finalization for seventeen different accounts and `tail` behind them, each a number that stands for a key. -/
def finalized (tail : List UInt64) : (List Nat × List Nat) ⊕ UInt64 :=
  let accounts : List Pubkey := ((List.range 17).map UInt64.ofNat ++ tail).map fun k => ⟨k, 7, 7, 7⟩
  let x := asked (accounts.map (·, false)) [] [31] 0
  let arr : UInt64 := UInt64.ofNat (TOP - 776)
  let run : SolanaM Unit := do
    Curve.collect (x.slot 0) arr 17 Curve.noAlias
    Curve.collectTail (x.slot 16) arr 17 (UInt64.ofNat accounts.length)
  match run x.state with
  | .ok _ s =>
    let entry (p : UInt64) := ((List.range accounts.length).find? fun j => s.readU64 p == x.slot j).getD 99
    let behind := (List.range tail.length).map fun i => 8 * UInt64.ofNat (17 + i)
    .inl (behind.map fun o => entry (arr + o), behind.map fun o => entry (arr + 264 + o))
  | .err e _ => .inr e

/- A source may repeat any earlier account. The first list has that account, the second has account 0 in its place. -/
#guard finalized [20, 21] matches .inl ([17, 18], [17, 18])
#guard finalized [20, 3, 20] matches .inl ([17, 3, 17], [17, 0, 0])
#guard finalized [0, 22] matches .inl ([0, 18], [0, 18])

/-- The code with which the Wrapper refuses the instruction, or none if it accepts it. -/
def reply (accounts : List (Pubkey × Bool)) (data : List UInt8) : Option UInt64 :=
  match Wrapper.entrypoint ACC_MEM_LO (asked accounts [] data 0).state with
  | .ok _ _ => none
  | .err e _ => some e

open PerpUpG0004.Wrapper in
def commitment : List UInt8 := pubkeyToBytes ⟨COMMITMENT_0, COMMITMENT_1, COMMITMENT_2, COMMITMENT_3⟩

/- `Identity` is accepted with the commitment, and refused with another word, an account, a byte more or as another operation. -/
#guard reply [] (1 :: commitment) == none
#guard reply [] (1 :: pubkeyToBytes self) == some Wrapper.errIdentity
#guard reply [(self, false)] (1 :: commitment) == some Wrapper.errAccounts
#guard reply [] (1 :: commitment ++ [0]) == some Wrapper.errMalformed
#guard reply [] (2 :: commitment) == some Err.invalidInstructionData
#guard reply [] [] == some Wrapper.errMalformed

/-- The premise `Small` holds of every instruction built here with at most 255 accounts and 10,240 bytes of data. -/
theorem asked_small {accounts : List (Pubkey × Bool)} {signers : List Pubkey} {data : List UInt8} {locked : UInt64}
    (few : accounts.length ≤ 255) (short : data.length ≤ 10240) : (asked accounts signers data locked).Small := by
  refine small_of_limits (by unfold asked; rw [List.length_map]; exact few) (fun m l => ?_) short
  have sized (n : Nat) (p : List (UInt64 × List UInt8)) : (written n p).size = n := by simp [written, ByteArray.size]
  unfold Chain.acctOrEmpty
  show (match LoaderChecks.stored locked m.key with | some a => a | none => _).data.size ≤ _
  unfold LoaderChecks.stored
  split
  · rename_i q
    split at q
    · cases q; simp only [sized]; decide
    split at q
    · cases q; simp only [sized]; decide
    split at q
    · cases q; simp only [sized]; decide
    · cases q
  · exact Nat.zero_le _

end PerpUpG0004.LoaderWalkChecks
