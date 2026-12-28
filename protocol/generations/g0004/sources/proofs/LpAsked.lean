/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  `RequestDeposit` and `RequestRedeem` pass by the locked shares. An accepted run raises a counter of the pool, creates the
  request, sends the user's asset into an escrow of the pool and writes the request. `RequestRedeem` also creates the lot that a
  redemption may lock shares in, unless the request excludes it. This lot has the mark of a lot and no share: the Wrapper does
  not write the word of its shares, so that it is zero rests on the System program (`Zeroes`).
-/
import PerpUpG0004.Wrapper.LpRequest
import PerpUpG0004.LpTerminal

set_option autoImplicit false

namespace PerpUpG0004.LpAsked

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0004.Wrapper
open PerpUpG0004.LpSteps PerpUpG0004.LpFeeCalls PerpUpG0004.LpFeesSettled PerpUpG0004.LpCohortCalls PerpUpG0004.LpPassing
open PerpUpG0004.LpTerminal (sent_from small)
open PerpUpG0004.LpCollected (role)
open PerpUpG0004.LpCreated (Lets create_within)
open PerpUpG0004.LpBank (nameOf)
open PerpUpG0004.LpRedeemed (Heading heading_of)
open PerpUpG0004.CallRules (KeyApart)
open PerpUpG0004.CallFrame (Housed Same Spaced Lengths Slots housed_slots LockMark stored64 stored32 copy_wrote)

/-! ### A transfer that a user signs -/

/-- Four entries of the list of accounts. -/
theorem four_entries {b x y z a : UInt64} {w1 g1 w2 g2 w3 g3 w4 g4 : UInt8} {o1 o2 o3 o4 : Unit} {s s1 s2 s3 u : SvmState}
    (room : b.toNat + 344 < 2 ^ 64) (m1 : writeMeta (b + 40) x w1 g1 s = .ok o1 s1)
    (m2 : writeMeta (b + 56) y w2 g2 s1 = .ok o2 s2) (m3 : writeMeta (b + 72) z w3 g3 s2 = .ok o3 s3)
    (m4 : writeMeta (b + 88) a w4 g4 s3 = .ok o4 u) :
    (Entry u (b + 40) (x + 8) w1 g1 ∧ Entry u (b + 56) (y + 8) w2 g2 ∧ Entry u (b + 72) (z + 8) w3 g3 ∧
      Entry u (b + 88) (a + 8) w4 g4) ∧ Wrote (b.toNat + 40) 64 s u := by
  have ad (o : UInt64) (n : Nat) (e : o.toNat = n) (l : n ≤ 343) : (b + o).toNat = b.toNat + n := by rw [← e]; exact plus (by omega)
  have n1 := ad 40 40 rfl (by decide); have n2 := ad 56 56 rfl (by decide); have n3 := ad 72 72 rfl (by decide)
  have n4 := ad 88 88 rfl (by decide)
  have k1 := entry_ok m1 (by omega); have k2 := entry_ok m2 (by omega); have k3 := entry_ok m3 (by omega)
  have k4 := entry_ok m4 (by omega)
  have t3 := k3.2.touched.trans k4.2.touched
  have t2 := k2.2.touched.trans t3
  exact ⟨⟨k1.1.keep t2 (by omega) fun x h => by omega, k2.1.keep t3 (by omega) fun x h => by omega,
    k3.1.keep k4.2.touched (by omega) fun x h => by omega, k4.1⟩, (k1.2.touched.trans t2).wrote fun x h => by omega⟩

/-- Four descriptions of accounts. -/
theorem four_infos {b x y z a : UInt64} {o1 o2 o3 o4 : Unit} {s s1 s2 s3 u : SvmState} (room : b.toNat + 344 < 2 ^ 64)
    (i1 : writeAccountInfo (b + 104) x s = .ok o1 s1) (i2 : writeAccountInfo (b + 160) y s1 = .ok o2 s2)
    (i3 : writeAccountInfo (b + 216) z s2 = .ok o3 s3) (i4 : writeAccountInfo (b + 272) a s3 = .ok o4 u) :
    (u.readU64 (b + 104 + 8) = x + 72 ∧ u.readU64 (b + 160 + 8) = y + 72 ∧ u.readU64 (b + 216 + 8) = z + 72 ∧
      u.readU64 (b + 272 + 8) = a + 72) ∧ Wrote (b.toNat + 104) 224 s u := by
  have ad (o : UInt64) (n : Nat) (e : o.toNat = n) (l : n ≤ 343) : (b + o).toNat = b.toNat + n := by rw [← e]; exact plus (by omega)
  have n5 := ad 104 104 rfl (by decide); have n6 := ad 160 160 rfl (by decide); have n7 := ad 216 216 rfl (by decide)
  have n8 := ad 272 272 rfl (by decide)
  have o1 : (b + 104 + 8).toNat = b.toNat + 112 := by rw [UInt64.add_assoc]; exact ad 112 112 rfl (by decide)
  have o2 : (b + 160 + 8).toNat = b.toNat + 168 := by rw [UInt64.add_assoc]; exact ad 168 168 rfl (by decide)
  have o3 : (b + 216 + 8).toNat = b.toNat + 224 := by rw [UInt64.add_assoc]; exact ad 224 224 rfl (by decide)
  have h1 := info_ok i1 (by omega); have h2 := info_ok i2 (by omega); have h3 := info_ok i3 (by omega)
  have h4 := info_ok i4 (by omega)
  have t3 := h3.2.touched.trans h4.2.touched
  have t2 := h2.2.touched.trans t3
  exact ⟨⟨t2.word h1.1 (by omega) fun x h => by omega, t3.word h2.1 (by omega) fun x h => by omega,
    h4.2.touched.word h3.1 (by omega) fun x h => by omega, h4.1⟩, (h1.2.touched.trans t2).wrote fun x h => by omega⟩

/-- Entries, descriptions and the head of the call, as a transfer lays them out in its block. -/
theorem four_seats {b x y z a program data len : UInt64} {w1 g1 w2 g2 w3 g3 w4 g4 : UInt8} {o1 o2 o3 o4 o5 o6 o7 o8 o9 : Unit}
    {s s3 s4 s5 s6 s7 s8 s9 s10 u : SvmState} (room : b.toNat + 344 < 2 ^ 64)
    (m1 : writeMeta (b + 40) x w1 g1 s = .ok o1 s3) (m2 : writeMeta (b + 40 + 16) y w2 g2 s3 = .ok o2 s4)
    (m3 : writeMeta (b + 40 + 32) z w3 g3 s4 = .ok o3 s5) (m4 : writeMeta (b + 40 + 48) a w4 g4 s5 = .ok o4 s6)
    (i1 : writeAccountInfo (b + 104) x s6 = .ok o5 s7) (i2 : writeAccountInfo (b + 104 + 56) y s7 = .ok o6 s8)
    (i3 : writeAccountInfo (b + 104 + 112) z s8 = .ok o7 s9) (i4 : writeAccountInfo (b + 104 + 168) a s9 = .ok o8 s10)
    (hd : writeInstruction b (program + 8) (b + 40) 4 data len s10 = .ok o9 u) :
    Rows u (b + 40) (b + 104) [(x, w1, g1), (y, w2, g2), (z, w3, g3), (a, w4, g4)] ∧ Wrote b.toNat 344 s u ∧
      Head u b (program + 8) (b + 40) 4 data len := by
  have j (p q : UInt64) (r : UInt64) (e : p + q = r) : b + p + q = b + r := by rw [UInt64.add_assoc, e]
  rw [j 40 16 56 rfl] at m2
  rw [j 40 32 72 rfl] at m3
  rw [j 40 48 88 rfl] at m4
  rw [j 104 56 160 rfl] at i2
  rw [j 104 112 216 rfl] at i3
  rw [j 104 168 272 rfl] at i4
  have ad (o : UInt64) (n : Nat) (e : o.toNat = n) (l : n ≤ 343) : (b + o).toNat = b.toNat + n := by rw [← e]; exact plus (by omega)
  have n1 := ad 40 40 rfl (by decide); have n2 := ad 56 56 rfl (by decide); have n3 := ad 72 72 rfl (by decide)
  have n4 := ad 88 88 rfl (by decide)
  have e1 (p : UInt64) (n : Nat) (h : (p + 8).toNat = n) (l : n ≤ 320) : (b + p + 8).toNat = b.toNat + n := by
    rw [UInt64.add_assoc]; exact ad _ n h (by omega)
  have o1 := e1 104 112 rfl (by decide); have o2 := e1 160 168 rfl (by decide)
  have o3 := e1 216 224 rfl (by decide); have o4 := e1 272 280 rfl (by decide)
  obtain ⟨⟨k1, k2, k3, k4⟩, w1⟩ := four_entries room m1 m2 m3 m4
  obtain ⟨⟨h1, h2, h3, h4⟩, w2⟩ := four_infos room i1 i2 i3 i4
  obtain ⟨head, w3⟩ := head_ok hd (by omega)
  have t := w2.touched.trans w3.touched
  have c := w3.touched
  refine ⟨⟨⟨k1.keep t (by omega) fun x h => by omega, c.word h1 (by omega) fun x h => by omega⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
    ⟨?_, ?_⟩, trivial⟩, (w1.touched.trans t).wrote fun x h => by omega, head⟩
  · rw [j 40 16 56 rfl]; exact k2.keep t (by omega) fun x h => by omega
  · rw [j 104 56 160 rfl]; exact c.word h2 (by omega) fun x h => by omega
  · rw [j 40 16 56 rfl, j 56 16 72 rfl]; exact k3.keep t (by omega) fun x h => by omega
  · rw [j 104 56 160 rfl, j 160 56 216 rfl]; exact c.word h3 (by omega) fun x h => by omega
  · rw [j 40 16 56 rfl, j 56 16 72 rfl, j 72 16 88 rfl]; exact k4.keep t (by omega) fun x h => by omega
  · rw [j 104 56 160 rfl, j 160 56 216 rfl, j 216 56 272 rfl]; exact c.word h4 (by omega) fun x h => by omega

/-- The library's transfer, whose body is private: the same steps. -/
def transferBody (token accounts amount : UInt64) (decimals : UInt8) (signers : UInt64) : SolanaM Unit := do
  let source ← loadU64 accounts 0
  let mint ← loadU64 accounts 8
  let dest ← loadU64 accounts 16
  let authority ← loadU64 accounts 24
  let b ← stackAlloc 344
  storeU8 (b + 328) 0 12
  storeU64 (b + 328) 1 amount
  storeU8 (b + 328) 9 decimals
  writeMeta (b + 40) source 1 0
  writeMeta (b + 40 + 16) mint 0 0
  writeMeta (b + 40 + 32) dest 1 0
  writeMeta (b + 40 + 48) authority 0 1
  writeAccountInfo (b + 104) source
  writeAccountInfo (b + 104 + 56) mint
  writeAccountInfo (b + 104 + 112) dest
  writeAccountInfo (b + 104 + 168) authority
  writeInstruction b (AccountView.keyPtr token) (b + 40) 4 (b + 328) 10
  let rc ← sysInvokeSignedC b (b + 104) 4 signers (if signers == 0 then 0 else 1)
  SolanaM.require (rc == 0) rc

/-- The four accounts of the transfer, stored in the words at `p`. -/
theorem four_words {p x y z a : UInt64} {o1 o2 o3 o4 : Unit} {s s1 s2 s3 t : SvmState} (w : p.toNat + 32 < 2 ^ 64)
    (p1 : storeU64 p 0 x s = .ok o1 s1) (p2 : storeU64 p 8 y s1 = .ok o2 s2) (p3 : storeU64 p 16 z s2 = .ok o3 s3)
    (p4 : storeU64 p 24 a s3 = .ok o4 t) : Wrote p.toNat 32 s t ∧ settingOf t = settingOf s ∧ t.readU64 (p + 0) = x ∧
      t.readU64 (p + 8) = y ∧ t.readU64 (p + 16) = z ∧ t.readU64 (p + 24) = a := by
  have n32 : (32 : UInt64).toNat = 32 := rfl
  have ad (o : UInt64) (l : o.toNat ≤ 24) : (p + o).toNat = p.toNat + o.toNat := plus (by omega)
  have a0 : (p + 0).toNat = p.toNat := by rw [UInt64.add_zero]
  have a8 : (p + 8).toNat = p.toNat + 8 := ad 8 (by decide)
  have a16 : (p + 16).toNat = p.toNat + 16 := ad 16 (by decide)
  have a24 : (p + 24).toNat = p.toNat + 24 := ad 24 (by decide)
  have w1 := stored64 p1 (by omega); have w2 := stored64 p2 (by omega)
  have w3 := stored64 p3 (by omega); have w4 := stored64 p4 (by omega)
  refine ⟨((w1.wide (by omega) (by omega)).also (w2.wide (by omega) (by omega))).also
      ((w3.wide (by omega) (by omega)).also (w4.wide (by omega) (by omega))),
    (setting_ok p4).trans <| (setting_ok p3).trans <| (setting_ok p2).trans (setting_ok p1), ?_, ?_, ?_, ?_⟩
  · rw [w4.r64 (by omega) (by omega), w3.r64 (by omega) (by omega), w2.r64 (by omega) (by omega), store64_ok.mp p1]
    exact SvmState.readU64_writeU64_same ..
  · rw [w4.r64 (by omega) (by omega), w3.r64 (by omega) (by omega), store64_ok.mp p2]
    exact SvmState.readU64_writeU64_same ..
  · rw [w4.r64 (by omega) (by omega), store64_ok.mp p3]
    exact SvmState.readU64_writeU64_same ..
  · rw [store64_ok.mp p4]
    exact SvmState.readU64_writeU64_same ..

/-- The three fields of the data: the number of the instruction, the amount and the decimals. -/
theorem data_laid {b amount : UInt64} {n d : UInt8} {o1 o2 o3 : Unit} {s s1 s2 t : SvmState} (w : b.toNat + 344 < 2 ^ 64)
    (d1 : storeU8 (b + 328) 0 n s = .ok o1 s1) (d2 : storeU64 (b + 328) 1 amount s1 = .ok o2 s2)
    (d3 : storeU8 (b + 328) 9 d s2 = .ok o3 t) : Wrote b.toNat 344 s t := by
  have n7 : (b + 328).toNat = b.toNat + 328 := plus (n := 328) (by simp; omega)
  have n8 : (b + 328 + 1).toNat = b.toNat + 329 := by rw [UInt64.add_assoc]; exact plus (n := 329) (by simp; omega)
  have n9 : (b + 328 + 9).toNat = b.toNat + 337 := by rw [UInt64.add_assoc]; exact plus (n := 337) (by simp; omega)
  have v1 : Wrote b.toNat 344 s s1 := by
    have x := store8_ok.mp d1
    rw [UInt64.add_zero] at x
    rw [x]; exact (wrote8 _).wide (by omega) (by omega)
  have v3 : Wrote b.toNat 344 s2 t := by rw [store8_ok.mp d3]; exact (wrote8 _).wide (by omega) (by omega)
  exact (v1.also ((stored64 d2 (by omega)).wide (by omega) (by omega))).also v3

/-- An accepted transfer is one call that keeps what `Sent` says. The order names `authority` as signer, and no address of the
    Wrapper signs with it. `Sent` bounds what the call may change; it does not say what data the call has, nor the balances
    afterwards. -/
theorem checked_sent {token source mint dest authority amount : UInt64} {decimals : UInt8} {s t : SvmState}
    (h : tokenTransferChecked token source mint dest authority amount decimals s = .ok () t) (room : 376 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (a1 : Account source) (a2 : Account mint) (a3 : Account dest)
    (a4 : Account authority) : Sent 376 (transfers token source mint dest authority amount) s t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  unfold tokenTransferChecked at h
  obtain ⟨p, z0, al, h⟩ := bind_ok.mp h
  obtain ⟨_, z1, p1, h⟩ := bind_ok.mp h
  obtain ⟨_, z2, p2, h⟩ := bind_ok.mp h
  obtain ⟨_, z3, p3, h⟩ := bind_ok.mp h
  obtain ⟨_, z4, p4, h⟩ := bind_ok.mp h
  have h : transferBody token p amount decimals 0 z4 = .ok () t := h
  obtain ⟨e, sp, us⟩ := alloc_ok al (by decide) (by simp; omega)
  have n32 : (32 : UInt64).toNat = 32 := rfl
  have n344 : (344 : UInt64).toNat = 344 := rfl
  obtain ⟨w, set4, r1, r2, r3, r4⟩ := four_words (by omega) p1 p2 p3 p4
  have u4 : Uses 32 s z4 := us.wrote w (by omega)
  have sp4 := congrArg UInt64.toNat (w.sp.trans sp)
  replace set4 := set4.trans (setting_ok al)
  clear p1 p2 p3 p4 al us w
  unfold transferBody at h
  have h := past_load h
  have h := past_load h
  have h := past_load h
  have h := past_load h
  rw [r1, r2, r3, r4] at h
  obtain ⟨b, s0, al, h⟩ := bind_ok.mp h
  obtain ⟨_, s1, d1, h⟩ := bind_ok.mp h
  obtain ⟨_, s2, d2, h⟩ := bind_ok.mp h
  obtain ⟨_, s3, d3, h⟩ := bind_ok.mp h
  obtain ⟨_, _, m1, h⟩ := bind_ok.mp h
  obtain ⟨_, _, m2, h⟩ := bind_ok.mp h
  obtain ⟨_, _, m3, h⟩ := bind_ok.mp h
  obtain ⟨_, _, m4, h⟩ := bind_ok.mp h
  obtain ⟨_, _, i1, h⟩ := bind_ok.mp h
  obtain ⟨_, _, i2, h⟩ := bind_ok.mp h
  obtain ⟨_, _, i3, h⟩ := bind_ok.mp h
  obtain ⟨_, _, i4, h⟩ := bind_ok.mp h
  obtain ⟨_, u, hd, h⟩ := bind_ok.mp h
  obtain ⟨e', -, us⟩ := alloc_ok al (by decide) (by omega)
  have set : settingOf u = settingOf s := (setting_ok hd).trans <| (setting_ok i4).trans <| (setting_ok i3).trans <|
    (setting_ok i2).trans <| (setting_ok i1).trans <| (setting_ok m4).trans <| (setting_ok m3).trans <|
    (setting_ok m2).trans <| (setting_ok m1).trans <| (setting_ok d3).trans <| (setting_ok d2).trans <|
    (setting_ok d1).trans <| (setting_ok al).trans set4
  have fit : b.toNat + 344 < 2 ^ 64 := by omega
  have v := data_laid fit d1 d2 d3
  obtain ⟨rows, v4, head⟩ := four_seats fit m1 m2 m3 m4 i1 i2 i3 i4 hd
  have use : Uses 376 s u := (u4.trans us).wrote (v.also v4) (by omega)
  exact (LpCreated.raw_runs (o := transfers token source mint dest authority amount)
      (data := fun _ _ => True) use set (by omega) top rows head rfl trivial
    (by simp [transfers]) (by
    simp only [transfers, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨a1, a2, a3, a4⟩)).2 _ _ h

/-! ### What a request is made of, on the stack -/

/-- The words of the block by their place in it (`Ask`): the accounts, of which the System program and the user's two token
    accounts are at the positions `sys`, `quote` and `share`, the program's id, and for every other place the value of `said`. -/
def asks (s : SvmState) (arr sys quote share program : UInt64) (said : UInt64 → UInt64) (o : UInt64) : UInt64 :=
  if o = Ask.user then role s arr 0 else if o = Ask.pool then role s arr 1 else if o = Ask.request then role s arr 4
  else if o = Ask.system then role s arr sys else if o = Ask.quoteAcc then role s arr quote
  else if o = Ask.shareAcc then role s arr share else if o = Ask.program then program else said o

/-- What the data of a `RequestDeposit` say, by the place in the block. -/
def depositSays (s : SvmState) (data o : UInt64) : UInt64 :=
  if o = Ask.amount then s.readU64 (data + 1) else if o = Ask.minOut then s.readU64 (data + 9)
  else if o = Ask.nonce then (s.readU32 (data + 17)).toUInt64 else if o = Ask.kind then kindDeposit else 0

/-- What the data of a `RequestRedeem` say, by the place in the block. -/
def redeemSays (s : SvmState) (data o : UInt64) : UInt64 :=
  if o = Ask.amount then s.readU64 (data + 1) else if o = Ask.minOut then s.readU64 (data + 9)
  else if o = Ask.nonce then (s.readU32 (data + 22)).toUInt64 else if o = Ask.kind then kindRedemption
  else if o = Ask.flags then (s.readU8 (data + 17)).toUInt64 else if o = Ask.lot then (s.readU32 (data + 18)).toUInt64
  else s.readU64 (data + 26)

/-- The words of the block that later steps read, but for slot, time, bump and funding of the request. -/
abbrev noted : List UInt64 := [Ask.maxForfeit, Ask.lot, Ask.flags, Ask.kind, Ask.nonce, Ask.system, Ask.shareAcc, Ask.quoteAcc,
  Ask.minOut, Ask.amount, Ask.program, Ask.request, Ask.pool, Ask.user]

/-- Those of them that are accounts or the program's id. -/
abbrev seated : List UInt64 := [Ask.system, Ask.shareAcc, Ask.quoteAcc, Ask.program, Ask.request, Ask.pool, Ask.user]

variable {said : UInt64 → UInt64}

/-- A word at `o` lies in the block and beside the words at the offsets `m`. -/
def beside (o : UInt64) (m : List UInt64) : Bool :=
  Nat.ble (o.toNat + 8) 144 && m.all fun x => Nat.ble (x.toNat + 8) o.toNat || Nat.ble (o.toNat + 8) x.toNat

theorem beside_is {o : UInt64} {m : List UInt64} (h : beside o m = true) :
    o.toNat + 8 ≤ 144 ∧ ∀ x ∈ m, x.toNat + 8 ≤ o.toNat ∨ o.toNat + 8 ≤ x.toNat := by
  simp only [beside, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Nat.ble_eq] at h
  exact h

section
variable {s : SvmState} {arr sys quote share program : UInt64}
theorem asks_user : role s arr 0 = asks s arr sys quote share program said Ask.user := rfl
theorem asks_pool : role s arr 1 = asks s arr sys quote share program said Ask.pool := rfl
theorem asks_request : role s arr 4 = asks s arr sys quote share program said Ask.request := rfl
theorem asks_system : role s arr sys = asks s arr sys quote share program said Ask.system := rfl
theorem asks_quote : role s arr quote = asks s arr sys quote share program said Ask.quoteAcc := rfl
theorem asks_share : role s arr share = asks s arr sys quote share program said Ask.shareAcc := rfl
theorem asks_program : program = asks s arr sys quote share program said Ask.program := rfl
end

/-- The words at the offsets `m` of the block at `b` are those of `f`. The block lies in used stack. -/
structure Note (f : UInt64 → UInt64) (b : UInt64) (z : SvmState) (m : List UInt64) : Prop where
  low : z.stackSp.toNat ≤ b.toNat
  high : b.toNat + 144 ≤ ACC_MEM_LO.toNat
  words : ∀ o ∈ m, o.toNat + 8 ≤ 144 ∧ z.readU64 (b + o) = f o

section
variable {f : UInt64 → UInt64} {b : UInt64} {s z t y : SvmState} {m : List UInt64} {j k : Nat}

theorem Note.ran (h : Note f b z m) (r : Ran k z t) : Note f b t m := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := h.low; have h2 := h.high
  refine ⟨Nat.le_trans r.low h.low, h.high, fun o i => ⟨(h.words o i).1, ?_⟩⟩
  have l := (h.words o i).1
  have e : (b + o).toNat = b.toNat + o.toNat := plus (by omega)
  exact (r.r64 (by omega) (by omega)).trans (h.words o i).2

/-- The block is being filled: `k` bytes of new stack since `s`. -/
structure Fill (s : SvmState) (f : UInt64 → UInt64) (b : UInt64) (k : Nat) (z : SvmState) (m : List UInt64) : Prop where
  uses : Uses k s z
  setting : settingOf z = settingOf s
  note : Note f b z m
  top : b.toNat + 144 ≤ s.stackSp.toNat

theorem Fill.step (h : Fill s f b k z m) (u : Uses j z t) (e : settingOf t = settingOf z) : Fill s f b (k + j) t m :=
  ⟨h.uses.trans u, e.trans h.setting, h.note.ran u.ran, h.top⟩

/-- A word that is stored at another offset. -/
theorem Fill.put (h : Fill s f b k z m) {o v : UInt64} {u : Unit} (run : storeU64 b o v z = .ok u t)
    (d : beside o m = true) :
    Fill s f b k t m ∧ t.readU64 (b + o) = v := by
  replace d := beside_is d
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := h.note.low; have h2 := h.note.high; have h3 := h.top
  have ad (o : UInt64) (l : o.toNat + 8 ≤ 144) : (b + o).toNat = b.toNat + o.toNat := plus (by omega)
  have eo := ad o d.1
  have w := stored64 run (by omega)
  refine ⟨⟨h.uses.wrote w (by omega), (setting_ok run).trans h.setting, ⟨by rw [w.sp]; exact h1, h2, fun x i => ?_⟩, h3⟩, ?_⟩
  · obtain ⟨l, e⟩ := h.note.words x i
    have ex := ad x l
    have q := d.2 x i
    exact ⟨l, (w.r64 (by omega) (by omega)).trans e⟩
  · rw [store64_ok.mp run]; exact SvmState.readU64_writeU64_same ..

/-- One that is noted. -/
theorem Fill.add (h : Fill s f b k z m) {o v : UInt64} {u : Unit} (run : storeU64 b o v z = .ok u t)
    (d : beside o m = true) (e : v = f o) : Fill s f b k t (o :: m) := by
  obtain ⟨g, r⟩ := h.put run d
  refine ⟨g.uses, g.setting, ⟨g.note.low, g.note.high, fun x i => ?_⟩, g.top⟩
  rcases List.mem_cons.mp i with rfl | i
  · exact ⟨(beside_is d).1, r.trans e⟩
  · exact g.note.words x i

/-- The block with the words `m`, and with the words `l` if `Q` holds. -/
structure Both (Q : Prop) (s : SvmState) (f : UInt64 → UInt64) (b : UInt64) (k : Nat) (z : SvmState) (m l : List UInt64) :
    Prop where
  some : Fill s f b k z m
  all : Q → Fill s f b k z l

variable {Q : Prop} {l : List UInt64}

/-- A word that is noted only if `Q` holds. -/
theorem Both.say (h : Both Q s f b k z m l) {o v : UInt64} {u : Unit} (run : storeU64 b o v z = .ok u t)
    (d : beside o m = true) (d' : beside o l = true) (e : Q → v = f o) : Both Q s f b k t m (o :: l) :=
  ⟨(h.some.put run d).1, fun q => (h.all q).add run d' (e q)⟩

/-- One that is noted in any case. -/
theorem Both.add (h : Both Q s f b k z m l) {o v : UInt64} {u : Unit} (run : storeU64 b o v z = .ok u t)
    (d : beside o m = true) (d' : beside o l = true) (e : v = f o) : Both Q s f b k t (o :: m) (o :: l) :=
  ⟨h.some.add run d e, fun q => (h.all q).add run d' e⟩

theorem Both.put (h : Both Q s f b k z m l) {o v : UInt64} {u : Unit} (run : storeU64 b o v z = .ok u t)
    (d : beside o m = true) (d' : beside o l = true) : Both Q s f b k t m l :=
  ⟨(h.some.put run d).1, fun q => ((h.all q).put run d').1⟩

/-- All words are noted, with values that are those of `said` if `Q` holds. -/
theorem Both.close {arr sys quote share program : UInt64}
    (h : Both Q s (asks s arr sys quote share program said) b k z seated noted) :
    ∃ told, (Q → told = said) ∧ Fill s (asks s arr sys quote share program told) b k z noted := by
  by_cases q : Q
  · exact ⟨said, fun _ => rfl, h.all q⟩
  · obtain ⟨u, e, n, t⟩ := h.some
    refine ⟨fun o => z.readU64 (b + o), fun x => absurd x q, u, e, ⟨n.low, n.high, fun o i => ?_⟩, t⟩
    have old (x : UInt64) (m : x ∈ seated) := n.words x m
    simp only [noted, List.mem_cons, List.not_mem_nil, or_false] at i
    rcases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact old _ (by simp) | exact ⟨by decide, rfl⟩
end

theorem half {k : Nat} {s t : SvmState} (u : Uses k s t) {x o : UInt64} (n : Near s x) (h : o.toNat ≤ 4096) :
    t.readU32 (x + o) = s.readU32 (x + o) := by
  have h1 := n.1; have h2 := n.2
  have e : (x + o).toNat = x.toNat + o.toNat := plus (by omega)
  exact u.r32 (by omega) (by omega)

instance (a : UInt64) : Silent (requireSystem a) := by silent [requireSystem, systemKey]
instance (a : UInt64) : Reads (Wrapper.requireWritable a) := ⟨fun _ _ _ h => writes_ok h⟩
theorem asker_ok {a : UInt64} {u : Unit} {s t : SvmState} (h : checkAsker a s = .ok u t) : t = s := by
  unfold checkAsker at h
  obtain ⟨_, _, g, h⟩ := bind_ok.mp (past_acc h)
  rw [(signed_ok.mp g).2] at h
  have h := past_writable (past_acc h)
  have h := past_writable (past_acc h)
  have h := past_writable (past_acc h)
  have h := past_writable (past_acc h)
  exact writes_ok (past_acc h)
instance (a m o : UInt64) : Reads (tokensOf a m o) := ⟨fun _ _ _ h => (tokens_ok h).1⟩
instance (a : UInt64) : Reads (initialised a) := ⟨fun _ _ _ h => init_ok h⟩
instance (a : UInt64) : Reads (undelegated a) := by only_reads [undelegated]
instance (a o : UInt64) : Reads (quoteAccountOf a o) := by only_reads [quoteAccountOf]
instance (a d p : UInt64) : Reads (checkDeposit a d p) := by only_reads [checkDeposit]
instance (a d p : UInt64) : Reads (checkRedeem a d p) := by only_reads [checkRedeem]
instance (a b c : UInt64) : Reads (fundTarget a b c) := by only_reads [fundTarget]
instance (d : UInt64) : Reads (redeemFund d) := by only_reads [redeemFund]
instance (d : UInt64) : Reads (lotFund d) := by only_reads [lotFund]
instance (a : UInt64) : Silent (checkAsker a) := by silent [checkAsker]
instance (a : UInt64) : Silent (undelegated a) := by silent [undelegated]
instance (a o : UInt64) : Silent (quoteAccountOf a o) := by silent [quoteAccountOf]
instance (a d p : UInt64) : Silent (checkDeposit a d p) := by silent [checkDeposit]
instance (a d p : UInt64) : Silent (checkRedeem a d p) := by silent [checkRedeem]
instance (a : UInt64) : Silent (askTime a) := by silent [askTime]
instance (a b c d : UInt64) : Silent (startAsk a b c d) := by silent [startAsk]
instance (a : UInt64) : Silent (checkNewRequest a) := by silent [checkNewRequest, requestSeeds]
instance (a l : UInt64) : Silent (checkNewLot a l) := by silent [checkNewLot]
instance (a b c d : UInt64) : Silent (requestSeeds a b c d.toUInt32) := by silent [requestSeeds]
instance (q n : UInt64) (bump : UInt8) : Silent (recordSigner q n bump) := by silent [recordSigner]
instance (a p h : UInt64) (n : UInt32) : Silent (lotSeeds a p h n) := by silent [lotSeeds]
instance (a : UInt64) : Silent (writeRequest a) := by silent [writeRequest]
instance (f a : UInt64) : Silent (raise f a) := by silent [raise]

/-! ### The checks of the accounts -/

/-- An address that nothing occupies: no data, and the System program owns it. -/
def Unused (s : SvmState) (x : UInt64) : Prop := s.readU64 (x + 80) = 0 ∧ readPubkey s (x + 40) = ⟨0, 0, 0, 0⟩

theorem system_ok {a : UInt64} {u : Unit} {s t : SvmState} (h : requireSystem a s = .ok u t) :
    t = s ∧ readPubkey s (a + 8) = ⟨0, 0, 0, 0⟩ := by
  have e := reads h
  simp only [requireSystem, systemKey, bind_ok, is_ok, require_ok] at h
  obtain ⟨_, _, ⟨rfl, -⟩, z, -⟩ := h
  exact ⟨e, of_decide_eq_true z⟩

theorem absent_is {a e : UInt64} {o : Bool} {u : Unit} {s t v : SvmState} (h1 : absent a s = .ok o t)
    (h2 : SolanaM.require o e t = .ok u v) : v = s ∧ Unused s a := by
  steps [absent, systemKey, is_ok] at h1
  obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨yes, rfl⟩ := require_ok.mp h2
  rw [Bool.and_eq_true] at yes
  exact ⟨rfl, eq_of_beq yes.1, of_decide_eq_true yes.2⟩

theorem deposit_checked {arr data p : UInt64} {u : Unit} {s t : SvmState} (h : checkDeposit arr data p s = .ok u t) :
    t = s ∧ readPubkey s (role s arr 10 + 8) = ⟨0, 0, 0, 0⟩ ∧ Purse s (role s arr 5) (nameOf s arr 0) ∧
      nameOf s arr 3 = readPubkey s (p + Pool.depositEscrow) := by
  have e := reads h
  unfold checkDeposit at h
  have a1 := past_acc h
  obtain ⟨user, _, k, a2⟩ := bind_ok.mp a1
  steps [keyAt, acc_ok] at k
  obtain ⟨named, ek⟩ := k
  rw [ek] at a2
  have a3 := past_acc (past_key a2)
  obtain ⟨_, _, k3, a4⟩ := bind_ok.mp a3
  obtain ⟨third, ek⟩ := key_ok.mp k3
  rw [ek] at a4
  have a5 := past_key (past_acc a4)
  have a6 := past_quote (past_acc a5)
  have a7 := past_token (past_acc a6)
  obtain ⟨_, _, sy, a8⟩ := bind_ok.mp (past_acc a7)
  obtain ⟨rfl, z⟩ := system_ok sy
  have a9 := (past_require (past_load a8)).2
  obtain ⟨_, _, ms, b1⟩ := bind_ok.mp a9
  obtain rfl := (reads ms).symm
  have b2 := (past_require b1).2
  have b3 := past_acc b2
  have b4 := past_acc b3
  obtain ⟨_, _, tk, b5⟩ := bind_ok.mp b4
  obtain ⟨rfl, own⟩ := tokens_ok tk
  obtain ⟨yes, -⟩ := past_require b5
  have q := own yes
  rw [named] at q
  exact ⟨e, z, ⟨q.1, q.2.2.2⟩, third⟩

theorem redeem_checked {arr data p : UInt64} {u : Unit} {s t : SvmState} (h : checkRedeem arr data p s = .ok u t) :
    t = s ∧ readPubkey s (role s arr 9 + 8) = ⟨0, 0, 0, 0⟩ ∧ Purse s (role s arr 5) (nameOf s arr 0) ∧
      nameOf s arr 3 = readPubkey s (p + Pool.shareEscrow) := by
  have e := reads h
  unfold checkRedeem at h
  have a1 := past_acc h
  obtain ⟨user, _, k, a2⟩ := bind_ok.mp a1
  steps [keyAt, acc_ok] at k
  obtain ⟨named, ek⟩ := k
  rw [ek] at a2
  have a3 := past_acc (past_key a2)
  obtain ⟨_, _, k3, a4⟩ := bind_ok.mp a3
  obtain ⟨third, ek⟩ := key_ok.mp k3
  rw [ek] at a4
  have a5 := past_key (past_acc a4)
  have a7 := past_token (past_acc a5)
  obtain ⟨_, _, sy, a8⟩ := bind_ok.mp (past_acc a7)
  obtain ⟨rfl, z⟩ := system_ok sy
  have a9 := (past_require (past_load a8)).2
  obtain ⟨_, _, ms, b1⟩ := bind_ok.mp a9
  obtain rfl := (reads ms).symm
  have b2 := (past_require b1).2
  have b3 := past_acc b2
  have b4 := past_acc b3
  obtain ⟨_, _, tk, b5⟩ := bind_ok.mp b4
  obtain ⟨rfl, own⟩ := tokens_ok tk
  obtain ⟨yes, -⟩ := past_require b5
  have q := own yes
  rw [named] at q
  exact ⟨e, z, ⟨q.1, q.2.2.2⟩, third⟩

/-! ### The block, up to the creation -/

/-- The clock is read to new stack, and slot and time are written into the block. -/
theorem clock_noted {f : UInt64 → UInt64} {b : UInt64} {k : Nat} {u : Unit} {s z t : SvmState}
    (h : askTime b z = .ok u t) (g : Fill s f b k z []) (room : 40 ≤ z.stackSp.toNat) : Fill s f b (k + 40) t [] := by
  unfold askTime at h
  obtain ⟨c, y, al, b1⟩ := bind_ok.mp h
  obtain ⟨_, y1, ck, b2⟩ := bind_ok.mp b1
  obtain ⟨e, -, us⟩ := alloc_ok al (by decide) room
  have top : z.stackSp.toNat < 2 ^ 64 := z.stackSp.toBitVec.isLt
  have n40 : (40 : UInt64).toNat = 40 := rfl
  have set := (setting_ok ck).trans (setting_ok al)
  unfold readClock at ck
  obtain ⟨_, _, c1, c2⟩ := bind_ok.mp ck
  obtain ⟨_, _, c3, c4⟩ := bind_ok.mp c2
  obtain rfl := (reads c3).symm
  obtain rfl := (reads c4).symm
  have g0 := g.step (us.wrote (clock_wrote c1 (by omega)) (by omega)) set
  have b3 := past_load b2
  obtain ⟨_, y2, s1, b4⟩ := bind_ok.mp b3
  have g1 := (g0.put s1 rfl).1
  have b5 := past_load b4
  exact (g1.put b5 rfl).1

/-- The first words of the block. -/
theorem started {arr data program sys quote share b : UInt64} {n k : Nat} {u : Unit} {s z t : SvmState}
    (h : startAsk b arr data program z = .ok u t) (i : Input s arr n) (big : 4 < n)
    (g : Fill s (asks s arr sys quote share program said) b k z []) (e1 : said Ask.amount = s.readU64 (data + 1))
    (e2 : said Ask.minOut = s.readU64 (data + 9)) (room : 40 ≤ z.stackSp.toNat) :
    Both (Near s data) s (asks s arr sys quote share program said) b (k + 40) t [Ask.program, Ask.request, Ask.pool, Ask.user]
      [Ask.minOut, Ask.amount, Ask.program, Ask.request, Ask.pool, Ask.user] := by
  unfold startAsk at h
  obtain ⟨_, z1, tm, a1⟩ := bind_ok.mp h
  have g0 := clock_noted tm g room
  have g1 : Both (Near s data) s _ b (k + 40) z1 [] [] := ⟨g0, fun _ => g0⟩
  have r1 : z1.readU64 (arr + 8 * 0) = role s arr 0 := i.same g1.some.uses.ran 0 (by simp; omega)
  have a1 := past_acc a1
  rw [r1] at a1
  obtain ⟨_, z2, s2, a2⟩ := bind_ok.mp a1
  have g2 := g1.add s2 rfl rfl asks_user
  have r2 : z2.readU64 (arr + 8 * 1) = role s arr 1 := i.same g2.some.uses.ran 1 (by simp; omega)
  have a2 := past_acc a2
  rw [r2] at a2
  obtain ⟨_, z3, s3, a3⟩ := bind_ok.mp a2
  have g3 := g2.add s3 rfl rfl asks_pool
  have r3 : z3.readU64 (arr + 8 * 4) = role s arr 4 := i.same g3.some.uses.ran 4 (by simpa using big)
  have a3 := past_acc a3
  rw [r3] at a3
  obtain ⟨_, z4, s4, a4⟩ := bind_ok.mp a3
  have g4 := g3.add s4 rfl rfl asks_request
  obtain ⟨_, z5, s5, a5⟩ := bind_ok.mp a4
  have g5 := g4.add s5 rfl rfl asks_program
  have a5 := past_load a5
  obtain ⟨_, z6, s6, a6⟩ := bind_ok.mp a5
  have g6 := g5.say s6 rfl rfl fun q => (g5.some.uses.word q (by decide)).trans e1.symm
  have a6 := past_load a6
  exact g6.say a6 rfl rfl fun q => (g6.some.uses.word q (by decide)).trans e2.symm

/-- The address of the new request is searched on new stack, and nothing occupies it. -/
theorem request_free {f : UInt64 → UInt64} {b : UInt64} {k : Nat} {u : Unit} {s z t : SvmState} {m : List UInt64}
    (h : checkNewRequest b z = .ok u t) (g : Fill s f b k z m) (at_ : Ask.request ∈ m)
    (off : beside Ask.bump m = true) (near' : Near s (f Ask.request))
    (room : 232 ≤ z.stackSp.toNat) : Fill s f b (k + 232) t m ∧ Unused s (f Ask.request) := by
  unfold checkNewRequest at h
  obtain ⟨q, z0, al, a1⟩ := bind_ok.mp h
  obtain ⟨e, -, us⟩ := alloc_ok al (by decide) room
  have n : recordBlock.toNat = 232 := rfl
  have w : q.toNat + 232 < 2 ^ 64 := by have : z.stackSp.toNat < 2 ^ 64 := z.stackSp.toBitVec.isLt; omega
  have g0 := g.step us (setting_ok al)
  have a2 := past_load a1
  rw [(g0.note.words _ at_).2] at a2
  have a3 := past_load a2
  have a4 := past_load a3
  obtain ⟨_, zz, l, a5⟩ := bind_ok.mp a4
  obtain rfl : zz = z0 := (load32_ok.mp l).2
  obtain ⟨_, z1, sd, a6⟩ := bind_ok.mp a5
  obtain ⟨_, z2, cb, a7⟩ := bind_ok.mp (past_load a6)
  have sets := (setting_ok cb).trans (setting_ok sd)
  have wr : PerpUpG0003.Steps.Wrote q.toNat 232 zz z2 := by
    steps [requestSeeds] at sd
    obtain ⟨_, _, h1, _, _, h2, h3⟩ := sd
    steps [canonicalBump] at cb
    obtain ⟨_, _, h4, -, -, -, rfl⟩ := cb
    exact ((in32 (by decide) w).also (start_wrote h1 (by decide) w)).also (((part_in h2 (by decide) w).also (part_in h3
      (by decide) w)).also (find_wrote h4 (by decide) w))
  have g2 := g.step (us.wrote wr (by omega)) (sets.trans (setting_ok al))
  obtain ⟨_, _, ab, a8⟩ := bind_ok.mp a7
  obtain ⟨_, _, rq, a9⟩ := bind_ok.mp a8
  obtain ⟨rfl, free⟩ := absent_is ab rq
  exact ⟨(g2.put a9 off).1, (g2.uses.word near' (by decide)).symm.trans free.1,
    (g2.uses.name near' (by decide)).symm.trans free.2⟩

/-! ### The new accounts -/

theorem copied {q src : UInt64} {u : Unit} {s t : SvmState} (h : pubkeyCopy q src s = .ok u t) (w : q.toNat + 32 < 2 ^ 64) :
    PerpUpG0003.Steps.Wrote q.toNat 32 s t := by
  rw [← UInt64.add_zero q] at h
  exact copy_wrote h (n := 32) (by decide) (by omega)

/-- The seeds of a record are laid out on new stack, and the signer after them. -/
theorem signed_by {q : UInt64} {bump : UInt8} {seeds : UInt64} {z t : SvmState} (h : recordSigner q 4 bump z = .ok seeds t)
    (w : q.toNat + 232 < 2 ^ 64) : PerpUpG0003.Steps.Wrote q.toNat 232 z t := by
  steps [recordSigner] at h
  obtain ⟨_, _, h1, -, rfl⟩ := h
  exact ((in8 (by decide) w).also (part_in h1 (by decide) w)).also ((in64 (by decide) w).also (in64 (by decide) w))

theorem seeded {q pool user : UInt64} {nonce : UInt32} {u : Unit} {z t : SvmState} (h : requestSeeds q pool user nonce z = .ok u t)
    (w : q.toNat + 232 < 2 ^ 64) : PerpUpG0003.Steps.Wrote q.toNat 232 z t := by
  steps [requestSeeds] at h
  obtain ⟨_, _, h1, _, _, h2, h3⟩ := h
  exact ((in32 (by decide) w).also (start_wrote h1 (by decide) w)).also ((part_in h2 (by decide) w).also (part_in h3 (by decide) w))

theorem lot_seeded {q pool user : UInt64} {number : UInt32} {u : Unit} {z t : SvmState} (h :
    lotSeeds q pool user number z = .ok u t)
    (w : q.toNat + 232 < 2 ^ 64) : PerpUpG0003.Steps.Wrote q.toNat 232 z t := by
  steps [lotSeeds] at h
  obtain ⟨_, _, h1, _, _, h2, h3⟩ := h
  exact ((in32 (by decide) w).also (start_wrote h1 (by decide) w)).also ((part_in h2 (by decide) w).also (part_in h3 (by decide) w))

/-- From `s` to `t` every call that went out names the account at `x` as its program: the trace of the machine has grown by such
    calls only. -/
def Toward (x : UInt64) (s t : SvmState) : Prop :=
  ∃ l, t.cpiTrace = s.cpiTrace ++ l ∧ ∀ inv ∈ l, inv.progKeyPtr = x + 8

theorem Toward.none {x : UInt64} {s t : SvmState} (h : t.cpiTrace = s.cpiTrace) : Toward x s t :=
  ⟨[], by rw [h, List.append_nil], nofun⟩

theorem Toward.trans {x : UInt64} {s t u : SvmState} (a : Toward x s t) (b : Toward x t u) : Toward x s u := by
  obtain ⟨l, e, h⟩ := a
  obtain ⟨r, e', h'⟩ := b
  exact ⟨l ++ r, by rw [e', e, List.append_assoc], fun inv m => (List.mem_append.mp m).elim (h inv) (h' inv)⟩

/-- A run to the end that makes calls to one program only leaves a trace of such calls. -/
theorem makes_toward {α : Type} {x : UInt64} {l : List Calls} {f : SolanaM α} {s : SvmState} (h : Makes l f s) :
    (∀ c ∈ l, ∀ m inv, c m inv → inv.progKeyPtr = x + 8) → ∀ {a : α} {t : SvmState}, f s = .ok a t → Toward x s t := by
  induction h with
  | quiet h => intro _ a t e; exact .none (h.2.1 a t e)
  | next q _ ih =>
    intro all a t e
    obtain ⟨y, u, e1, e2⟩ := bind_ok.mp e
    exact (Toward.none (q.2.1 y u e1)).trans (ih y u e1 all e2)
  | call c z _ ih =>
    intro all a t e
    obtain ⟨rc, u, e1, e2⟩ := bind_ok.mp e
    by_cases n : rc = 0
    · exact Toward.trans ⟨_, (call_recorded e1 n).1, fun inv m => by
        rw [List.mem_singleton.mp m]; exact all _ (List.mem_cons_self ..) _ _ c⟩
        (ih rc u e1 n (fun c m => all c (List.mem_cons_of_mem _ m)) e2)
    · obtain ⟨-, y, v, w⟩ := z rc u e1 n; rw [w] at e2; cases e2

/-- The creation of a record calls the System program only. -/
theorem created_toward {payer system target program fund size seeds : UInt64} {o : Unit} {s t : SvmState}
    (run : createRecord payer system target program fund size seeds s = .ok o t) (room : 480 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (a1 : Account payer) (a2 : Account target) (own : Near s program) :
    Toward system s t := by
  obtain ⟨_, k⟩ := create_within (system := system) (fund := fund) (size := size) (seeds := seeds) room top a1 a2 own
  refine makes_toward k.1 (fun c m => ?_) run
  unfold LpCreated.creation at m
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with m | rfl | rfl
  · split at m
    · rw [List.mem_singleton.mp m]; exact fun _ _ h => h.1
    · cases m
  · exact fun _ _ h => h.1
  · exact fun _ _ h => h.1

/-- Before the request is created, only new stack is written. -/
theorem request_prepared {f : UInt64 → UInt64} {b : UInt64} {u : Unit} {z t : SvmState} {m : List UInt64}
    (h : createRequest b z = .ok u t) (n : Note f b z m) (m1 : Ask.user ∈ m) (m2 : Ask.request ∈ m) (m3 : Ask.program ∈ m)
    (m4 : Ask.system ∈ m) (room : 232 ≤ z.stackSp.toNat) (top : z.stackSp.toNat < ACC_MEM_LO.toNat) :
    ∃ y fund seeds, Uses 232 z y ∧ settingOf y = settingOf z ∧
      createRecord (f Ask.user) (f Ask.system) (f Ask.request) (f Ask.program) fund requestSize seeds y = .ok u t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have n232 : recordBlock.toNat = 232 := rfl
  unfold createRequest at h
  obtain ⟨q, z0, al, h1⟩ := bind_ok.mp h
  clear h
  obtain ⟨e, -, us⟩ := alloc_ok al (by decide) (by omega)
  have w : q.toNat + 232 < 2 ^ 64 := by omega
  have n0 := n.ran us.ran
  have h2 := past_load h1
  rw [(n0.words _ m1).2] at h2
  have h3 := past_load h2
  rw [(n0.words _ m2).2] at h3
  clear h1 h2
  have h3 := past_load h3
  rw [(n0.words _ m4).2] at h3
  have h4 := past_load h3
  obtain ⟨_, zz, l, h5⟩ := bind_ok.mp h4
  obtain rfl : zz = z0 := (load32_ok.mp l).2
  obtain ⟨_, z1, sd, h6⟩ := bind_ok.mp h5
  clear h3 h4 h5
  have h7 := past_load h6
  obtain ⟨seeds, y, sg, h8⟩ := bind_ok.mp h7
  clear h6 h7
  have us := us.wrote ((seeded sd w).also (signed_by sg w)) (by omega)
  have ny := n.ran us.ran
  have h9 := past_load h8
  rw [(ny.words _ m3).2] at h9
  have h10 := past_load h9
  rw [n232] at us
  exact ⟨y, _, seeds, us, (setting_ok sg).trans ((setting_ok sd).trans (setting_ok al)), h10⟩

/-- The request is created from the words of the block: new stack, then `createRecord` for the user and the request. -/
theorem request_made {f : UInt64 → UInt64} {b : UInt64} {u : Unit} {z t : SvmState} {m : List UInt64}
    (h : createRequest b z = .ok u t) (n : Note f b z m) (m1 : Ask.user ∈ m) (m2 : Ask.request ∈ m) (m3 : Ask.program ∈ m)
    (m4 : Ask.system ∈ m) (room : 712 ≤ z.stackSp.toNat) (top : z.stackSp.toNat < ACC_MEM_LO.toNat) (a1 : Account (f Ask.user))
    (a2 : Account (f Ask.request)) (own : Near z (f Ask.program)) :
    ∃ y, Uses 232 z y ∧ settingOf y = settingOf z ∧ LpCreated.Made (f Ask.user) (f Ask.request) y t ∧
      Toward (f Ask.system) y t := by
  obtain ⟨y, fund, seeds, us, set, run⟩ := request_prepared h n m1 m2 m3 m4 (by omega) top
  have r := us.room; have r' := us.low
  obtain ⟨_, k⟩ := create_within (system := f Ask.system) (fund := fund) (size := requestSize) (seeds := seeds) (s := y) (by omega)
      (by omega)
    a1 a2 (program := f Ask.program) ⟨Nat.le_trans us.low own.1, own.2⟩
  exact ⟨y, us, set, (k.2 _ _ run).1, created_toward run (by omega) (by omega) a1 a2 ⟨Nat.le_trans us.low own.1, own.2⟩⟩

/-- Writes of the program into the data at `d`, up to its byte `n`, that leave the first word alone. -/
def Beyond (d : UInt64) (n : Nat) (s t : SvmState) : Prop := PerpUpG0003.Steps.Wrote (d.toNat + 8) (n - 8) s t

section
variable {d o src : UInt64} {n : Nat} {u : Unit} {s t : SvmState}

theorem beyond8 {v : UInt8} (h : storeU8 d o v s = .ok u t) (l : 8 ≤ o.toNat ∧ o.toNat + 1 ≤ n) (w : d.toNat + n < 2 ^ 64) :
    Beyond d n s t := by
  have e : (d + o).toNat = d.toNat + o.toNat := plus (by omega)
  rw [store8_ok.mp h]; exact (wrote8 s).wide (by omega) (by omega)

theorem beyond32 {v : UInt32} (h : storeU32 d o v s = .ok u t) (l : 8 ≤ o.toNat ∧ o.toNat + 4 ≤ n) (w : d.toNat + n < 2 ^ 64) :
    Beyond d n s t := by
  have e : (d + o).toNat = d.toNat + o.toNat := plus (by omega)
  rw [store32_ok.mp h]; exact (wrote32 s (by omega)).wide (by omega) (by omega)

theorem beyond64 {v : UInt64} (h : storeU64 d o v s = .ok u t) (l : 8 ≤ o.toNat ∧ o.toNat + 8 ≤ n) (w : d.toNat + n < 2 ^ 64) :
    Beyond d n s t := by
  have e : (d + o).toNat = d.toNat + o.toNat := plus (by omega)
  rw [store64_ok.mp h]; exact (wrote64 s (by omega)).wide (by omega) (by omega)

theorem beyond_copy (h : pubkeyCopy (d + o) src s = .ok u t) (l : 8 ≤ o.toNat ∧ o.toNat + 32 ≤ n) (w : d.toNat + n < 2 ^ 64) :
    Beyond d n s t := by
  have e : (d + o).toNat = d.toNat + o.toNat := plus (by omega)
  exact (copied h (by omega)).wide (by omega) (by omega)

/-- The mark is written first and stays. -/
theorem marked_first {v : UInt64} {y : SvmState} (h : storeU64 d 0 v s = .ok u y) (k : Beyond d n y t) (l : 8 ≤ n)
    (w : d.toNat + n < 2 ^ 64) : PerpUpG0003.Steps.Wrote d.toNat n s t ∧ t.readU64 d = v := by
  have h := store64_ok.mp h
  rw [UInt64.add_zero] at h
  subst h
  exact ⟨((wrote64 s (by omega)).wide (Nat.le_refl _) (by omega)).also (k.wide (by omega) (by omega)),
    (k.r64 (by omega) (by omega)).trans (SvmState.readU64_writeU64_same ..)⟩
end

/-- The program writes into the data at `d`, from its byte `k` on and up to byte 208. -/
def Past (d : UInt64) (k : Nat) (s t : SvmState) : Prop := PerpUpG0003.Steps.Wrote (d.toNat + k) (208 - k) s t

section
variable {d o src : UInt64} {k j : Nat} {u : Unit} {s z t : SvmState}

theorem Past.join (a : Past d k s z) (b : Past d j z t) (l : k ≤ j ∧ j ≤ 208) : Past d k s t :=
  a.also (b.wide (by omega) (by omega))

theorem past_one {v : UInt8} (h : storeU8 d o v s = .ok u t) (l : o.toNat + 1 ≤ 208) (w : d.toNat + 208 < 2 ^ 64) :
    Past d o.toNat s t ∧ t.readU8 (d + o) = v := by
  have e : (d + o).toNat = d.toNat + o.toNat := plus (by omega)
  rw [store8_ok.mp h]
  exact ⟨(wrote8 s).wide (by omega) (by omega), readU8_writeU8_same ..⟩

theorem past_four {v : UInt32} (h : storeU32 d o v s = .ok u t) (l : o.toNat + 4 ≤ 208) (w : d.toNat + 208 < 2 ^ 64) :
    Past d o.toNat s t ∧ t.readU32 (d + o) = v := by
  have e : (d + o).toNat = d.toNat + o.toNat := plus (by omega)
  rw [store32_ok.mp h]
  exact ⟨(wrote32 s (by omega)).wide (by omega) (by omega), readU32_writeU32_same ..⟩

theorem past_eight {v : UInt64} (h : storeU64 d o v s = .ok u t) (l : o.toNat + 8 ≤ 208) (w : d.toNat + 208 < 2 ^ 64) :
    Past d o.toNat s t ∧ t.readU64 (d + o) = v := by
  have e : (d + o).toNat = d.toNat + o.toNat := plus (by omega)
  rw [store64_ok.mp h]
  exact ⟨(wrote64 s (by omega)).wide (by omega) (by omega), SvmState.readU64_writeU64_same ..⟩

theorem past_name (h : pubkeyCopy (d + o) src s = .ok u t) (l : o.toNat + 32 ≤ 208) (w : d.toNat + 208 < 2 ^ 64)
    (r : src.toNat + 32 < 2 ^ 64) (far : src.toNat + 32 ≤ d.toNat ∨ d.toNat + 208 ≤ src.toNat) :
    Past d o.toNat s t ∧ readPubkey t (d + o) = readPubkey s src := by
  have e : (d + o).toNat = d.toNat + o.toNat := plus (by omega)
  exact ⟨(copied h (by omega)).wide (by omega) (by omega), ReservationProofs.copy_key h (by omega) r (by omega)⟩

variable (r : Past d k s t) (w : d.toNat + 208 < 2 ^ 64)
include r w

theorem Past.r8 (l : o.toNat + 1 ≤ k ∧ k ≤ 208) : t.readU8 (d + o) = s.readU8 (d + o) := by
  have e : (d + o).toNat = d.toNat + o.toNat := plus (by omega)
  exact r.mem _ (.inl (by omega))

theorem Past.r32 (l : o.toNat + 4 ≤ k ∧ k ≤ 208) : t.readU32 (d + o) = s.readU32 (d + o) := by
  have e : (d + o).toNat = d.toNat + o.toNat := plus (by omega)
  exact read32_same (by omega) fun x _ _ => r.mem x (.inl (by omega))

theorem Past.word (l : o.toNat + 8 ≤ k ∧ k ≤ 208) : t.readU64 (d + o) = s.readU64 (d + o) := by
  have e : (d + o).toNat = d.toNat + o.toNat := plus (by omega)
  exact r.r64 (by omega) (by omega)

theorem Past.name (l : o.toNat + 32 ≤ k ∧ k ≤ 208) : readPubkey t (d + o) = readPubkey s (d + o) := by
  have e : (d + o).toNat = d.toNat + o.toNat := plus (by omega)
  exact key_same (by omega) fun x _ _ => r.mem x (.inl (by omega))

omit w in
/-- The block and the keys of the accounts lie beside the data. -/
theorem Past.note {f : UInt64 → UInt64} {b : UInt64} {m : List UInt64} (n : Note f b s m) (l : k ≤ 208)
    (low : ACC_MEM_LO.toNat ≤ d.toNat) : Note f b t m := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := n.low; have h2 := n.high
  refine ⟨by rw [r.sp]; exact n.low, n.high, fun o i => ?_⟩
  obtain ⟨i1, i2⟩ := n.words o i
  have e : (b + o).toNat = b.toNat + o.toNat := plus (by omega)
  exact ⟨i1, (r.r64 (.inl (by omega)) (by omega)).trans i2⟩

omit w in
theorem Past.far (l : k ≤ 208) (h : src.toNat + 32 < 2 ^ 64) (far : src.toNat + 32 ≤ d.toNat ∨ d.toNat + 208 ≤ src.toNat) :
    readPubkey t src = readPubkey s src := key_same (by omega) fun x _ _ => r.mem x (by omega)
end

/-- **The record of a request**, at the account `r`: its mark, its kind and flags, its nonce, the number of its lot, the keys of
    pool, user and the user's two token accounts, the amount, the minimum and the most that the holder will forfeit. Bump, slot
    and time are not named here. -/
structure Filed (t : SvmState) (r : UInt64) (kind flags : UInt8) (nonce lot : UInt32) (pool user quote share : Pubkey)
    (amount least forfeit : UInt64) : Prop where
  mark : t.readU64 (r + 88) = requestMagic
  kind : t.readU8 (r + 88 + Req.kind) = kind
  flags : t.readU8 (r + 88 + Req.flags) = flags
  nonce : t.readU32 (r + 88 + Req.nonce) = nonce
  pool : readPubkey t (r + 88 + Req.pool) = pool
  user : readPubkey t (r + 88 + Req.user) = user
  quote : readPubkey t (r + 88 + Req.quoteAcc) = quote
  share : readPubkey t (r + 88 + Req.shareAcc) = share
  amount : t.readU64 (r + 88 + Req.amount) = amount
  least : t.readU64 (r + 88 + Req.minOut) = least
  lot : t.readU32 (r + 88 + Req.lockLot) = lot
  forfeit : t.readU64 (r + 88 + Req.maxForfeit) = forfeit

/-- The record has the words of the block at `f`, and the keys that the accounts have in `z`. -/
abbrev FiledAs (f : UInt64 → UInt64) (z t : SvmState) : Prop :=
  Filed t (f Ask.request) (f Ask.kind).toUInt8 (f Ask.flags).toUInt8 (f Ask.nonce).toUInt32 (f Ask.lot).toUInt32
    (readPubkey z (f Ask.pool + 8)) (readPubkey z (f Ask.user + 8)) (readPubkey z (f Ask.quoteAcc + 8))
    (readPubkey z (f Ask.shareAcc + 8)) (f Ask.amount) (f Ask.minOut) (f Ask.maxForfeit)

/-- **The request is written**: its mark first, and then only within the 208 bytes of its data. State, reserved bytes and owed
    amounts are not written. The fields that `Filed` names are the words of the block. -/
theorem request_written {f : UInt64 → UInt64} {b : UInt64} {u : Unit} {z t : SvmState}
    (h : writeRequest b z = .ok u t) (n : Note f b z noted) (a : Account (f Ask.request))
    (beside : ∀ o ∈ [Ask.pool, Ask.user, Ask.quoteAcc, Ask.shareAcc], Account (f o) ∧ Aside (f Ask.request) (f o)) :
    PerpUpG0003.Steps.Wrote (f Ask.request + 88).toNat 208 z t ∧ FiledAs f z t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have a1 := a.1; have a2 := a.2
  have e88 : (f Ask.request + 88).toNat = (f Ask.request).toNat + 88 := plus (n := 88) (by simp; omega)
  have far (o : UInt64) (m : o ∈ [Ask.pool, Ask.user, Ask.quoteAcc, Ask.shareAcc]) : (f o + 8).toNat + 32 < 2 ^ 64 ∧
      ((f o + 8).toNat + 32 ≤ (f Ask.request + 88).toNat ∨ (f Ask.request + 88).toNat + 208 ≤ (f o + 8).toNat) := by
    obtain ⟨⟨c1, c2⟩, c⟩ := beside o m
    have e8 : (f o + 8).toNat = (f o).toNat + 8 := plus (n := 8) (by simp; omega)
    rcases c with c | c | c
    · rw [← c] at e8 ⊢; omega
    · omega
    · omega
  have f1 := far Ask.pool (by simp); have f2 := far Ask.user (by simp)
  have f3 := far Ask.quoteAcc (by simp); have f4 := far Ask.shareAcc (by simp)
  have has (o : UInt64) (m : o ∈ noted) {y : SvmState} (n : Note f b y noted) : y.readU64 (b + o) = f o := (n.words o m).2
  unfold writeRequest at h
  have h := past_load h
  rw [has _ (by simp) n] at h
  rw [show AccountView.dataPtr (f Ask.request) = f Ask.request + 88 from rfl] at h
  have w : (f Ask.request + 88).toNat + 208 < 2 ^ 64 := by omega
  have low : ACC_MEM_LO.toNat ≤ (f Ask.request + 88).toNat := by omega
  unfold FiledAs
  suffices all : ∀ d, f Ask.request + 88 = d → PerpUpG0003.Steps.Wrote d.toNat 208 z t ∧ (f Ask.request + 88 = d →
      Filed t (f Ask.request) _ _ _ _ _ _ _ _ _ _ _) from ⟨(all _ rfl).1, (all _ rfl).2 rfl⟩
  intro d ed
  rw [ed] at h f1 f2 f3 f4 w low
  obtain ⟨_, y0, s0, h⟩ := bind_ok.mp h
  obtain ⟨p0, v0⟩ := past_eight s0 (by decide) w
  have n0 := p0.note n (by decide) low
  obtain ⟨_, y1, s1, h⟩ := bind_ok.mp (past_load h)
  obtain ⟨p1, -⟩ := past_one s1 (by decide) w
  have n1 := p1.note n0 (by decide) low
  obtain ⟨_, y2, s2, h⟩ := bind_ok.mp (past_load h)
  rw [has _ (by simp) n1] at s2
  obtain ⟨p2, v2⟩ := past_one s2 (by decide) w
  have n2 := p2.note n1 (by decide) low
  obtain ⟨_, y3, s3, h⟩ := bind_ok.mp (past_load h)
  rw [has _ (by simp) n2] at s3
  obtain ⟨p3, v3⟩ := past_one s3 (by decide) w
  have n3 := p3.note n2 (by decide) low
  obtain ⟨_, _, l4, h⟩ := bind_ok.mp h
  obtain ⟨e4, q4⟩ := load32_ok.mp l4
  rw [q4, e4, SvmState.readU32_eq_readU64_toUInt32, has _ (by simp) n3] at h
  obtain ⟨_, y4, s4, h⟩ := bind_ok.mp h
  obtain ⟨p4, v4⟩ := past_four s4 (by decide) w
  have n4 := p4.note n3 (by decide) low
  have t4 := (((p0.join p1 (by decide)).join p2 (by decide)).join p3 (by decide)).join p4 (by decide)
  obtain ⟨_, y5, s5, h⟩ := bind_ok.mp (past_load h)
  rw [has _ (by simp) n4] at s5
  obtain ⟨p5, v5⟩ := past_name s5 (by decide) w f1.1 f1.2
  have n5 := p5.note n4 (by decide) low
  have t5 := t4.join p5 (by decide)
  obtain ⟨_, y6, s6, h⟩ := bind_ok.mp (past_load h)
  rw [has _ (by simp) n5] at s6
  obtain ⟨p6, v6⟩ := past_name s6 (by decide) w f2.1 f2.2
  have n6 := p6.note n5 (by decide) low
  have t6 := t5.join p6 (by decide)
  obtain ⟨_, y7, s7, h⟩ := bind_ok.mp (past_load h)
  rw [has _ (by simp) n6] at s7
  obtain ⟨p7, v7⟩ := past_name s7 (by decide) w f3.1 f3.2
  have n7 := p7.note n6 (by decide) low
  have t7 := t6.join p7 (by decide)
  obtain ⟨_, y8, s8, h⟩ := bind_ok.mp (past_load h)
  rw [has _ (by simp) n7] at s8
  obtain ⟨p8, v8⟩ := past_name s8 (by decide) w f4.1 f4.2
  have n8 := p8.note n7 (by decide) low
  obtain ⟨_, y9, s9, h⟩ := bind_ok.mp (past_load h)
  rw [has _ (by simp) n8] at s9
  obtain ⟨p9, v9⟩ := past_eight s9 (by decide) w
  have n9 := p9.note n8 (by decide) low
  obtain ⟨_, y10, s10, h⟩ := bind_ok.mp (past_load h)
  rw [has _ (by simp) n9] at s10
  obtain ⟨p10, v10⟩ := past_eight s10 (by decide) w
  have n10 := p10.note n9 (by decide) low
  obtain ⟨_, y11, s11, h⟩ := bind_ok.mp (past_load h)
  obtain ⟨p11, -⟩ := past_eight s11 (by decide) w
  have n11 := p11.note n10 (by decide) low
  obtain ⟨_, y12, s12, h⟩ := bind_ok.mp (past_load h)
  obtain ⟨p12, -⟩ := past_eight s12 (by decide) w
  have n12 := p12.note n11 (by decide) low
  obtain ⟨_, _, l13, h⟩ := bind_ok.mp h
  obtain ⟨e13, q13⟩ := load32_ok.mp l13
  rw [q13, e13, SvmState.readU32_eq_readU64_toUInt32, has _ (by simp) n12] at h
  obtain ⟨_, y13, s13, h⟩ := bind_ok.mp h
  obtain ⟨p13, v13⟩ := past_four s13 (by decide) w
  have n13 := p13.note n12 (by decide) low
  have h := past_load h
  rw [has _ (by simp) n13] at h
  obtain ⟨p14, v14⟩ := past_eight h (by decide) w
  -- what is written after each field
  have r12 := p13.join p14 (by decide)
  have r11 := p12.join r12 (by decide)
  have r10 := p11.join r11 (by decide)
  have r9 := p10.join r10 (by decide)
  have r8 := p9.join r9 (by decide)
  have r7 := p8.join r8 (by decide)
  have r6 := p7.join r7 (by decide)
  have r5 := p6.join r6 (by decide)
  have r4 := p5.join r5 (by decide)
  have r3 := p4.join r4 (by decide)
  have r2 := p3.join r3 (by decide)
  have r1 := p2.join r2 (by decide)
  have r0 := p1.join r1 (by decide)
  have first := (r0.word w (o := 0) (by decide)).trans v0
  rw [UInt64.add_zero] at first
  refine ⟨p0.join r0 (by decide), fun _ => ?_⟩
  constructor <;> rw [ed]
  · exact first
  · exact (r2.r8 w (by decide)).trans v2
  · exact (r3.r8 w (by decide)).trans v3
  · exact (r4.r32 w (by decide)).trans v4
  · exact ((r5.name w (by decide)).trans v5).trans (t4.far (by decide) f1.1 f1.2)
  · exact ((r6.name w (by decide)).trans v6).trans (t5.far (by decide) f2.1 f2.2)
  · exact ((r7.name w (by decide)).trans v7).trans (t6.far (by decide) f3.1 f3.2)
  · exact ((r8.name w (by decide)).trans v8).trans (t7.far (by decide) f4.1 f4.2)
  · exact (r9.word w (by decide)).trans v9
  · exact (r10.word w (by decide)).trans v10
  · exact (p14.r32 w (by decide)).trans v13
  · exact v14

/-- The lot is created and written: new stack, `createRecord` for the user and the lot, then its mark and its fields, but not
    the word of its shares. -/
theorem lot_made {f : UInt64 → UInt64} {b p lot fund : UInt64} {bump : UInt8} {u : Unit} {z t : SvmState} {m : List UInt64}
    (h : reserveLot b p lot fund bump z = .ok u t) (n : Note f b z m) (m1 : Ask.user ∈ m) (m2 : Ask.system ∈ m) (m3 :
        Ask.program ∈ m)
    (room : 712 ≤ z.stackSp.toNat) (top : z.stackSp.toNat < ACC_MEM_LO.toNat) (a1 : Account (f Ask.user)) (a2 : Account lot)
    (own : Near z (f Ask.program)) :
    ∃ y v, Uses 232 z y ∧ settingOf y = settingOf z ∧ LpCreated.Made (f Ask.user) lot y v ∧
      (∃ seeds, createRecord (f Ask.user) (f Ask.system) lot (f Ask.program) fund lotSize seeds y = .ok () v) ∧
      settingOf t = settingOf v ∧ PerpUpG0003.Steps.Wrote (lot + 88).toNat 96 v t ∧ t.readU64 (lot + 88) = lotMagic := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  unfold reserveLot at h
  obtain ⟨q, z0, al, h⟩ := bind_ok.mp h
  obtain ⟨e, -, us⟩ := alloc_ok al (by decide) (by have : recordBlock.toNat = 232 := rfl; omega)
  have n232 : recordBlock.toNat = 232 := rfl
  have w : q.toNat + 232 < 2 ^ 64 := by omega
  have n0 := n.ran us.ran
  have h := past_load h
  rw [(n0.words _ m1).2] at h
  have h := past_load h
  rw [(n0.words _ m2).2] at h
  have h := past_load h
  rw [(n0.words _ m3).2] at h
  have h := past_load h
  have h := past_load h
  obtain ⟨_, zz, l, h⟩ := bind_ok.mp h
  obtain rfl : zz = z0 := (load32_ok.mp l).2
  obtain ⟨_, z1, sd, h⟩ := bind_ok.mp h
  obtain ⟨seeds, y, sg, h⟩ := bind_ok.mp h
  have us := us.wrote ((lot_seeded sd w).also (signed_by sg w)) (by omega)
  have r := us.room; have r' := us.low
  rw [n232] at us r
  have own' : Near y (f Ask.program) := ⟨Nat.le_trans us.low own.1, own.2⟩
  obtain ⟨_, k⟩ := create_within (payer := f Ask.user) (system := f Ask.system) (target := lot)
    (program := f Ask.program) (fund := fund) (size := lotSize) (seeds := seeds) (s := y) (by omega) (by omega) a1 a2 own'
  obtain ⟨_, v, cr, h⟩ := bind_ok.mp h
  refine ⟨y, v, us, (setting_ok sg).trans ((setting_ok sd).trans (setting_ok al)), (k.2 _ _ cr).1, ⟨seeds, cr⟩, ?_⟩
  rw [show AccountView.dataPtr lot = lot + 88 from rfl] at h
  have w : (lot + 88).toNat + 96 < 2 ^ 64 := by
    have := a2.2; have : (lot + 88).toNat = lot.toNat + 88 := plus (n := 88) (by simp; omega)
    omega
  generalize lot + 88 = d at h w ⊢
  obtain ⟨_, _, s0, h⟩ := bind_ok.mp h
  obtain ⟨_, _, s1, h⟩ := bind_ok.mp h
  obtain ⟨_, _, l2, h⟩ := bind_ok.mp h
  obtain rfl := (reads l2).symm
  obtain ⟨_, _, s2, h⟩ := bind_ok.mp h
  obtain ⟨_, _, s3, h⟩ := bind_ok.mp h
  obtain ⟨_, _, s4, h⟩ := bind_ok.mp h
  obtain ⟨_, _, s5, h⟩ := bind_ok.mp h
  have h := past_load h
  refine ⟨(setting_ok h).trans <| (setting_ok s5).trans <| (setting_ok s4).trans <| (setting_ok s3).trans <|
      (setting_ok s2).trans <|
    (setting_ok s1).trans (setting_ok s0), ?_⟩
  exact marked_first s0 (((beyond8 (n := 96) s1 (by decide) w).also (beyond32 s2 (by decide) w)).also
    (((beyond64 s3 (by decide) w).also (beyond_copy s4 (by decide) w)).also ((beyond_copy s5 (by decide) w).also
      (beyond64 h (by decide) w)))) (by decide) w

/-- The address of the new lot is searched on new stack, and nothing occupies it. -/
theorem lot_free {b lot : UInt64} {bump : UInt8} {z t : SvmState} (h : checkNewLot b lot z = .ok bump t) (near' : Near z lot)
    (room : 232 ≤ z.stackSp.toNat) : Uses 232 z t ∧ Unused z lot := by
  unfold checkNewLot at h
  obtain ⟨q, z0, al, h⟩ := bind_ok.mp h
  obtain ⟨e, -, us⟩ := alloc_ok al (by decide) room
  have n : recordBlock.toNat = 232 := rfl
  have w : q.toNat + 232 < 2 ^ 64 := by have : z.stackSp.toNat < 2 ^ 64 := z.stackSp.toBitVec.isLt; omega
  have h := past_load h
  have h := past_load h
  obtain ⟨_, zz, l, h⟩ := bind_ok.mp h
  obtain rfl : zz = z0 := (load32_ok.mp l).2
  obtain ⟨_, z1, sd, h⟩ := bind_ok.mp h
  obtain ⟨_, z2, cb, h⟩ := bind_ok.mp (past_load h)
  have wr : PerpUpG0003.Steps.Wrote q.toNat 232 zz z2 := by
    refine (lot_seeded sd w).also ?_
    steps [canonicalBump] at cb
    obtain ⟨_, _, h4, -, -, -, rfl⟩ := cb
    exact find_wrote h4 (by decide) w
  have g := us.wrote wr (by omega)
  obtain ⟨_, _, ab, h'⟩ := bind_ok.mp h
  obtain ⟨_, _, rq, last⟩ := bind_ok.mp h'
  obtain ⟨e', free⟩ := absent_is ab rq
  obtain rfl := (pure_ok.mp last).2.trans e'
  exact ⟨g, (g.word near' (by decide)).symm.trans free.1, (g.name near' (by decide)).symm.trans free.2⟩

/-! ### The stages of a run, with the pool -/

section
variable {k : Nat} {room : UInt64 → Nat} {K V : UInt64 → Prop} {p x : UInt64} {z t : SvmState}

/-- The program writes into the data of an account that is not the pool. If this puts the mark of a lot or of an epoch record
    there, the account is one of `D`. -/
theorem data_goes {D : UInt64 → Prop} {n : Nat} (housed : Housed room K z) (kx : K x) (vx : V x) (kp : K p) (ne : x ≠ p) (e : settingOf t = settingOf z)
    (w : PerpUpG0003.Steps.Wrote (x + 88).toNat n z t) (l : n ≤ 10240)
    (mark : (t.readU64 (x + 88) = z.readU64 (x + 88) ∨ ¬ LockMark (t.readU64 (x + 88))) ∨ D x) : Goes 0 room K V p z t D := by
  have a := housed.accounts x kx
  have a1 := a.1; have a2 := a.2
  have x88 : (x + 88).toNat = x.toNat + 88 := plus (n := 88) (by simp; omega)
  have same : Same p z t := fun y r => w.mem y ?_
  · exact ⟨(Uses.refl z).ran.wrote w (by omega), Lets.data housed kx vx e (fun y h => w.mem y (by omega)) mark, heading_of same,
      fun _ m => same.word (housed.accounts p kp) m.small⟩
  have r1 := r.1; have r2 := r.2.1
  rcases (housed.beside x p kx kp).1 with e | d | d
  · exact absurd e ne
  · omega
  · omega

/-- An account is created for the user, and neither of the two has the key of the pool. -/
theorem made_goes {user target : UInt64} (h : LpCreated.Made user target z t) (housed : Housed room K z) (k1 : K user) (k2 :
    K target)
    (v1 : V user) (v2 : V target) (kp : K p) (n1 : readPubkey z (p + 8) ≠ readPubkey z (user + 8))
    (n2 : readPubkey z (p + 8) ≠ readPubkey z (target + 8)) : Goes 480 room K V p z t := by
  have l := h.lets room K housed k1 k2
  have a := housed.accounts p kp
  refine .same h.ran (l.more fun y m => ?_) (l.spares p a (fun y m => housed.beside y p m kp) fun _ y m => ?_) a
  · rcases m with rfl | rfl <;> assumption
  · rcases m with rfl | rfl <;> assumption

/-- What such a stretch leaves alone, with the closed or created accounts and the others in two lists. -/
theorem goes_apart {D : UInt64 → Prop} {n : Nat} {s : SvmState} {arr pos : UInt64} {all own js : List UInt64} (h : Goes k room (Slots s arr n)
    (Opens s arr pos all) (role s arr pos) s t D) (i : Input s arr n) (spaced : Spaced room s arr n)
    (sub : ∀ j ∈ all, j ∈ own ∨ j ∈ js) (marks : ∀ y, D y → ∃ j ∈ own, y = role s arr j ∧ t.readU64 (role s arr j + 88) = lotMagic) :
    Passes s t arr n pos own js :=
  ⟨h.head, h.words, fun x l a b c => h.lets.spares _ (i.acc x l) (fun y ⟨j, lj, e⟩ => e ▸ spaced j x lj l) fun _ y m => by
    rcases m with rfl | ⟨j, mj, rfl⟩
    · exact a
    · exact (sub j mj).elim (b j) (c j),
    fun U x l a => h.lets.plain U _ ⟨x, l, rfl⟩ fun d => by
      obtain ⟨j, m, e, q⟩ := marks _ d
      exact a j m q e⟩

theorem goes_more {W D : UInt64 → Prop} (g : Goes k room K V p z t D) (h : ∀ y, V y → W y) : Goes k room K W p z t D :=
  ⟨g.ran, g.lets.more h, g.head, g.words⟩
end

/-- A counter of the pool is raised. -/
theorem raised {room : UInt64 → Nat} {K V : UInt64 → Prop} {p o n : UInt64} {u : Unit} {z t : SvmState}
    (h : raise (p + 88 + o) n z = .ok u t) (housed : Housed room K z) (kp : K p) (vp : V p) (l : o.toNat ≤ 4096)
    (d : ∀ q, LpPassing.Kept q → q.toNat + 8 ≤ o.toNat ∨ o.toNat + 8 ≤ q.toNat) : Goes 0 room K V p z t := by
  steps [raise] at h
  obtain ⟨-, rfl⟩ := h
  exact .put housed kp vp l d

/-- The request is created: the user and the request may be written. -/
theorem request_opened {f : UInt64 → UInt64} {b p : UInt64} {room : UInt64 → Nat} {K V : UInt64 → Prop} {u : Unit} {z t : SvmState}
    {m : List UInt64} (h : createRequest b z = .ok u t) (n : Note f b z m) (m1 : Ask.user ∈ m) (m2 : Ask.request ∈ m)
    (m3 : Ask.program ∈ m) (m4 : Ask.system ∈ m) (stack : 712 ≤ z.stackSp.toNat) (top : z.stackSp.toNat < ACC_MEM_LO.toNat) (own : Near z (f Ask.program))
    (housed : Housed room K z) (k1 : K (f Ask.user)) (k2 : K (f Ask.request)) (v1 : V (f Ask.user)) (v2 : V (f Ask.request))
    (kp : K p) (sub : ∀ y, V y → K y) (n1 : readPubkey z (p + 8) ≠ readPubkey z (f Ask.user + 8))
    (n2 : readPubkey z (p + 8) ≠ readPubkey z (f Ask.request + 8)) :
    Goes 712 room K V p z t ∧ Toward (f Ask.system) z t := by
  obtain ⟨y, us, set, made, calls⟩ := request_made h n m1 m2 m3 m4 stack top (housed.accounts _ k1) (housed.accounts _ k2) own
  have g : Goes 232 room K V p z y := .uses us set housed top (housed.accounts p kp)
  have nm := g.lets.names
  exact ⟨g.trans (made_goes made g.lets.housed k1 k2 v1 v2 kp (by rw [nm _ kp, nm _ k1]; exact n1)
    (by rw [nm _ kp, nm _ k2]; exact n2)) sub, (Toward.none us.calls).trans calls⟩

/-- **The end of both runs**: the asset goes into the escrow, and the request is written, with the keys that the accounts have. -/
theorem request_ended {f : UInt64 → UInt64} {b token source mint escrow user amount p : UInt64} {room : UInt64 → Nat}
    {K : UInt64 → Prop} {u : Unit} {z t : SvmState}
    (h : (tokenTransferChecked token source mint escrow user amount 6 >>= fun _ => writeRequest b) z = .ok u t)
    (n : Note f b z noted)
    (housed : Housed room K z) (stack : 376 ≤ z.stackSp.toNat) (top : z.stackSp.toNat < ACC_MEM_LO.toNat)
    (k1 : K source) (k2 : K mint) (k3 : K escrow) (k4 : K user) (k5 : K (f Ask.request)) (kp : K p) (ne : f Ask.request ≠ p)
    (ks : ∀ o ∈ [Ask.pool, Ask.user, Ask.quoteAcc, Ask.shareAcc], K (f o))
    (n1 : readPubkey z (p + 8) ≠ readPubkey z (source + 8)) (n2 : readPubkey z (p + 8) ≠ readPubkey z (escrow + 8)) :
    Goes 376 room K (fun y => y = source ∨ y = escrow ∨ y = f Ask.request) p z t ∧ FiledAs f z t := by
  obtain ⟨_, y, tr, w⟩ := bind_ok.mp h
  have sent := checked_sent tr stack top (housed.accounts _ k1) (housed.accounts _ k2) (housed.accounts _ k3) (housed.accounts _ k4)
  have g1 : Goes 376 room K (fun y => y = source ∨ y = escrow ∨ y = f Ask.request) p z y := by
    refine Goes.sent sent housed kp ?_ ?_ ?_
    · simp only [transfers, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨k1, k2, k3, k4⟩
    · intro a m w
      simp only [transfers, List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl | rfl
      · exact .inl rfl
      · exact absurd rfl w
      · exact .inr (.inl rfl)
      · exact absurd rfl w
    · simp only [transfers, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨fun _ => n1, fun q => absurd rfl q, fun _ => n2, fun q => absurd rfl q⟩
  obtain ⟨w1, w2⟩ := request_written w (n.ran g1.ran) (housed.accounts _ k5) fun o m =>
    ⟨housed.accounts _ (ks o m), (housed.beside _ _ k5 (ks o m)).1⟩
  have nm (o : UInt64) (m : o ∈ [Ask.pool, Ask.user, Ask.quoteAcc, Ask.shareAcc]) := g1.lets.names _ (ks o m)
  have g2 := g1.trans (data_goes (V := fun y => y = source ∨ y = escrow ∨ y = f Ask.request) g1.lets.housed k5 (.inr
      (.inr rfl)) kp ne
    (setting_ok w) w1 (by decide) (.inl (.inr (by rw [w2.mark]; decide)))) fun y q => by rcases q with rfl | rfl | rfl <;> assumption
  exact ⟨g2, { w2 with
    pool := w2.pool.trans (nm _ (by simp)), user := w2.user.trans (nm _ (by simp))
    quote := w2.quote.trans (nm _ (by simp)), share := w2.share.trans (nm _ (by simp)) }⟩

/-- The pool and the block, after the checks. -/
theorem block_begun {f : UInt64 → UInt64} {b : UInt64} {s z y : SvmState} (us : Uses 184 s z) (e : settingOf z = settingOf s)
    (al : stackAlloc Ask.block z = .ok b y) (room : 328 ≤ s.stackSp.toNat) (top : s.stackSp.toNat < ACC_MEM_LO.toNat) :
    Fill s f b 328 y [] := by
  have r := us.room; have r' := us.low
  have n : Ask.block.toNat = 144 := rfl
  obtain ⟨q, sp, u⟩ := alloc_ok al (by decide) (by omega)
  rw [n] at q u
  exact ⟨us.trans u, (setting_ok al).trans e, ⟨by rw [sp]; exact Nat.le_refl _, by omega, fun _ m =>
      absurd m List.not_mem_nil⟩, by omega⟩

/-- The last steps of `requestDeposit`, from its first write to an account. -/
def depositEnd (arr data p b : UInt64) : SolanaM Unit := do
  let amount ← loadU64 data 1
  raise (p + Pool.pendingDepositQuote) amount
  requireFunded (← acc arr 4) (← loadU64 data 21)
  createRequest b
  tokenTransferChecked (← acc arr 9) (← acc arr 5) (← acc arr 8) (← acc arr 3) (← acc arr 0) amount 6
  writeRequest b

/-- The words that `requestDeposit` writes into the block after the first ones. -/
def depositNotes (arr data b : UInt64) : SolanaM Unit := do
  storeU64 b Ask.quoteAcc (← acc arr 5)
  storeU64 b Ask.shareAcc (← acc arr 6)
  storeU64 b Ask.system (← acc arr 10)
  storeU64 b Ask.nonce (← loadU32 data 17).toUInt64
  storeU64 b Ask.kind kindDeposit
  storeU64 b Ask.flags 0
  storeU64 b Ask.lot 0
  storeU64 b Ask.maxForfeit 0
  storeU64 b Ask.fund (← loadU64 data 21)

theorem deposit_split (arr data program : UInt64) : requestDeposit arr data program = (do
    checkAsker arr
    let p ← lpPool (← acc arr 1) program
    checkDeposit arr data p
    let b ← stackAlloc Ask.block
    startAsk b arr data program
    depositNotes arr data b
    checkNewRequest b
    depositEnd arr data p b) := by
  unfold requestDeposit startAsk depositNotes depositEnd
  simp only [bind_assoc]

theorem deposit_noted {arr data program b : UInt64} {s z t : SvmState} {k : Nat} {u : Unit}
    (g : Both (Near s data) s (asks s arr 10 5 6 program (depositSays s data)) b k z [Ask.program, Ask.request, Ask.pool, Ask.user]
      [Ask.minOut, Ask.amount, Ask.program, Ask.request, Ask.pool, Ask.user]) (i : Input s arr 11)
    (run : depositNotes arr data b z = .ok u t) :
    Both (Near s data) s (asks s arr 10 5 6 program (depositSays s data)) b k t seated noted := by
  unfold depositNotes at run
  have run := past_acc run
  rw [show z.readU64 (arr + 8 * 5) = role s arr 5 from i.same g.some.uses.ran 5 (by decide)] at run
  obtain ⟨_, z1, s1, h⟩ := bind_ok.mp run
  have g := g.add s1 rfl rfl asks_quote
  have h := past_acc h
  rw [show z1.readU64 (arr + 8 * 6) = role s arr 6 from i.same g.some.uses.ran 6 (by decide)] at h
  obtain ⟨_, z2, s2, h⟩ := bind_ok.mp h
  have g := g.add s2 rfl rfl asks_share
  have h := past_acc h
  rw [show z2.readU64 (arr + 8 * 10) = role s arr 10 from i.same g.some.uses.ran 10 (by decide)] at h
  obtain ⟨_, _, s3, h⟩ := bind_ok.mp h
  have g := g.add s3 rfl rfl asks_system
  obtain ⟨n, _, l4, h⟩ := bind_ok.mp h
  obtain ⟨e4, q4⟩ := load32_ok.mp l4
  rw [q4] at h
  obtain ⟨_, _, s4, h⟩ := bind_ok.mp h
  have g := g.say s4 rfl rfl fun q => by rw [e4, half g.some.uses q (by decide)]; rfl
  obtain ⟨_, _, s5, h⟩ := bind_ok.mp h
  have g := g.say s5 rfl rfl fun _ => rfl
  obtain ⟨_, _, s6, h⟩ := bind_ok.mp h
  have g := g.say s6 rfl rfl fun _ => rfl
  obtain ⟨_, _, s7, h⟩ := bind_ok.mp h
  have g := g.say s7 rfl rfl fun _ => rfl
  obtain ⟨_, _, s8, h⟩ := bind_ok.mp h
  have g := g.say s8 rfl rfl fun _ => rfl
  exact g.put (past_load h) rfl rfl

/-- `requestDeposit` up to its first write to an account. It returns the pool's data and the block. -/
def depositHead (arr data program : UInt64) : SolanaM (UInt64 × UInt64) := do
  checkAsker arr
  let p ← lpPool (← acc arr 1) program
  checkDeposit arr data p
  let b ← stackAlloc Ask.block
  startAsk b arr data program
  depositNotes arr data b
  checkNewRequest b
  pure (p, b)

/-- **`RequestDeposit` up to its first write to an account.** The checks, and the block with what the request is made of. -/
theorem deposit_prepared {arr data program : UInt64} {s t : SvmState} (i : Input s arr 11)
    (stack : 4096 ≤ s.stackSp.toNat) (run : requestDeposit arr data program s = .ok () t) :
    IsPool s (role s arr 1) program ∧ Purse s (role s arr 5) (nameOf s arr 0) ∧ Unused s (role s arr 4) ∧
      ∃ said b y, (Near s data → said = depositSays s data) ∧ Fill s (asks s arr 10 5 6 program said) b 600 y noted ∧
        depositHead arr data program s = .ok (role s arr 1 + 88, b) y ∧ depositEnd arr data (role s arr 1 + 88) b y = .ok () t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  have ne (j : UInt64) (l : j.toNat < 11) := near (i.acc j l) top
  rw [deposit_split] at run
  obtain ⟨_, _, c1, run⟩ := bind_ok.mp run
  obtain rfl := (asker_ok c1).symm
  obtain ⟨p, z, c2, run⟩ := bind_ok.mp (past_acc run)
  obtain ⟨rfl, us, isPool⟩ := pool_ok c2 (by omega)
  obtain ⟨_, _, c3, run⟩ := bind_ok.mp run
  obtain ⟨e3, -, c5, -⟩ := deposit_checked c3
  obtain rfl := e3.symm
  rw [show role z arr 5 = role s arr 5 from i.same us.ran 5 (by decide),
    show nameOf z arr 0 = nameOf s arr 0 from (congrArg (fun x => readPubkey z (x + 8)) (i.same us.ran 0 (by decide))).trans
      (us.name (ne 0 (by decide)).1 (by decide))] at c5
  have c5 := c5.back us (ne 5 (by decide))
  obtain ⟨b, y0, al, run⟩ := bind_ok.mp run
  have g0 := block_begun (f := asks s arr 10 5 6 program (depositSays s data)) us (setting_ok c2) al (by omega) top
  have r0 := g0.uses.room
  obtain ⟨_, y1, st, run⟩ := bind_ok.mp run
  have g1 := started st i (by decide) g0 rfl rfl (by omega)
  obtain ⟨_, y2, nt, run⟩ := bind_ok.mp run
  obtain ⟨said, told, g2⟩ := (deposit_noted g1 i nt).close
  obtain ⟨_, y3, c6, run⟩ := bind_ok.mp run
  have r2 := g2.uses.room
  obtain ⟨g3, free⟩ := request_free c6 g2 (by simp) rfl (ne 4 (by decide)).1 (by omega)
  exact ⟨isPool, c5, free, said, b, y3, told, g3, bind_ok.mpr ⟨_, _, c1, bind_ok.mpr ⟨_, _, acc_ok.mpr ⟨rfl, rfl⟩, bind_ok.mpr ⟨_, _, c2,
    bind_ok.mpr ⟨_, _, c3, bind_ok.mpr ⟨_, _, al, bind_ok.mpr ⟨_, _, st, bind_ok.mpr ⟨_, _, nt, bind_ok.mpr ⟨_, _, c6, rfl⟩⟩⟩⟩⟩⟩⟩⟩, run⟩

/-! ### RequestDeposit -/

/-- **`RequestDeposit`** writes a counter of the pool, the user, the deposit escrow, the user's quote account and the new request.
    Nothing occupied the request's address, and the request has its mark afterwards. If the instruction's data lie above the
    stack in use, its record holds what the data say (`Filed`). -/
theorem deposit_asked {arr data program : UInt64} {s t : SvmState} {room : UInt64 → Nat} (i : Input s arr 11) (own : Near s program)
    (stack : 4096 ≤ s.stackSp.toNat) (run : requestDeposit arr data program s = .ok () t) (spaced : Spaced room s arr 11)
    (lens : Lengths room s arr 11) (kp : KeyApart s arr 1 [0, 3, 5]) (kq : KeyApart s arr 1 [4]) :
    IsPool s (role s arr 1) program ∧ Purse s (role s arr 5) (nameOf s arr 0) ∧ Unused s (role s arr 4) ∧
      Receipt t (role s arr 4) ∧
      (Near s data → Filed t (role s arr 4) kindDeposit.toUInt8 0 (s.readU32 (data + 17)) 0 (nameOf s arr 1) (nameOf s arr 0)
        (nameOf s arr 5) (nameOf s arr 6) (s.readU64 (data + 1)) (s.readU64 (data + 9)) 0) ∧
      Passes s t arr 11 1 [4] [0, 3, 5] := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  obtain ⟨isPool, token, free, said, b, y, told, g, -, go⟩ := deposit_prepared i stack run
  have sl (j : UInt64) (l : j.toNat < 11) : Slots s arr 11 (role s arr j) := ⟨j, l, rfl⟩
  let V := Opens s arr 1 [0, 3, 4, 5]
  have v (j : UInt64) (m : j ∈ [(0 : UInt64), 3, 4, 5]) : V (role s arr j) := .inr ⟨j, m, rfl⟩
  have sub : ∀ x, V x → Slots s arr 11 x := by
    rintro x (rfl | ⟨j, m, rfl⟩)
    · exact sl 1 (by decide)
    · exact sl j (small (n := 11) rfl j m)
  have two : role s arr 4 ≠ role s arr 1 := fun q => kq 4 (by simp) (congrArg (fun x => readPubkey s (x + 8)) q.symm)
  have a1 := i.acc 1 (by decide)
  have p0 : Goes 600 room (Slots s arr 11) V (role s arr 1) s y :=
    .uses g.uses g.setting (housed_slots i spaced lens) top a1
  unfold depositEnd at go
  obtain ⟨_, y1, rs, go⟩ := bind_ok.mp (past_load go)
  have g1 : Goes 0 room (Slots s arr 11) V (role s arr 1) y y1 :=
    raised rs p0.lets.housed (sl 1 (by decide)) (.inl rfl) (by decide) fun q h => by
      unfold LpPassing.Kept at h; rw [show Pool.pendingDepositQuote.toNat = 560 from rfl]; omega
  have p1 := p0.trans g1 sub
  have note1 := g.note.ran g1.ran
  have go := past_acc go
  have go := past_load go
  obtain ⟨_, _, rf, go⟩ := bind_ok.mp go
  obtain rfl := (reads rf).symm
  obtain ⟨_, y2, cr, go⟩ := bind_ok.mp go
  have r1 := p1.ran.room; have r1' := p1.ran.low
  have nm1 (j : UInt64) (l : j.toNat < 11) : readPubkey y1 (role s arr j + 8) = nameOf s arr j := p1.lets.names _ (sl j l)
  obtain ⟨g2, -⟩ := request_opened (p := role s arr 1) (V := V) cr note1 (by simp) (by simp) (by simp) (by simp) (by omega) (by omega)
    ⟨Nat.le_trans r1' own.1, own.2⟩ p1.lets.housed (sl 0 (by decide)) (sl 4 (by decide)) (v 0 (by simp)) (v 4 (by simp))
    (sl 1 (by decide)) sub (by
      rw [nm1 1 (by decide), ← asks_user, nm1 0 (by decide)]; exact kp 0 (by simp)) (by
      rw [nm1 1 (by decide), ← asks_request, nm1 4 (by decide)]; exact kq 4 (by simp))
  have p2 := p1.trans g2 sub
  have r2 := p2.ran.room; have r2' := p2.ran.low
  have to (j : UInt64) (l : j.toNat < 11) : y2.readU64 (arr + 8 * j) = role s arr j := i.same p2.ran j l
  have nm2 (j : UInt64) (l : j.toNat < 11) : readPubkey y2 (role s arr j + 8) = nameOf s arr j := p2.lets.names _ (sl j l)
  have go := past_acc go
  have go := past_acc go
  have go := past_acc go
  have go := past_acc go
  have go := past_acc go
  rw [to 9 (by decide), to 5 (by decide), to 8 (by decide), to 3 (by decide), to 0 (by decide)] at go
  obtain ⟨g3, mark⟩ := request_ended (p := role s arr 1) go (note1.ran g2.ran) p2.lets.housed (by omega) (by omega)
    (sl 5 (by decide)) (sl 8 (by decide)) (sl 3 (by decide)) (sl 0 (by decide)) (sl 4 (by decide)) (sl 1 (by decide)) two
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨sl 1 (by decide), sl 0 (by decide), sl 5 (by decide), sl 6 (by decide)⟩)
    (by rw [nm2 1 (by decide), nm2 5 (by decide)]; exact kp 5 (by simp))
    (by rw [nm2 1 (by decide), nm2 3 (by decide)]; exact kp 3 (by simp))
  have p3 := p2.trans (goes_more (W := V) g3 fun x q => by
    rcases q with rfl | rfl | rfl
    · exact v 5 (by simp)
    · exact v 3 (by simp)
    · exact v 4 (by simp)) sub
  refine ⟨isPool, token, free, mark.mark, fun q => ?_, goes_apart p3 i spaced (own := [4]) (js := [0, 3, 5]) (fun j m => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m ⊢
    rcases m with rfl | rfl | rfl | rfl <;> simp) fun _ no => no.elim⟩
  obtain rfl := told q
  exact { mark with
    nonce := mark.nonce.trans (UInt32.toUInt32_toUInt64 _)
    pool := mark.pool.trans (nm2 1 (by decide)), user := mark.user.trans (nm2 0 (by decide))
    quote := mark.quote.trans (nm2 5 (by decide)), share := mark.share.trans (nm2 6 (by decide)) }

/-! ### RequestRedeem -/

/-- A state `u` in which the run that began in `s` may create the account `lot`: the stack has the room that `createRecord` needs
    and ends below the accounts, the program id lies above it, the called programs are those of `s`, the accounts of the
    instruction lie as they should and have their keys, and the account `lot` has the header, except the lamports, and the
    first 4,104 bytes of data that it had in `s`. -/
structure Creating (room : UInt64 → Nat) (s : SvmState) (arr program : UInt64) (n : Nat) (lot : UInt64) (u : SvmState) : Prop where
  stack : 480 ≤ u.stackSp.toNat
  top : u.stackSp.toNat < ACC_MEM_LO.toNat
  own : Near u program
  setting : settingOf u = settingOf s
  housed : Housed room (Slots s arr n) u
  names : ∀ y, Slots s arr n y → readPubkey u (y + 8) = readPubkey s (y + 8)
  still : Same (role s arr lot) s u

/-- **What the history takes from the System program.** If the address of the new lot has no data at the entry and belongs to the
    System program, then the word of the lot's shares is zero after every accepted `createRecord` for the lot, with the program id
    of the instruction, that begins in a state as `Creating` describes it. The amount of the funding and the place of the
    seeds are any; that such a state is reached by the run is not asked. The System program allocates only at an address without
    data that belongs to it, and the runtime fills the new bytes with zeros. -/
def Zeroes (room : UInt64 → Nat) (s : SvmState) (arr program : UInt64) (n : Nat) (sys lot : UInt64) : Prop :=
  readPubkey s (role s arr sys + 8) = ⟨0, 0, 0, 0⟩ → Unused s (role s arr lot) →
    ∀ (fund seeds : UInt64) (u v : SvmState), Creating room s arr program n lot u →
      createRecord (role s arr 0) (role s arr sys) (role s arr lot) program fund lotSize seeds u = .ok () v →
      v.readU64 (role s arr lot + 88 + Lot.lock) = 0

/-- The run so far, from the entry `s` to `z`, with the block. It has made at most accounts of `D` a lot or an epoch record. -/
structure Stage (s : SvmState) (f : UInt64 → UInt64) (b : UInt64) (room : UInt64 → Nat) (K V : UInt64 → Prop) (p : UInt64) (k : Nat)
    (z : SvmState) (m : List UInt64) (D : UInt64 → Prop := fun _ => False) : Prop where
  goes : Goes k room K V p s z D
  calls : Toward (f Ask.system) s z
  note : Note f b z m
  top : b.toNat + 144 ≤ s.stackSp.toNat

section
variable {f : UInt64 → UInt64} {b p : UInt64} {room : UInt64 → Nat} {K V : UInt64 → Prop} {k j : Nat} {s z t : SvmState}
  {m : List UInt64}

theorem Stage.step {D : UInt64 → Prop} (h : Stage s f b room K V p k z m D) (g : Goes j room K V p z t D) (sub : ∀ y, V y → K y)
    (c : Toward (f Ask.system) z t) : Stage s f b room K V p (k + j) t m D := ⟨h.goes.trans g sub, h.calls.trans c, h.note.ran g.ran, h.top⟩

/-- A word of the block that is not noted. -/
theorem Stage.put (h : Stage s f b room K V p k z m) {o v : UInt64} {u : Unit} (run : storeU64 b o v z = .ok u t)
    (d : beside o m = true) (kp : K p) (sub : ∀ y, V y → K y) : Stage s f b room K V p k t m := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have d := beside_is d
  have h1 := h.note.low; have h2 := h.note.high; have h3 := h.top
  have ad (o : UInt64) (l : o.toNat + 8 ≤ 144) : (b + o).toNat = b.toNat + o.toNat := plus (by omega)
  have eo := ad o d.1
  have w := stored64 run (by omega)
  have g := h.goes
  have a := g.lets.housed.accounts p kp
  have pool : Same p z t := fun y r => w.mem y (.inr (by have := a.1; have := r.1; omega))
  refine ⟨⟨⟨fun y l l' => (w.mem y (.inr (by omega))).trans (g.ran.mem y l l'), by rw [w.sp]; exact g.ran.low,
      by rw [w.sp]; exact g.ran.room⟩,
    g.lets.trans (Lets.low g.lets.housed (setting_ok run) fun y l => w.mem y (.inr (by omega))) sub, g.head.trans (heading_of pool),
    fun q h => (pool.word a h.small).trans (g.words q h)⟩, h.calls.trans (.none w.calls), ⟨by rw [w.sp]; exact h1, h2, fun x i => ?_⟩, h3⟩
  obtain ⟨l, e⟩ := h.note.words x i
  have ex := ad x l
  have q := d.2 x i
  exact ⟨l, (w.r64 (by omega) (by omega)).trans e⟩
end

/-- The words that `requestRedeem` writes into the block after the first ones. -/
def redeemNotes (arr data flags b : UInt64) : SolanaM Unit := do
  storeU64 b Ask.quoteAcc (← acc arr 6)
  storeU64 b Ask.shareAcc (← acc arr 5)
  storeU64 b Ask.system (← acc arr 9)
  storeU64 b Ask.nonce (← loadU32 data 22).toUInt64
  storeU64 b Ask.kind kindRedemption
  storeU64 b Ask.flags flags
  storeU64 b Ask.lot (← loadU32 data 18).toUInt64
  storeU64 b Ask.maxForfeit (← loadU64 data 26)

/-- The last steps of `requestRedeem`, after the creations. -/
def redeemEnd (arr data b : UInt64) : SolanaM Unit := do
  let shares ← loadU64 data 1
  tokenTransferChecked (← acc arr 8) (← acc arr 5) (← acc arr 7) (← acc arr 3) (← acc arr 0) shares 6
  writeRequest b

/-- Without the flag that excludes a lot, account 10 has to be writable. -/
def lotWritable (arr : UInt64) (c : Bool) : SolanaM Unit := if c = true then acc arr 10 >>= fun a =>
    Wrapper.requireWritable a else pure ()

theorem asker_lot {arr : UInt64} {c : Bool} {u : Unit} {s t : SvmState} (h : lotWritable arr c s = .ok u t) : t = s := by
  unfold lotWritable at h
  split at h
  · exact writes_ok (past_acc h)
  · exact (pure_ok.mp h).2

/-- The step that creates the request, and the lot unless the flag `none` excludes it. -/
def redeemOpen (arr data p b : UInt64) (none : Bool) : SolanaM Unit :=
  if none = true then openWithoutLot b p data else acc arr 10 >>= fun lot => openWithLot b p data lot

/-- `requestRedeem` after the check of the writable accounts. -/
def redeemRest (arr data program flags : UInt64) : SolanaM Unit := do
  let p ← lpPool (← acc arr 1) program
  checkRedeem arr data p
  let b ← stackAlloc Ask.block
  startAsk b arr data program
  redeemNotes arr data flags b
  checkNewRequest b
  redeemOpen arr data p b (!(flags &&& flagNoLock == 0))
  redeemEnd arr data b

theorem redeem_split (arr data program : UInt64) : requestRedeem arr data program = (do
    let x ← loadU8 data 17
    checkAsker arr
    lotWritable arr (x.toUInt64 &&& flagNoLock == 0)
    redeemRest arr data program x.toUInt64) := by
  unfold requestRedeem redeemRest startAsk redeemNotes redeemEnd redeemOpen lotWritable
  refine congrArg _ (funext fun x => ?_)
  dsimp only
  cases x.toUInt64 &&& flagNoLock == 0 <;>
    simp only [bind_assoc, pure_bind, ite_true, ite_false, Bool.false_eq_true, Bool.not_true, Bool.not_false]

theorem redeem_noted {arr data flags program b : UInt64} {s z t : SvmState} {k : Nat} {u : Unit}
    (g : Both (Near s data) s (asks s arr 9 6 5 program (redeemSays s data)) b k z [Ask.program, Ask.request, Ask.pool, Ask.user]
      [Ask.minOut, Ask.amount, Ask.program, Ask.request, Ask.pool, Ask.user]) (i : Input s arr 11)
    (ef : flags = (s.readU8 (data + 17)).toUInt64)
    (run : redeemNotes arr data flags b z = .ok u t) :
    Both (Near s data) s (asks s arr 9 6 5 program (redeemSays s data)) b k t seated noted := by
  unfold redeemNotes at run
  have run := past_acc run
  rw [show z.readU64 (arr + 8 * 6) = role s arr 6 from i.same g.some.uses.ran 6 (by decide)] at run
  obtain ⟨_, z1, s1, h⟩ := bind_ok.mp run
  have g := g.add s1 rfl rfl asks_quote
  have h := past_acc h
  rw [show z1.readU64 (arr + 8 * 5) = role s arr 5 from i.same g.some.uses.ran 5 (by decide)] at h
  obtain ⟨_, z2, s2, h⟩ := bind_ok.mp h
  have g := g.add s2 rfl rfl asks_share
  have h := past_acc h
  rw [show z2.readU64 (arr + 8 * 9) = role s arr 9 from i.same g.some.uses.ran 9 (by decide)] at h
  obtain ⟨_, _, s3, h⟩ := bind_ok.mp h
  have g := g.add s3 rfl rfl asks_system
  obtain ⟨n, _, l4, h⟩ := bind_ok.mp h
  obtain ⟨e4, q4⟩ := load32_ok.mp l4
  rw [q4] at h
  obtain ⟨_, _, s4, h⟩ := bind_ok.mp h
  have g := g.say s4 rfl rfl fun q => by rw [e4, half g.some.uses q (by decide)]; rfl
  obtain ⟨_, _, s5, h⟩ := bind_ok.mp h
  have g := g.say s5 rfl rfl fun _ => rfl
  obtain ⟨_, _, s6, h⟩ := bind_ok.mp h
  have g := g.say s6 rfl rfl fun _ => ef
  obtain ⟨n, _, l7, h⟩ := bind_ok.mp h
  obtain ⟨e7, q7⟩ := load32_ok.mp l7
  rw [q7] at h
  obtain ⟨_, _, s7, h⟩ := bind_ok.mp h
  have g := g.say s7 rfl rfl fun q => by rw [e7, half g.some.uses q (by decide)]; rfl
  exact g.say (past_load h) rfl rfl fun q => g.some.uses.word q (by decide)

/-- The flag in the data of the instruction that excludes a lot. -/
def Lotless (s : SvmState) (data : UInt64) : Prop := (!((s.readU8 (data + 17)).toUInt64 &&& flagNoLock == 0)) = true

/-- `requestRedeem` up to its first write to an account. It returns the pool's data, the block and the flags. -/
def redeemHead (arr data program : UInt64) : SolanaM (UInt64 × UInt64 × UInt64) := do
  let x ← loadU8 data 17
  checkAsker arr
  lotWritable arr (x.toUInt64 &&& flagNoLock == 0)
  let p ← lpPool (← acc arr 1) program
  checkRedeem arr data p
  let b ← stackAlloc Ask.block
  startAsk b arr data program
  redeemNotes arr data x.toUInt64 b
  checkNewRequest b
  pure (p, b, x.toUInt64)

/-- **`RequestRedeem` up to its first write to an account.** The checks, and the block with what the request is made of. -/
theorem redeem_prepared {arr data program : UInt64} {s t : SvmState} (i : Input s arr 11)
    (stack : 4096 ≤ s.stackSp.toNat) (run : requestRedeem arr data program s = .ok () t) :
    IsPool s (role s arr 1) program ∧ readPubkey s (role s arr 9 + 8) = ⟨0, 0, 0, 0⟩ ∧
      Purse s (role s arr 5) (nameOf s arr 0) ∧ Unused s (role s arr 4) ∧
      ∃ said b y w, (Near s data → said = redeemSays s data) ∧ Fill s (asks s arr 9 6 5 program said) b 600 y noted ∧
        redeemHead arr data program s = .ok (role s arr 1 + 88, b, (s.readU8 (data + 17)).toUInt64) y ∧
        redeemOpen arr data (role s arr 1 + 88) b (!((s.readU8 (data + 17)).toUInt64 &&& flagNoLock == 0)) y = .ok () w ∧
        redeemEnd arr data b w = .ok () t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  have ne (j : UInt64) (l : j.toNat < 11) := near (i.acc j l) top
  rw [redeem_split] at run
  have run := past_byte run
  generalize ef : (s.readU8 (data + 17)).toUInt64 = flags at run ⊢
  replace ef := ef.symm
  obtain ⟨_, _, c1, run⟩ := bind_ok.mp run
  obtain rfl := (asker_ok c1).symm
  obtain ⟨_, _, c2, run⟩ := bind_ok.mp run
  obtain rfl := (asker_lot c2).symm
  have w1 := c2
  unfold redeemRest at run
  obtain ⟨p, z, c2, run⟩ := bind_ok.mp (past_acc run)
  obtain ⟨rfl, us, isPool⟩ := pool_ok c2 (by omega)
  obtain ⟨_, _, c3, run⟩ := bind_ok.mp run
  obtain ⟨e3, c4, c5, -⟩ := redeem_checked c3
  obtain rfl := e3.symm
  rw [show role z arr 9 = role s arr 9 from i.same us.ran 9 (by decide), us.name (ne 9 (by decide)).1 (by decide)] at c4
  rw [show role z arr 5 = role s arr 5 from i.same us.ran 5 (by decide),
    show nameOf z arr 0 = nameOf s arr 0 from (congrArg (fun x => readPubkey z (x + 8)) (i.same us.ran 0 (by decide))).trans
      (us.name (ne 0 (by decide)).1 (by decide))] at c5
  have c5 := c5.back us (ne 5 (by decide))
  obtain ⟨b, y0, al, run⟩ := bind_ok.mp run
  have g0 := block_begun (f := asks s arr 9 6 5 program (redeemSays s data)) us (setting_ok c2) al (by omega) top
  have r0 := g0.uses.room
  obtain ⟨_, y1, st, run⟩ := bind_ok.mp run
  have g1 := started st i (by decide) g0 rfl rfl (by omega)
  obtain ⟨_, y2, nt, run⟩ := bind_ok.mp run
  obtain ⟨said, told, g2⟩ := (redeem_noted g1 i ef nt).close
  obtain ⟨_, y3, c6, run⟩ := bind_ok.mp run
  have r2 := g2.uses.room
  obtain ⟨g3, free⟩ := request_free c6 g2 (by simp) rfl (ne 4 (by decide)).1 (by omega)
  obtain ⟨_, w, op, run⟩ := bind_ok.mp run
  exact ⟨isPool, c4, c5, free, said, b, y3, w, told, g3, bind_ok.mpr ⟨_, _, load8_ok.mpr ⟨rfl, rfl⟩, bind_ok.mpr ⟨_, _, c1,
    bind_ok.mpr ⟨_, _, ef ▸ w1, bind_ok.mpr ⟨_, _, acc_ok.mpr ⟨rfl, rfl⟩, bind_ok.mpr ⟨_, _, c2, bind_ok.mpr ⟨_, _, c3,
    bind_ok.mpr ⟨_, _, al, bind_ok.mpr ⟨_, _, st, bind_ok.mpr ⟨_, _, ef ▸ nt, bind_ok.mpr ⟨_, _, c6, by rw [ef]; rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, op, run⟩

theorem opens_slots {s : SvmState} {arr : UInt64} {n : Nat} {js : List UInt64} (big : 1 < n) (l : js.all (fun j => decide
    (j.toNat < n)) = true) :
    ∀ x, Opens s arr 1 js x → Slots s arr n x := by
  rintro x (rfl | ⟨j, m, rfl⟩)
  · exact ⟨1, big, rfl⟩
  · exact ⟨j, small l j m, rfl⟩

/-- `raise`, as the redemption request uses it: the amount is a word of the block. -/
theorem shares_pending {s z t : SvmState} {arr b n : UInt64} {f : UInt64 → UInt64} {room : UInt64 → Nat} {js : List UInt64}
    {k : Nat}
    {u : Unit} {m : List UInt64} (g : Stage s f b room (Slots s arr 11) (Opens s arr 1 js) (role s arr 1) k z m)
    (l : js.all (fun j => decide (j.toNat < 11)) = true) (h : raise (role s arr 1 + 88 + Pool.pendingRedeemShares) n z = .ok u t) :
    Stage s f b room (Slots s arr 11) (Opens s arr 1 js) (role s arr 1) k t m :=
  g.step (raised h g.goes.lets.housed ⟨1, by decide, rfl⟩ (.inl rfl) (by decide) fun q h => by
    unfold LpPassing.Kept at h; rw [show Pool.pendingRedeemShares.toNat = 568 from rfl]; omega) (opens_slots (by decide) l)
    (.none ((quiet _ _).2.1 _ _ h))

/-- The creation of the request in a run of `RequestRedeem`. -/
theorem redeem_created {s z t : SvmState} {arr program b : UInt64} {room : UInt64 → Nat} {js : List UInt64} {k : Nat} {u : Unit}
    (g : Stage s (asks s arr 9 6 5 program said) b room (Slots s arr 11) (Opens s arr 1 js) (role s arr 1) k z noted)
    (i : Input s arr 11) (own : Near s program) (l : js.all (fun j => decide (j.toNat < 11)) = true) (z0 : 0 ∈ js) (z4 : 4 ∈ js)
    (stack : k + 712 ≤ s.stackSp.toNat) (k0 : nameOf s arr 1 ≠ nameOf s arr 0) (k4 : nameOf s arr 1 ≠ nameOf s arr 4)
    (h : createRequest b z = .ok u t) :
    Stage s (asks s arr 9 6 5 program said) b room (Slots s arr 11) (Opens s arr 1 js) (role s arr 1) (k + 712) t noted := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have r := g.goes.ran.room; have r' := g.goes.ran.low
  have sl (j : UInt64) (l : j.toNat < 11) : Slots s arr 11 (role s arr j) := ⟨j, l, rfl⟩
  have sub := opens_slots (s := s) (arr := arr) (n := 11) (by decide) l
  have nm (j : UInt64) (l : j.toNat < 11) : readPubkey z (role s arr j + 8) = nameOf s arr j := g.goes.lets.names _ (sl j l)
  obtain ⟨go, calls⟩ := request_opened (p := role s arr 1) h g.note (by simp) (by simp) (by simp) (by simp) (by omega) (by omega)
    ⟨Nat.le_trans r' own.1, own.2⟩ g.goes.lets.housed (sl 0 (by decide)) (sl 4 (by decide)) (.inr ⟨0, z0, rfl⟩) (.inr ⟨4, z4, rfl⟩)
    (sl 1 (by decide)) sub (by rw [nm 1 (by decide), ← asks_user, nm 0 (by decide)]; exact k0)
    (by rw [nm 1 (by decide), ← asks_request, nm 4 (by decide)]; exact k4)
  exact g.step go sub calls

/-- Without a lot. -/
theorem unlotted_opened {s z t : SvmState} {arr data program b : UInt64} {room : UInt64 → Nat} {k : Nat} {u : Unit}
    (g : Stage s (asks s arr 9 6 5 program said) b room (Slots s arr 11) (Opens s arr 1 [0, 4]) (role s arr 1) k z noted)
    (i : Input s arr 11) (own : Near s program) (stack : k + 712 ≤ s.stackSp.toNat) (k0 : nameOf s arr 1 ≠ nameOf s arr 0)
    (k4 : nameOf s arr 1 ≠ nameOf s arr 4) (h : openWithoutLot b (role s arr 1 + 88) data z = .ok u t) :
    Stage s (asks s arr 9 6 5 program said) b room (Slots s arr 11) (Opens s arr 1 [0, 4]) (role s arr 1) (k + 712) t noted := by
  unfold openWithoutLot at h
  have h := past_load h
  obtain ⟨_, _, rs, h⟩ := bind_ok.mp h
  have g := shares_pending g rfl rs
  obtain ⟨_, _, rf, h⟩ := bind_ok.mp h
  obtain rfl := (reads rf).symm
  have h := past_load h
  obtain ⟨_, _, rq, h⟩ := bind_ok.mp h
  obtain rfl := (reads rq).symm
  obtain ⟨_, _, st, h⟩ := bind_ok.mp h
  have g := g.put st rfl ⟨1, by decide, rfl⟩ (opens_slots (by decide) rfl)
  exact redeem_created g i own rfl (by simp) (by simp) stack k0 k4 h

/-- With a lot, up to its creation. Nothing occupied its address. -/
theorem lotted_prepared {s z t : SvmState} {arr data program b : UInt64} {room : UInt64 → Nat} {k : Nat} {u : Unit}
    (g : Stage s (asks s arr 9 6 5 program said) b room (Slots s arr 11) (Opens s arr 1 [0, 4]) (role s arr 1) k z noted)
    (start : Uses k s z) (i : Input s arr 11) (own : Near s program) (stack : k + 944 ≤ s.stackSp.toNat)
    (k0 : nameOf s arr 1 ≠ nameOf s arr 0) (k4 : nameOf s arr 1 ≠ nameOf s arr 4)
    (h : openWithLot b (role s arr 1 + 88) data (role s arr 10) z = .ok u t) :
    Unused s (role s arr 10) ∧ ∃ y fund bump,
      Stage s (asks s arr 9 6 5 program said) b room (Slots s arr 11) (Opens s arr 1 [0, 4]) (role s arr 1) (k + 944) y noted ∧
      reserveLot b (role s arr 1 + 88) (role s arr 10) fund bump y = .ok u t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have r := g.goes.ran.room; have r' := g.goes.ran.low
  have nr := (near (s := s) (i.acc 10 (by decide)) (by omega)).1
  have sub := opens_slots (s := s) (arr := arr) (n := 11) (js := [0, 4]) (by decide) rfl
  unfold openWithLot at h
  obtain ⟨bump, _, nl, h⟩ := bind_ok.mp h
  obtain ⟨us, free⟩ := lot_free nl ⟨Nat.le_trans r' nr.1, nr.2⟩ (by omega)
  have g := g.step (.uses us (setting_ok nl) g.goes.lets.housed (by omega) (i.acc 1 (by decide))) sub (.none us.calls)
  have h := past_load h
  obtain ⟨_, _, rs, h⟩ := bind_ok.mp h
  have g := shares_pending g rfl rs
  obtain ⟨_, _, rf, h⟩ := bind_ok.mp h
  obtain rfl := (reads rf).symm
  obtain ⟨fund, _, rf, h⟩ := bind_ok.mp h
  obtain rfl := (reads rf).symm
  have h := past_load h
  obtain ⟨_, _, rq, h⟩ := bind_ok.mp h
  obtain rfl := (reads rq).symm
  obtain ⟨_, _, rq, h⟩ := bind_ok.mp h
  obtain rfl := (reads rq).symm
  obtain ⟨_, _, st, h⟩ := bind_ok.mp h
  have g := g.put st rfl ⟨1, by decide, rfl⟩ sub
  obtain ⟨_, y, cr, h⟩ := bind_ok.mp h
  have g := redeem_created g i own rfl (by simp) (by simp) (by omega) k0 k4 cr
  exact ⟨⟨(start.word nr (by decide)).symm.trans free.1, (start.name nr (by decide)).symm.trans free.2⟩, y, fund, bump, g, h⟩

/-- **The lot is created.** It has its mark, and no share, by the premise on the System program. -/
theorem lotted_opened {s z t : SvmState} {arr data program b : UInt64} {room : UInt64 → Nat} {k : Nat} {u : Unit}
    (g : Stage s (asks s arr 9 6 5 program said) b room (Slots s arr 11) (Opens s arr 1 [0, 4]) (role s arr 1) k z noted)
    (start : Uses k s z) (i : Input s arr 11) (spaced : Spaced room s arr 11) (own : Near s program)
    (stack : k + 1656 ≤ s.stackSp.toNat) (k0 : nameOf s arr 1 ≠ nameOf s arr 0) (k4 : nameOf s arr 1 ≠ nameOf s arr 4)
    (kl : nameOf s arr 1 ≠ nameOf s arr 10) (ks : KeyApart s arr 10 [0, 4]) (sys : readPubkey s (role s arr 9 + 8) = ⟨0, 0, 0, 0⟩)
    (zero : Zeroes room s arr program 11 9 10) (h : openWithLot b (role s arr 1 + 88) data (role s arr 10) z = .ok u t) :
    Unused s (role s arr 10) ∧
      Stage s (asks s arr 9 6 5 program said) b room (Slots s arr 11) (Opens s arr 1 [0, 4, 10]) (role s arr 1) (k + 1656) t noted
        (fun y => y = role s arr 10) ∧
      t.readU64 (role s arr 10 + 88) = lotMagic ∧ t.readU64 (role s arr 10 + 88 + Lot.lock) = 0 := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have a10 : Account (role s arr 10) := i.acc 10 (by decide)
  have sl (j : UInt64) (l : j.toNat < 11) : Slots s arr 11 (role s arr j) := ⟨j, l, rfl⟩
  obtain ⟨free, y, fund, bump, g, h⟩ := lotted_prepared g start i own (by omega) k0 k4 h
  have r := g.goes.ran.room; have r' := g.goes.ran.low
  have sub := opens_slots (s := s) (arr := arr) (n := 11) (js := [0, 4]) (by decide) rfl
  have sub' := opens_slots (s := s) (arr := arr) (n := 11) (js := [0, 4, 10]) (by decide) rfl
  obtain ⟨x, v, us, set, made, ⟨seeds, run⟩, set', wr, mark⟩ := lot_made h g.note (by simp) (by simp) (by simp) (by omega)
      (by omega)
    (i.acc 0 (by decide)) a10 ⟨Nat.le_trans r' own.1, own.2⟩
  have g1 := g.step (.uses us set g.goes.lets.housed (by omega) (i.acc 1 (by decide))) sub (.none us.calls)
  have still : Same (role s arr 10) s x := g1.goes.lets.spares _ a10 (fun y ⟨j, l, e⟩ => e ▸ spaced j 10 l (by decide))
    fun _ y m => by
      rcases m with rfl | ⟨j, m, rfl⟩
      · exact kl.symm
      · exact ks j m
  have x1 := us.room; have x2 := us.low
  have empty := zero sys free fund seeds x v ⟨by omega, by omega, ⟨by have := own.1; omega, own.2⟩, g1.goes.lets.setting,
    g1.goes.lets.housed, g1.goes.lets.names, still⟩ run
  have nm (j : UInt64) (l : j.toNat < 11) : readPubkey x (role s arr j + 8) = nameOf s arr j := g1.goes.lets.names _ (sl j l)
  have wide : Stage s (asks s arr 9 6 5 program said) b room (Slots s arr 11) (Opens s arr 1 [0, 4, 10]) (role s arr 1) _ x noted
      (fun y => y = role s arr 10) :=
    ⟨(goes_more g1.goes fun y m => m.imp id fun ⟨j, m, e⟩ => ⟨j, by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m ⊢
      exact m.elim .inl fun m => .inr (.inl m), e⟩).allow fun _ no => no.elim, g1.calls, g1.note, g1.top⟩
  have g2 := wide.step ((made_goes made g1.goes.lets.housed (sl 0 (by decide)) (sl 10 (by decide)) (.inr ⟨0, by simp, rfl⟩)
    (.inr ⟨10, by simp, rfl⟩) (sl 1 (by decide)) (by rw [← asks_user, nm 1 (by decide), nm 0 (by decide)]; exact k0)
    (by rw [nm 1 (by decide), nm 10 (by decide)]; exact kl)).allow fun _ no => no.elim) sub'
    (created_toward run (by omega) (by omega) (i.acc 0 (by decide)) a10 ⟨Nat.le_trans x2 (Nat.le_trans r' own.1), own.2⟩)
  have g3 := g2.step (data_goes g2.goes.lets.housed (sl 10 (by decide)) (.inr ⟨10, by simp, rfl⟩) (sl 1 (by decide))
    (fun q => kl (congrArg (fun x => readPubkey s (x + 8)) q.symm)) set' wr (by decide) (.inr rfl)) sub' (.none wr.calls)
  have e88 : (role s arr 10 + 88).toNat = (role s arr 10).toNat + 88 := plus (n := 88) (by have := a10.2; simp; omega)
  have e96 := field_at a10 (o := Lot.lock) (by decide)
  have n96 : Lot.lock.toNat = 96 := rfl
  have big := a10.2
  exact ⟨free, ⟨g3.goes.wide (by omega), g3.calls, g3.note, g3.top⟩, mark, (wr.r64 (by omega) (by omega)).trans empty⟩

/-- **`RequestRedeem`** writes a counter of the pool, the user, the share escrow, the user's share account, the new request and the
    new lot. Nothing occupied the addresses of the two. The request has its mark afterwards, and if the instruction's data lie
    above the stack in use, its record holds what the data say (`Filed`). The lot has the mark of a lot and holds
    no share, which rests on `Zeroes`. If the request excludes a lot, the premise `alone` says that the list repeats the request in
    the place of the lot. -/
theorem redeem_asked {arr data program : UInt64} {s t : SvmState} {room : UInt64 → Nat} (i : Input s arr 11) (own : Near s program)
    (stack : 4096 ≤ s.stackSp.toNat) (run : requestRedeem arr data program s = .ok () t) (spaced : Spaced room s arr 11)
    (lens : Lengths room s arr 11) (kp : KeyApart s arr 1 [0, 3, 5]) (kq : KeyApart s arr 1 [4, 10])
    (alone : Lotless s data → role s arr 10 = role s arr 4)
    (lot : ¬ Lotless s data → KeyApart s arr 10 [0, 3, 4, 5] ∧ Zeroes room s arr program 11 9 10) :
    IsPool s (role s arr 1) program ∧ Purse s (role s arr 5) (nameOf s arr 0) ∧ Unused s (role s arr 4) ∧
      Receipt t (role s arr 4) ∧
      (Near s data → Filed t (role s arr 4) kindRedemption.toUInt8 (s.readU8 (data + 17)) (s.readU32 (data + 22))
        (s.readU32 (data + 18)) (nameOf s arr 1) (nameOf s arr 0) (nameOf s arr 6) (nameOf s arr 5) (s.readU64 (data + 1))
        (s.readU64 (data + 9)) (s.readU64 (data + 26))) ∧
      (role s arr 10 = role s arr 4 ∨ Unused s (role s arr 10) ∧ t.readU64 (role s arr 10 + 88) = lotMagic ∧
        t.readU64 (role s arr 10 + 88 + Lot.lock) = 0) ∧
      Passes s t arr 11 1 [4, 10] [0, 3, 5] := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  have sl (j : UInt64) (l : j.toNat < 11) : Slots s arr 11 (role s arr j) := ⟨j, l, rfl⟩
  obtain ⟨isPool, sys, token, free, said, b, y, w, told, g, -, op, go⟩ := redeem_prepared i stack run
  have g0 : Stage s (asks s arr 9 6 5 program said) b room (Slots s arr 11) (Opens s arr 1 [0, 4]) (role s arr 1) 600 y noted :=
    ⟨.uses g.uses g.setting (housed_slots i spaced lens) top (i.acc 1 (by decide)), .none g.uses.calls, g.note, g.top⟩
  have k0 : nameOf s arr 1 ≠ nameOf s arr 0 := kp 0 (by simp)
  have k4 : nameOf s arr 1 ≠ nameOf s arr 4 := kq 4 (by simp)
  have opened : Stage s (asks s arr 9 6 5 program said) b room (Slots s arr 11) (Opens s arr 1 [0, 4, 10]) (role s arr 1) 2256 w
        noted (fun y => y = role s arr 10 ∧ role s arr 10 ≠ role s arr 4) ∧
      (role s arr 10 = role s arr 4 ∨ KeyApart s arr 10 [0, 3, 4, 5] ∧ Unused s (role s arr 10) ∧
        w.readU64 (role s arr 10 + 88) = lotMagic ∧ w.readU64 (role s arr 10 + 88 + Lot.lock) = 0) := by
    unfold redeemOpen at op
    by_cases c : (!((s.readU8 (data + 17)).toUInt64 &&& flagNoLock == 0)) = true
    · rw [ite_eq_left c] at op
      have g1 := unlotted_opened g0 i own (by omega) k0 k4 op
      exact ⟨⟨(goes_more (g1.goes.wide (by decide)) fun y m => m.imp id fun ⟨j, m, e⟩ => ⟨j, by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at m ⊢
        exact m.elim .inl fun m => .inr (.inl m), e⟩).allow fun _ no => no.elim, g1.calls, g1.note, g1.top⟩, .inl (alone c)⟩
    · rw [ite_eq_right c] at op
      have op := past_acc op
      rw [show y.readU64 (arr + 8 * 10) = role s arr 10 from i.same g.uses.ran 10 (by decide)] at op
      obtain ⟨apart, zero⟩ := lot c
      obtain ⟨a, g1, d⟩ := lotted_opened g0 g.uses i spaced own (by omega) k0 k4 (kq 10 (by simp))
        (fun j m => apart j (by simp only [List.mem_cons, List.not_mem_nil, or_false] at m ⊢; rcases m with rfl | rfl <;> simp))
        sys zero op
      have other : role s arr 10 ≠ role s arr 4 := fun q => apart 4 (by simp) (congrArg (fun x => readPubkey s (x + 8)) q)
      exact ⟨⟨g1.goes.allow fun _ e => ⟨e, other⟩, g1.calls, g1.note, g1.top⟩, .inr ⟨apart, a, d⟩⟩
  obtain ⟨g1, made⟩ := opened
  have r := g1.goes.ran.room; have r' := g1.goes.ran.low
  have to (j : UInt64) (l : j.toNat < 11) : w.readU64 (arr + 8 * j) = role s arr j := i.same g1.goes.ran j l
  have nm (j : UInt64) (l : j.toNat < 11) : readPubkey w (role s arr j + 8) = nameOf s arr j := g1.goes.lets.names _ (sl j l)
  unfold redeemEnd at go
  have go := past_load go
  have go := past_acc go
  have go := past_acc go
  have go := past_acc go
  have go := past_acc go
  have go := past_acc go
  rw [to 8 (by decide), to 5 (by decide), to 7 (by decide), to 3 (by decide), to 0 (by decide)] at go
  obtain ⟨g2, mark⟩ := request_ended (p := role s arr 1) go g1.note g1.goes.lets.housed (by omega) (by omega)
    (sl 5 (by decide)) (sl 7 (by decide)) (sl 3 (by decide)) (sl 0 (by decide)) (sl 4 (by decide)) (sl 1 (by decide))
    (fun q => k4 (congrArg (fun x => readPubkey s (x + 8)) q.symm))
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨sl 1 (by decide), sl 0 (by decide), sl 6 (by decide), sl 5 (by decide)⟩)
    (by rw [nm 1 (by decide), nm 5 (by decide)]; exact kp 5 (by simp))
    (by rw [nm 1 (by decide), nm 3 (by decide)]; exact kp 3 (by simp))
  have lots : role s arr 10 = role s arr 4 ∨ Unused s (role s arr 10) ∧ t.readU64 (role s arr 10 + 88) = lotMagic ∧
      t.readU64 (role s arr 10 + 88 + Lot.lock) = 0 := ?_
  · refine ⟨isPool, token, free, mark.mark, fun q => ?_, lots, ?_⟩
    · obtain rfl := told q
      exact { mark with
        flags := mark.flags.trans (UInt8.toUInt8_toUInt64 _)
        nonce := mark.nonce.trans (UInt32.toUInt32_toUInt64 _), lot := mark.lot.trans (UInt32.toUInt32_toUInt64 _)
        pool := mark.pool.trans (nm 1 (by decide)), user := mark.user.trans (nm 0 (by decide))
        quote := mark.quote.trans (nm 6 (by decide)), share := mark.share.trans (nm 5 (by decide)) }
    · let all : List UInt64 := [0, 3, 4, 5, 10]
      have g3 := (goes_more (W := Opens s arr 1 all) g1.goes fun y m => m.imp id fun ⟨j, m, e⟩ => ⟨j, by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at m
        rcases m with rfl | rfl | rfl <;> simp [all], e⟩).trans ((goes_more (W := Opens s arr 1 all) g2 fun x q => by
          rcases q with rfl | rfl | rfl
          · exact .inr ⟨5, by simp [all], rfl⟩
          · exact .inr ⟨3, by simp [all], rfl⟩
          · exact .inr ⟨4, by simp [all], rfl⟩).allow fun _ no => no.elim) (opens_slots (by decide) rfl)
      exact goes_apart (all := all) g3 i spaced (fun j m => by
        simp only [all, List.mem_cons, List.not_mem_nil, or_false] at m ⊢
        rcases m with rfl | rfl | rfl | rfl | rfl <;> simp) fun _ ⟨e, other⟩ =>
          ⟨10, by simp, e, (lots.resolve_left other).2.1⟩
  · refine made.imp id fun h => ?_
    obtain ⟨apart, a, d, e⟩ := h
    have a10 := i.acc 10 (by decide)
    have still : Same (role s arr 10) w t := g2.lets.spares _ a10 (fun y ⟨j, l, e⟩ => e ▸ spaced j 10 l (by decide))
      fun _ y m => by
        rcases m with rfl | rfl | rfl
        · rw [nm 10 (by decide), nm 5 (by decide)]; exact apart 5 (by simp)
        · rw [nm 10 (by decide), nm 3 (by decide)]; exact apart 3 (by simp)
        · rw [← asks_request, nm 10 (by decide), nm 4 (by decide)]; exact apart 4 (by simp)
    have first := still.word a10 (o := 0) (by decide)
    rw [UInt64.add_zero] at first
    exact ⟨a, first.trans d, (still.word a10 (by decide)).trans e⟩

end PerpUpG0004.LpAsked
