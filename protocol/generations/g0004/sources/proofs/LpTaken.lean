/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  What a request takes from its user. `RequestDeposit` and `RequestRedeem` order one transfer from the user's account into the
  pool's escrow, for exactly the amount that the instruction names. That the Token program then moves this amount is the premise
  `Exact`.
-/
import PerpUpG0004.LpAsked
import PerpUpG0004.LpTokens

set_option autoImplicit false

namespace PerpUpG0004.LpTaken

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0004.Wrapper
open PerpUpG0004.LpSteps PerpUpG0004.LpFeeCalls PerpUpG0004.LpFeesSettled PerpUpG0004.LpPoolBlock PerpUpG0004.LpPassing
open PerpUpG0004.LpAsked
open PerpUpG0004.LpAccounts (role held nameOf)
open PerpUpG0004.LpTokens (Exact Placement Alone transfer_moves)
open PerpUpG0004.CallRules (KeyApart)
open PerpUpG0004.CallFrame (Housed Same Spaced Lengths Slots Beside housed_slots)

/-- The ten bytes of the data, as they were written and as later writes that leave them alone. -/
theorem bytes_kept {b amount : UInt64} {o1 o2 o3 : Unit} {s0 s1 s2 s3 u : SvmState} (fit : b.toNat + 344 < 2 ^ 64)
    (d1 : storeU8 (b + 328) 0 12 s0 = .ok o1 s1) (d2 : storeU64 (b + 328) 1 amount s1 = .ok o2 s2)
    (d3 : storeU8 (b + 328) 9 6 s2 = .ok o3 s3) (later : ∀ x : UInt64, b.toNat + 328 ≤ x.toNat → u.mem x = s3.mem x) :
    u.readU8 (b + 328) = 12 ∧ u.readU64 (b + 328 + 1) = amount ∧ u.readU8 (b + 328 + 9) = 6 := by
  have ad (o : UInt64) (n : Nat) (e : o.toNat = n) (l : n ≤ 343) : (b + o).toNat = b.toNat + n := by
    rw [← e]; exact plus (by omega)
  have q0 := ad 328 328 rfl (by decide); have q1 := ad 329 329 rfl (by decide); have q9 := ad 337 337 rfl (by decide)
  have e1 := store8_ok.mp d1; have e2 := store64_ok.mp d2; have e3 := store8_ok.mp d3
  have j1 : b + 328 + 1 = b + 329 := by rw [UInt64.add_assoc]; rfl
  have j9 : b + 328 + 9 = b + 337 := by rw [UInt64.add_assoc]; rfl
  rw [UInt64.add_zero] at e1
  rw [j1] at e2; rw [j9] at e3
  clear d1 d2 d3
  have v2 := wrote64 s1 (p := b + 329) (v := amount) (by omega)
  have v3 := wrote8 s2 (p := b + 337) (v := 6)
  rw [← e2] at v2; rw [← e3] at v3
  rw [j1, j9]
  refine ⟨(later _ (by omega)).trans ((v3.mem _ (by omega)).trans ((v2.mem _ (by omega)).trans ?_)), ?_,
    (later _ (by omega)).trans ?_⟩
  · rw [e1]; simp [SvmState.writeU8]
  · refine (read64_same (s := s3) (by omega) fun x l _ => later x (by omega)).trans ((v3.r64 (by omega) (by omega)).trans ?_)
    rw [e2]; exact SvmState.readU64_writeU64_same ..
  · rw [e3]; simp [SvmState.writeU8]

/-- What lies in the block of the transfer when the call goes out. -/
theorem block_laid {b token source mint dest authority amount : UInt64} {o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 : Unit}
    {s0 s1 s2 s3 y1 y2 y3 s4 y5 y6 y7 s5 u : SvmState} (fit : b.toNat + 344 < 2 ^ 64)
    (d1 : storeU8 (b + 328) 0 12 s0 = .ok o1 s1) (d2 : storeU64 (b + 328) 1 amount s1 = .ok o2 s2)
    (d3 : storeU8 (b + 328) 9 6 s2 = .ok o3 s3) (m1 : writeMeta (b + 40) source 1 0 s3 = .ok o4 y1)
    (m2 : writeMeta (b + 40 + 16) mint 0 0 y1 = .ok o5 y2) (m3 : writeMeta (b + 40 + 32) dest 1 0 y2 = .ok o6 y3)
    (m4 : writeMeta (b + 40 + 48) authority 0 1 y3 = .ok o7 s4) (i1 : writeAccountInfo (b + 104) source s4 = .ok o8 y5)
    (i2 : writeAccountInfo (b + 104 + 56) mint y5 = .ok o9 y6) (i3 : writeAccountInfo (b + 104 + 112) dest y6 = .ok o10 y7)
    (i4 : writeAccountInfo (b + 104 + 168) authority y7 = .ok o11 s5)
    (hd : writeInstruction b (token + 8) (b + 40) 4 (b + 328) 10 s5 = .ok o12 u) :
    Laid u b ⟨token, source, mint, dest, authority, amount⟩ ∧ Head u b (token + 8) (b + 40) 4 (b + 328) 10 ∧
      (u.readU8 (b + 328) = 12 ∧ u.readU64 (b + 328 + 1) = amount ∧ u.readU8 (b + 328 + 9) = 6) ∧ Wrote b.toNat 344 s0 u := by
  have v := data_laid fit d1 d2 d3
  have j (p q r : UInt64) (e : p + q = r) : b + p + q = b + r := by rw [UInt64.add_assoc, e]
  rw [j 40 16 56 rfl] at m2; rw [j 40 32 72 rfl] at m3; rw [j 40 48 88 rfl] at m4
  rw [j 104 56 160 rfl] at i2; rw [j 104 112 216 rfl] at i3; rw [j 104 168 272 rfl] at i4
  obtain ⟨⟨k1, k2, k3, k4⟩, w1⟩ := four_entries fit m1 m2 m3 m4
  obtain ⟨⟨c1, c2, c3, c4⟩, w2⟩ := four_infos fit i1 i2 i3 i4
  obtain ⟨head, w3⟩ := head_ok hd (by omega)
  have ad (o : UInt64) (n : Nat) (e : o.toNat = n) (l : n ≤ 343) : (b + o).toNat = b.toNat + n := by
    rw [← e]; exact plus (by omega)
  have o40 := ad 40 40 rfl (by decide); have o56 := ad 56 56 rfl (by decide); have o72 := ad 72 72 rfl (by decide)
  have o88 := ad 88 88 rfl (by decide)
  have o1 : (b + 104 + 8).toNat = b.toNat + 112 := by rw [UInt64.add_assoc]; exact ad 112 112 rfl (by decide)
  have o2 : (b + 160 + 8).toNat = b.toNat + 168 := by rw [UInt64.add_assoc]; exact ad 168 168 rfl (by decide)
  have o3 : (b + 216 + 8).toNat = b.toNat + 224 := by rw [UInt64.add_assoc]; exact ad 224 224 rfl (by decide)
  have o4 : (b + 272 + 8).toNat = b.toNat + 280 := by rw [UInt64.add_assoc]; exact ad 280 280 rfl (by decide)
  have t2 := w2.touched.trans w3.touched
  have laid : Laid u b ⟨token, source, mint, dest, authority, amount⟩ :=
    ⟨⟨k1.keep t2 (by omega) fun x h => by omega, k2.keep t2 (by omega) fun x h => by omega,
      k3.keep t2 (by omega) fun x h => by omega, k4.keep t2 (by omega) fun x h => by omega⟩,
    w3.touched.word c1 (by omega) fun x h => by omega, w3.touched.word c2 (by omega) fun x h => by omega,
    w3.touched.word c3 (by omega) fun x h => by omega, w3.touched.word c4 (by omega) fun x h => by omega⟩
  have later (x : UInt64) (l : b.toNat + 328 ≤ x.toNat) : u.mem x = s3.mem x :=
    (w3.mem x (by omega)).trans ((w2.mem x (by omega)).trans (w1.mem x (by omega)))
  have data := bytes_kept fit d1 d2 d3 later
  exact ⟨laid, head, data, v.also (((w1.wide (by omega) (by omega)).also (w2.wide (by omega) (by omega))).also
    (w3.wide (by omega) (by omega)))⟩

/-- An accepted transfer that a user signs went out as `Carried` says: with these accounts, this amount and six decimals. It is one
    call. -/
theorem checked_carried {token source mint dest authority amount : UInt64} {s t : SvmState}
    (h : tokenTransferChecked token source mint dest authority amount 6 s = .ok () t) (room : 376 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (a1 : Account source) (a2 : Account mint) (a3 : Account dest)
    (a4 : Account authority) : Carried ⟨token, source, mint, dest, authority, amount⟩ 376 s t ∧
      ∃ call m, t.cpiTrace = s.cpiTrace ++ [call] ∧ Asks ⟨token, source, mint, dest, authority, amount⟩ m call := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  unfold tokenTransferChecked at h
  obtain ⟨p, z0, al, h⟩ := bind_ok.mp h
  obtain ⟨_, z1, p1, h⟩ := bind_ok.mp h
  obtain ⟨_, z2, p2, h⟩ := bind_ok.mp h
  obtain ⟨_, z3, p3, h⟩ := bind_ok.mp h
  obtain ⟨_, z4, p4, h⟩ := bind_ok.mp h
  have h : transferBody token p amount 6 0 z4 = .ok () t := h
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
  obtain ⟨_, s4, m4, h⟩ := bind_ok.mp h
  obtain ⟨_, _, i1, h⟩ := bind_ok.mp h
  obtain ⟨_, _, i2, h⟩ := bind_ok.mp h
  obtain ⟨_, _, i3, h⟩ := bind_ok.mp h
  obtain ⟨_, s5, i4, h⟩ := bind_ok.mp h
  obtain ⟨_, u, hd, h⟩ := bind_ok.mp h
  obtain ⟨e', -, us⟩ := alloc_ok al (by decide) (by omega)
  have set : settingOf u = settingOf s := (setting_ok hd).trans <| (setting_ok i4).trans <| (setting_ok i3).trans <|
    (setting_ok i2).trans <| (setting_ok i1).trans <| (setting_ok m4).trans <| (setting_ok m3).trans <|
    (setting_ok m2).trans <| (setting_ok m1).trans <| (setting_ok d3).trans <| (setting_ok d2).trans <|
    (setting_ok d1).trans <| (setting_ok al).trans set4
  have fit : b.toNat + 344 < 2 ^ 64 := by omega
  obtain ⟨laid, head, data, all⟩ := block_laid fit d1 d2 d3 m1 m2 m3 m4 i1 i2 i3 i4 hd
  have use : Uses 376 s u := (u4.trans us).wrote all (by omega)
  obtain ⟨rc, t', call, z⟩ := bind_ok.mp h
  obtain ⟨zero, rfl⟩ := require_ok.mp z
  obtain ⟨ask, listed, -⟩ := laid.send (seeds := 0) (k := if (0 : UInt64) == 0 then 0 else 1) head data (by omega)
    ⟨a1, a2, a3, a4⟩
  exact ⟨⟨u, _, _, _, _, _, rc, use, set, ask, listed, call⟩, _, _, by rw [(call_recorded call (eq_of_beq zero)).1, use.calls], ask⟩

theorem fewer {s : SvmState} {arr x : UInt64} {l r : List UInt64} (h : KeyApart s arr x l) (d : r.all l.contains = true) :
    KeyApart s arr x r := fun j m => h j (List.contains_iff_mem.mp (List.all_eq_true.mp d j m))

/-! ### The two functions in three parts -/

/-- The transfer that both functions order: from the user's account 5 into the escrow, account 3, with the user, account 0, as
    signer. -/
def sendAsset (arr token mint amount : UInt64) : SolanaM Unit := do
  tokenTransferChecked (← acc arr token) (← acc arr 5) (← acc arr mint) (← acc arr 3) (← acc arr 0) amount 6

/-- `requestDeposit` up to the transfer. It returns the block of the request and the amount. -/
def depositFirst (arr data program : UInt64) : SolanaM (UInt64 × UInt64) := do
  let w ← depositHead arr data program
  let amount ← loadU64 data 1
  raise (w.1 + Pool.pendingDepositQuote) amount
  requireFunded (← acc arr 4) (← loadU64 data 21)
  createRequest w.2
  pure (w.2, amount)

/-- `requestRedeem` up to the transfer. It returns the block of the request and the shares. -/
def redeemFirst (arr data program : UInt64) : SolanaM (UInt64 × UInt64) := do
  let w ← redeemHead arr data program
  let shares ← loadU64 data 1
  raise (w.1 + Pool.pendingRedeemShares) shares
  requireFunded (← acc arr 4) (← loadU64 data 30)
  createRequest w.2
  pure (w.2, shares)

/-- `whole` is `first`, then the transfer, then the writing of the request, and nothing else. -/
def InParts (whole : SolanaM Unit) (first : SolanaM (UInt64 × UInt64)) (arr token mint : UInt64) : Prop :=
  whole = first >>= fun w => sendAsset arr token mint w.2 >>= fun _ => writeRequest w.1

theorem deposit_parts (arr data program : UInt64) :
    InParts (requestDeposit arr data program) (depositFirst arr data program) arr 9 8 := by
  unfold InParts depositFirst depositHead sendAsset
  rw [deposit_split]
  unfold depositEnd
  simp only [bind_assoc, pure_bind]

theorem redeem_parts (arr data program : UInt64) :
    InParts (requestRedeem arr data program) (redeemFirst arr data program) arr 8 7 := by
  unfold InParts redeemFirst redeemHead sendAsset
  rw [redeem_split]
  unfold redeemEnd
  simp only [bind_assoc, pure_bind]

/-- What holds of an accepted run in its three parts: `first` from the entry `s` to `z`, the transfer from `z` to `y`, the writing
    of the request from `y` to the exit `t`. -/
structure Passed (first : SolanaM (UInt64 × UInt64)) (s z y t : SvmState) (arr b token mint sys amount : UInt64) (n : Nat) : Prop where
  opened : first s = .ok (b, amount) z
  sent : sendAsset arr token mint amount z = .ok () y
  written : writeRequest b y = .ok () t
  /-- The transfer names the accounts of the entry, which have the keys of the entry when it goes out. -/
  order : Carried ⟨role s arr token, role s arr 5, role s arr mint, role s arr 3, role s arr 0, amount⟩ 376 z y
  names : ∀ j : UInt64, j.toNat < n → readPubkey z (role s arr j + 8) = nameOf s arr j
  programs : nameOf s arr token = tokenProgram ∧ nameOf s arr sys = ⟨0, 0, 0, 0⟩
  /-- The calls of the whole run: some to the account `sys`, the System program, and then this transfer as the last one. -/
  calls : ∃ l call m, t.cpiTrace = s.cpiTrace ++ l ++ [call] ∧ (∀ inv ∈ l, inv.progKeyPtr = role s arr sys + 8) ∧
    Asks ⟨role s arr token, role s arr 5, role s arr mint, role s arr 3, role s arr 0, amount⟩ m call
  before : Same (role s arr 5) s z ∧ Same (role s arr 3) s z
  after : Same (role s arr 5) y t ∧ Same (role s arr 3) y t

/-- **What a request of either kind takes.** The run is in three parts (`InParts`, `Passed`), and its only call to another account
    than the System program is one accepted transfer of `amount` from account 5 to account 3, signed by the user, account 0.
    Neither of the two accounts changes before or after it. With the premise about the Token program, the first has lost
    the amount and the second has it. -/
def Taken (whole : SolanaM Unit) (first : SolanaM (UInt64 × UInt64)) (s t : SvmState) (arr token mint sys amount : UInt64) (n : Nat) : Prop :=
  InParts whole first arr token mint ∧ (∃ b z y, Passed first s z y t arr b token mint sys amount n) ∧
    (Exact s.cpiHandler → (held s (role s arr 5)).toNat = (held t (role s arr 5)).toNat + amount.toNat ∧
      (held t (role s arr 3)).toNat = (held s (role s arr 3)).toNat + amount.toNat)

/-- The end of both runs, from the state `z` behind the creation of the request. -/
theorem taken {whole : SolanaM Unit} {first : SolanaM (UInt64 × UInt64)} {k : Nat} {s z t : SvmState}
    {arr token mint sys amount b : UInt64} {f : UInt64 → UInt64} {js : List UInt64}
    {room : UInt64 → Nat} {c : Nat} (big : 5 < c) (i : Input s arr c) (spaced : Spaced room s arr c)
    (g : Goes k room (Slots s arr c) (Opens s arr 1 js) (role s arr 1) s z) (stack : k + 376 ≤ s.stackSp.toNat)
    (n : Note f b z noted) (fr : f Ask.request = role s arr 4)
    (fs : ∀ o ∈ [Ask.pool, Ask.user, Ask.quoteAcc, Ask.shareAcc], Slots s arr c (f o))
    (parts : InParts whole first arr token mint) (begun : first s = .ok (b, amount) z) (calls : Toward (role s arr sys) s z)
    (run : (sendAsset arr token mint amount >>= fun _ => writeRequest b) z = .ok () t) (system : nameOf s arr sys = ⟨0, 0, 0, 0⟩)
    (lt : token.toNat < c) (lm : mint.toNat < c) (name : nameOf s arr token = tokenProgram) (four : (4 : UInt64) ∈ js)
    (k5 : KeyApart s arr 5 (1 :: js)) (k3 : KeyApart s arr 3 (1 :: js)) (p5 : KeyApart s arr 5 [mint, 3, 0])
    (p3 : KeyApart s arr 3 [mint, 0]) : Taken whole first s t arr token mint sys amount c := by
  have c0 : (0 : UInt64).toNat < c := by have : (0 : UInt64).toNat = 0 := rfl; omega
  have c3 : (3 : UInt64).toNat < c := by have : (3 : UInt64).toNat = 3 := rfl; omega
  have c4 : (4 : UInt64).toNat < c := by have : (4 : UInt64).toNat = 4 := rfl; omega
  have c5 : (5 : UInt64).toNat < c := big
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have r := g.ran.room; have r' := g.ran.low
  have a (j : UInt64) (l : j.toNat < c) : Account (role s arr j) := i.acc j l
  have sl (j : UInt64) (l : j.toNat < c) : Slots s arr c (role s arr j) := ⟨j, l, rfl⟩
  have nm (j : UInt64) (l : j.toNat < c) : readPubkey z (role s arr j + 8) = nameOf s arr j := g.lets.names _ (sl j l)
  have before (x : UInt64) (l : x.toNat < c) (q : KeyApart s arr x (1 :: js)) : Same (role s arr x) s z :=
    g.lets.spares _ (a x l) (fun y ⟨j, lj, e⟩ => e ▸ spaced j x lj l) fun _ y m => by
      rcases m with rfl | ⟨j, mj, rfl⟩
      · exact q 1 (by simp)
      · exact q j (by simp [mj])
  obtain ⟨_, y, went, w⟩ := bind_ok.mp run
  have to (j : UInt64) (l : j.toNat < c) : z.readU64 (arr + 8 * j) = role s arr j := i.same g.ran j l
  have tr := went
  unfold sendAsset at tr
  have tr := past_acc tr
  have tr := past_acc tr
  have tr := past_acc tr
  have tr := past_acc tr
  have tr := past_acc tr
  rw [to token lt, to 5 c5, to mint lm, to 3 c3, to 0 c0] at tr
  obtain ⟨went', call, m, one, ask⟩ := checked_carried tr (by omega) (by omega) (a 5 c5) (a mint lm) (a 3 c3) (a 0 c0)
  have sent := checked_sent tr (by omega) (by omega) (a 5 c5) (a mint lm) (a 3 c3) (a 0 c0)
  obtain ⟨wr, -⟩ := request_written w (n.ran sent.ran) (fr ▸ a 4 c4) fun o m =>
    ⟨g.lets.housed.accounts _ (fs o m), fr ▸ (g.lets.housed.beside _ _ (sl 4 c4) (fs o m)).1⟩
  rw [fr] at wr
  have a4 := a 4 c4
  have e88 : (role s arr 4 + 88).toNat = (role s arr 4).toNat + 88 := plus (n := 88) (by have := a4.2; simp; omega)
  have after (x : UInt64) (l : x.toNat < c) (q : KeyApart s arr x (1 :: js)) : Same (role s arr x) y t := fun u m => by
    refine wr.mem u ?_
    have m1 := m.1; have m2 := m.2.1
    have far : Aside (role s arr 4) (role s arr x) := (spaced 4 x c4 l).1
    rcases far with e | d | d
    · exact absurd (congrArg (fun v => readPubkey s (v + 8)) (Eq.symm e)) (q 4 (by simp [four]))
    · omega
    · omega
  have b5 := before 5 c5 k5; have b3 := before 3 c3 k3
  have d5 := after 5 c5 k5; have d3 := after 3 c3 k3
  have traced : ∃ l call m, t.cpiTrace = s.cpiTrace ++ l ++ [call] ∧ (∀ inv ∈ l, inv.progKeyPtr = role s arr sys + 8) ∧
      Asks ⟨role s arr token, role s arr 5, role s arr mint, role s arr 3, role s arr 0, amount⟩ m call := by
    obtain ⟨l, e, all⟩ := calls
    exact ⟨l, call, m, by rw [wr.calls, one, e], all, ask⟩
  refine ⟨parts, ⟨b, z, y, begun, went, w, went', nm, ⟨name, system⟩, traced, ⟨b5, b3⟩, ⟨d5, d3⟩⟩, fun e => ?_⟩
  have m := transfer_moves (by rw [setting_handler g.lets.setting]; exact e) went' (near (a token lt) (by omega)).1 (by omega)
    ((nm token lt).trans name) ⟨by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨a 5 c5, a mint lm, a 3 c3, a 0 c0⟩, by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
        exact (spaced _ _ (by first | exact lm | assumption) (by first | exact lm | assumption)).1⟩ (by
      simp only [Alone, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      rw [nm 5 c5, nm mint lm, nm 3 c3, nm 0 c0]
      exact ⟨p5 mint (by simp), p5 3 (by simp), p5 0 (by simp)⟩) (by
      simp only [Alone, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      rw [nm mint lm, nm 3 c3, nm 0 c0]
      exact ⟨p3 mint (by simp), p3 0 (by simp)⟩)
  have w5 : held z (role s arr 5) = held s (role s arr 5) := b5.word (a 5 c5) (by decide)
  have w3 : held z (role s arr 3) = held s (role s arr 3) := b3.word (a 3 c3) (by decide)
  have x5 : held t (role s arr 5) = held y (role s arr 5) := d5.word (a 5 c5) (by decide)
  have x3 : held t (role s arr 3) = held y (role s arr 3) := d3.word (a 3 c3) (by decide)
  rw [x5, x3, ← w5, ← w3]
  exact m

/-! ### The Token program that the two functions check -/

theorem deposit_token {arr data program : UInt64} {s t : SvmState} (i : Input s arr 11) (stack : 4096 ≤ s.stackSp.toNat)
    (run : requestDeposit arr data program s = .ok () t) : nameOf s arr 9 = tokenProgram := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  rw [deposit_split] at run
  obtain ⟨_, _, c1, run⟩ := bind_ok.mp run
  obtain rfl := (asker_ok c1).symm
  obtain ⟨p, z, c2, run⟩ := bind_ok.mp (past_acc run)
  obtain ⟨rfl, us, -⟩ := pool_ok c2 (by omega)
  obtain ⟨_, _, h, -⟩ := bind_ok.mp run
  unfold checkDeposit at h
  have h := past_acc h
  obtain ⟨_, _, k, h⟩ := bind_ok.mp h
  obtain rfl := (reads k).symm
  have h := past_quote (past_acc (past_key (past_acc (past_key (past_acc (past_key h))))))
  obtain ⟨_, _, tk, -⟩ := bind_ok.mp (past_acc h)
  have q := (token_ok.mp tk).1
  rwa [show z.readU64 (arr + 8 * 9) = role s arr 9 from i.same us.ran 9 (by decide),
    us.name (near (i.acc 9 (by decide)) (by omega)).1 (by decide)] at q

theorem deposit_system {arr data program : UInt64} {s t : SvmState} (i : Input s arr 11) (stack : 4096 ≤ s.stackSp.toNat)
    (run : requestDeposit arr data program s = .ok () t) : nameOf s arr 10 = ⟨0, 0, 0, 0⟩ := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  rw [deposit_split] at run
  obtain ⟨_, _, c1, run⟩ := bind_ok.mp run
  obtain rfl := (asker_ok c1).symm
  obtain ⟨p, z, c2, run⟩ := bind_ok.mp (past_acc run)
  obtain ⟨rfl, us, -⟩ := pool_ok c2 (by omega)
  obtain ⟨_, _, h, -⟩ := bind_ok.mp run
  have q := (deposit_checked h).2.1
  rwa [show role z arr 10 = role s arr 10 from i.same us.ran 10 (by decide),
    us.name (near (i.acc 10 (by decide)) (by omega)).1 (by decide)] at q

theorem redeem_token {arr data program : UInt64} {s t : SvmState} (i : Input s arr 10) (stack : 4096 ≤ s.stackSp.toNat)
    (run : requestRedeem arr data program s = .ok () t) : nameOf s arr 8 = tokenProgram := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  rw [redeem_split] at run
  obtain ⟨_, _, c1, run⟩ := bind_ok.mp run
  obtain rfl := (asker_ok c1).symm
  obtain ⟨p, z, c2, run⟩ := bind_ok.mp (past_acc run)
  obtain ⟨rfl, us, -⟩ := pool_ok c2 (by omega)
  obtain ⟨_, _, h, -⟩ := bind_ok.mp run
  unfold checkRedeem at h
  have h := past_acc h
  obtain ⟨_, _, k, h⟩ := bind_ok.mp h
  obtain rfl := (reads k).symm
  have h := past_key (past_acc (past_key (past_acc (past_key h))))
  obtain ⟨_, _, tk, -⟩ := bind_ok.mp (past_acc h)
  have q := (token_ok.mp tk).1
  rwa [show z.readU64 (arr + 8 * 8) = role s arr 8 from i.same us.ran 8 (by decide),
    us.name (near (i.acc 8 (by decide)) (by omega)).1 (by decide)] at q

theorem redeem_system {arr data program : UInt64} {s t : SvmState} (i : Input s arr 10) (stack : 4096 ≤ s.stackSp.toNat)
    (run : requestRedeem arr data program s = .ok () t) : nameOf s arr 9 = ⟨0, 0, 0, 0⟩ := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  rw [redeem_split] at run
  obtain ⟨_, _, c1, run⟩ := bind_ok.mp run
  obtain rfl := (asker_ok c1).symm
  obtain ⟨p, z, c2, run⟩ := bind_ok.mp (past_acc run)
  obtain ⟨rfl, us, -⟩ := pool_ok c2 (by omega)
  obtain ⟨_, _, h, -⟩ := bind_ok.mp run
  have q := (redeem_checked h).2.1
  rwa [show role z arr 9 = role s arr 9 from i.same us.ran 9 (by decide),
    us.name (near (i.acc 9 (by decide)) (by omega)).1 (by decide)] at q

/-! ### The two instructions -/

/-- **A request to deposit takes exactly the amount that it names**, the word at byte 1 of the instruction's data, from the user's
    quote account into the deposit escrow (`Taken`). Beyond the premises of `deposit_asked`, these two accounts have other keys than
    the others that the run may write, than the quote mint and than each other. -/
theorem deposit_takes {arr data program : UInt64} {s t : SvmState} {room : UInt64 → Nat} (i : Input s arr 11)
    (own : Near s program) (stack : 4096 ≤ s.stackSp.toNat) (run : requestDeposit arr data program s = .ok () t)
    (spaced : Spaced room s arr 11) (lens : Lengths room s arr 11) (near' : Near s data)
    (kp : KeyApart s arr 1 [0, 4]) (k5 : KeyApart s arr 5 [1, 0, 4, 8, 3])
    (k3 : KeyApart s arr 3 [1, 0, 4, 8]) :
    Taken (requestDeposit arr data program) (depositFirst arr data program) s t arr 9 8 10 (s.readU64 (data + 1)) 11 := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  have name := deposit_token i stack run
  have sys := deposit_system i stack run
  obtain ⟨-, -, -, said, b, y, -, g, head, go⟩ := deposit_prepared i stack run
  have sl (j : UInt64) (l : j.toNat < 11) : Slots s arr 11 (role s arr j) := ⟨j, l, rfl⟩
  have v (j : UInt64) (m : j ∈ [(0 : UInt64), 4]) : Opens s arr 1 [0, 4] (role s arr j) := .inr ⟨j, m, rfl⟩
  have sub : ∀ x, Opens s arr 1 [0, 4] x → Slots s arr 11 x := opens_slots (by decide) (by simp)
  have p0 : Goes 592 room (Slots s arr 11) (Opens s arr 1 [0, 4]) (role s arr 1) s y :=
    .uses g.uses g.setting (housed_slots i spaced lens) top (i.acc 1 (by decide))
  unfold depositEnd at go
  obtain ⟨amount, _, l, go⟩ := bind_ok.mp go
  have l1 := l
  obtain ⟨rfl, rfl⟩ := load64_ok.mp l
  have word := g.uses.word near' (show (1 : UInt64).toNat ≤ 4096 by decide)
  rw [word] at go l1
  obtain ⟨_, y1, rs, go⟩ := bind_ok.mp go
  have g1 : Goes 0 room (Slots s arr 11) (Opens s arr 1 [0, 4]) (role s arr 1) _ y1 :=
    raised rs p0.lets.housed (sl 1 (by decide)) (.inl rfl) (by decide) fun q h => by
      unfold LpPassing.Kept at h; rw [show Pool.pendingDepositQuote.toNat = 560 from rfl]; omega
  have p1 := p0.trans g1 sub
  have note1 := g.note.ran g1.ran
  have go := past_acc go
  have go := past_load go
  obtain ⟨_, _, rf, go⟩ := bind_ok.mp go
  have rf1 := rf
  obtain rfl := (reads rf).symm
  obtain ⟨_, y2, cr, go⟩ := bind_ok.mp go
  have r1 := p1.ran.room; have r1' := p1.ran.low
  have nm1 (j : UInt64) (l : j.toNat < 11) : readPubkey y1 (role s arr j + 8) = nameOf s arr j := p1.lets.names _ (sl j l)
  obtain ⟨g2, calls⟩ := request_opened (p := role s arr 1) (V := Opens s arr 1 [0, 4]) cr note1 (by simp) (by simp) (by simp)
    (by simp) (by omega) (by omega) ⟨Nat.le_trans r1' own.1, own.2⟩ p1.lets.housed (sl 0 (by decide)) (sl 4 (by decide)) (v 0 (by simp)) (v 4 (by simp))
    (sl 1 (by decide)) sub (by
      rw [nm1 1 (by decide), ← asks_user, nm1 0 (by decide)]; exact kp 0 (by simp)) (by
      rw [nm1 1 (by decide), ← asks_request, nm1 4 (by decide)]; exact kp 4 (by simp))
  have p2 := p1.trans g2 sub
  have begun : depositFirst arr data program s = .ok (b, s.readU64 (data + 1)) y2 :=
    bind_ok.mpr ⟨_, _, head, bind_ok.mpr ⟨_, _, l1, bind_ok.mpr ⟨_, _, rs, bind_ok.mpr ⟨_, _, acc_ok.mpr ⟨rfl, rfl⟩,
      bind_ok.mpr ⟨_, _, load64_ok.mpr ⟨rfl, rfl⟩, bind_ok.mpr ⟨_, _, rf1, bind_ok.mpr ⟨_, _, cr, rfl⟩⟩⟩⟩⟩⟩⟩
  have calls := ((Toward.none g.uses.calls).trans (.none ((quiet _ _).2.1 _ _ rs))).trans calls
  refine taken (by decide) i spaced p2 (by omega) (note1.ran g2.ran) rfl ?_ (deposit_parts ..) begun calls (by
    unfold sendAsset; simp only [bind_assoc]; exact go) sys (by decide) (by decide) name (by simp) ?_ ?_ ?_ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨sl 1 (by decide), sl 0 (by decide), sl 5 (by decide), sl 6 (by decide)⟩
  · exact fewer k5 (by decide)
  · exact fewer k3 (by decide)
  · exact fewer k5 (by decide)
  · exact fewer k3 (by decide)

/-- **A request to redeem takes exactly the shares that it names**, the word at byte 1 of the instruction's data, from the user's
    share account into the share escrow (`Taken`). Beyond the premises of `redeem_asked`, these two accounts have other keys than
    the others that the run may write, than the share mint and than each other. -/
theorem redeem_takes {arr data program : UInt64} {s t : SvmState} {room : UInt64 → Nat} (i : Input s arr 10)
    (own : Near s program) (stack : 4096 ≤ s.stackSp.toNat) (run : requestRedeem arr data program s = .ok () t)
    (spaced : Spaced room s arr 10) (lens : Lengths room s arr 10) (near' : Near s data)
    (kp : KeyApart s arr 1 [0, 4]) (k5 : KeyApart s arr 5 [1, 0, 4, 7, 3])
    (k3 : KeyApart s arr 3 [1, 0, 4, 7]) :
    Taken (requestRedeem arr data program) (redeemFirst arr data program) s t arr 8 7 9 (s.readU64 (data + 1)) 10 := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  have name := redeem_token i stack run
  have sys := redeem_system i stack run
  obtain ⟨-, -, -, said, b, y, -, g, head, go⟩ := redeem_prepared i stack run
  have sl (j : UInt64) (l : j.toNat < 10) : Slots s arr 10 (role s arr j) := ⟨j, l, rfl⟩
  have v (j : UInt64) (m : j ∈ [(0 : UInt64), 4]) : Opens s arr 1 [0, 4] (role s arr j) := .inr ⟨j, m, rfl⟩
  have sub : ∀ x, Opens s arr 1 [0, 4] x → Slots s arr 10 x := opens_slots (by decide) (by simp)
  have p0 : Goes 592 room (Slots s arr 10) (Opens s arr 1 [0, 4]) (role s arr 1) s y :=
    .uses g.uses g.setting (housed_slots i spaced lens) top (i.acc 1 (by decide))
  unfold redeemEnd at go
  obtain ⟨amount, _, l, go⟩ := bind_ok.mp go
  have l1 := l
  obtain ⟨rfl, rfl⟩ := load64_ok.mp l
  have word := g.uses.word near' (show (1 : UInt64).toNat ≤ 4096 by decide)
  rw [word] at go l1
  obtain ⟨_, y1, rs, go⟩ := bind_ok.mp go
  have g1 : Goes 0 room (Slots s arr 10) (Opens s arr 1 [0, 4]) (role s arr 1) _ y1 :=
    raised rs p0.lets.housed (sl 1 (by decide)) (.inl rfl) (by decide) fun q h => by
      unfold LpPassing.Kept at h; rw [show Pool.pendingRedeemShares.toNat = 568 from rfl]; omega
  have p1 := p0.trans g1 sub
  have note1 := g.note.ran g1.ran
  have go := past_acc go
  have go := past_load go
  obtain ⟨_, _, rf, go⟩ := bind_ok.mp go
  have rf1 := rf
  obtain rfl := (reads rf).symm
  obtain ⟨_, y2, cr, go⟩ := bind_ok.mp go
  have r1 := p1.ran.room; have r1' := p1.ran.low
  have nm1 (j : UInt64) (l : j.toNat < 10) : readPubkey y1 (role s arr j + 8) = nameOf s arr j := p1.lets.names _ (sl j l)
  obtain ⟨g2, calls⟩ := request_opened (p := role s arr 1) (V := Opens s arr 1 [0, 4]) cr note1 (by simp) (by simp) (by simp)
    (by simp) (by omega) (by omega) ⟨Nat.le_trans r1' own.1, own.2⟩ p1.lets.housed (sl 0 (by decide)) (sl 4 (by decide)) (v 0 (by simp)) (v 4 (by simp))
    (sl 1 (by decide)) sub (by
      rw [nm1 1 (by decide), ← asks_user, nm1 0 (by decide)]; exact kp 0 (by simp)) (by
      rw [nm1 1 (by decide), ← asks_request, nm1 4 (by decide)]; exact kp 4 (by simp))
  have p2 := p1.trans g2 sub
  have begun : redeemFirst arr data program s = .ok (b, s.readU64 (data + 1)) y2 :=
    bind_ok.mpr ⟨_, _, head, bind_ok.mpr ⟨_, _, l1, bind_ok.mpr ⟨_, _, rs, bind_ok.mpr ⟨_, _, acc_ok.mpr ⟨rfl, rfl⟩,
      bind_ok.mpr ⟨_, _, load64_ok.mpr ⟨rfl, rfl⟩, bind_ok.mpr ⟨_, _, rf1, bind_ok.mpr ⟨_, _, cr, rfl⟩⟩⟩⟩⟩⟩⟩
  have calls := ((Toward.none g.uses.calls).trans (.none ((quiet _ _).2.1 _ _ rs))).trans calls
  refine taken (by decide) i spaced p2 (by omega) (note1.ran g2.ran) rfl ?_ (redeem_parts ..) begun calls (by
    unfold sendAsset; simp only [bind_assoc]; exact go) sys (by decide) (by decide) name (by simp) ?_ ?_ ?_ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨sl 1 (by decide), sl 0 (by decide), sl 6 (by decide), sl 5 (by decide)⟩
  · exact fewer k5 (by decide)
  · exact fewer k3 (by decide)
  · exact fewer k5 (by decide)
  · exact fewer k3 (by decide)

end PerpUpG0004.LpTaken
