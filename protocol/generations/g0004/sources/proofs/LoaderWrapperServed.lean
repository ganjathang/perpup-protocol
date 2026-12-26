/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The Wrapper from the loader's state, whole: for each of its fifteen instructions, a run of the entry point is refused or it
  is the run of the instruction's function, with the accounts, the data and the program's id in the places that the function
  reads them from. Twelve take a list without a repeated account, three permit named pairs.
-/
import PerpUpG0004.LoaderWrapper

set_option autoImplicit false

namespace PerpUpG0004.Loader.Wrapper

open LeanSVM LeanSVM.Verify PerpUpG0003.Steps PerpUpG0004.Loader PerpUpG0004.Wrapper

variable {x : Instr} {s : SvmState}

/-- What the function of an instruction gets: the `n` accounts of the instruction, listed at `arr`, and `size` bytes of data. At
    most 280 bytes of the stack are in use. -/
structure Taken (x : Instr) (s : SvmState) (arr : UInt64) (n size : Nat) : Prop where
  handed : Handed x s arr n 280
  all : x.metas.length = n
  size : x.data.size = size

/-- All accounts are different. -/
structure Given (x : Instr) (s : SvmState) (arr : UInt64) (n size : Nat) : Prop extends Taken x s arr n size where
  different : Different x n

/-- No account is repeated but at the positions for which `aliases` names a pair. -/
structure Twinned (x : Instr) (s : SvmState) (arr : UInt64) (n size : Nat) (aliases : UInt64) : Prop
    extends Taken x s arr n size where
  paired : Paired x aliases n

/-- The list has one word more: position `n` repeats the word of position `k`. -/
structure Lent (s : SvmState) (arr : UInt64) (n : Nat) (k : UInt64) : Prop where
  high : arr.toNat + 8 * (n + 1) ≤ TOP
  copy : s.readU64 (arr + 8 * UInt64.ofNat n) = s.readU64 (arr + 8 * k)

/-- The flag byte of a `RequestRedeem`. -/
def redeemFlags (x : Instr) : UInt64 := (byteArrayRead x.data 17).toUInt64

/-- **The instructions of the Wrapper.** `Served x r`: `r` is the run of the function that belongs to the first byte of the
    instruction data, with the list of accounts, the place of the data and the place of the program's id as arguments. -/
inductive Served (x : Instr) : SvmStep Unit → Prop
  /-- `Identity`: no account, and 32 bytes behind the operation, which are compared with the commitment. -/
  | identity {s input} : byteArrayRead x.data 0 = 1 → x.metas.length = 0 → x.data.size = 33 → Block x s input 40 →
      Served x (runIdentity input s)
  | graduate {s arr} : byteArrayRead x.data 0 = 6 → Given x s arr 30 45 → Served x (graduate arr x.dataAt x.programAt s)
  | reserveMarket {s arr} : byteArrayRead x.data 0 = 24 → Given x s arr 10 25 → Served x (reserveMarket arr x.dataAt x.programAt s)
  | redeemResolved {s arr} : byteArrayRead x.data 0 = 7 → byteArrayRead x.data 17 ≤ 1 → Given x s arr 16 18 →
      Served x (redeemResolved arr x.dataAt x.programAt s)
  | settleFees {s arr} : byteArrayRead x.data 0 = 9 → Given x s arr 10 1 → Served x (settleFeesAlone arr x.programAt s)
  | claimFees {s arr} : byteArrayRead x.data 0 = 10 → Given x s arr 5 1 → Served x (claimFees arr x.programAt s)
  | requestDeposit {s arr} : byteArrayRead x.data 0 = 12 → Given x s arr 11 29 →
      Served x (requestDeposit arr x.dataAt x.programAt s)
  | settleLocked {s arr} : byteArrayRead x.data 0 = 13 → Given x s arr 17 9 → Served x (settleLocked arr x.dataAt x.programAt s)
  | collectLocked {s arr} : byteArrayRead x.data 0 = 14 → Given x s arr 8 1 → Served x (collectLocked arr x.programAt s)
  | recoverOrphan {s arr} : byteArrayRead x.data 0 = 15 → Given x s arr 13 1 → Served x (recoverOrphan arr x.programAt s)
  /-- `RequestRedeem` with a lot: eleven accounts, and the flag that excludes a lot is not set. -/
  | requestRedeem {s arr} : byteArrayRead x.data 0 = 16 → (redeemFlags x &&& flagNoLock == 0) = true → Given x s arr 11 50 →
      Served x (requestRedeem arr x.dataAt x.programAt s)
  /-- Without a lot: ten accounts, and the list repeats the request, account 4, in the place of the lot. -/
  | requestRedeemLotless {s arr} : byteArrayRead x.data 0 = 16 → (redeemFlags x &&& flagNoLock == 0) = false →
      Given x s arr 10 50 → Lent s arr 10 4 → Served x (requestRedeem arr x.dataAt x.programAt s)
  | assertPortfolio {s arr} : byteArrayRead x.data 0 = 17 → Given x s arr 2 51 →
      Served x (assertPortfolio (s.readU64 (arr + 8 * 0)) (s.readU64 (arr + 8 * 1)) x.dataAt s)
  /-- `ExecuteLpRequest` with a reserved lot, account 20. The owner, account 15, may be the payer, account 0. -/
  | executeLpRequest {s arr} : byteArrayRead x.data 0 = 21 → Twinned x s arr 21 1 executeAliases →
      Served x (executeLpRequest arr x.programAt 21 s)
  /-- Without one: twenty accounts, and the list repeats the request, account 14, in the place of the lot. -/
  | executeLpRequestLotless {s arr} : byteArrayRead x.data 0 = 21 → Twinned x s arr 20 1 executeAliases → Lent s arr 20 14 →
      Served x (executeLpRequest arr x.programAt 20 s)
  /-- `CancelLpRequest` with a reserved lot, account 11. The owner, account 6, may be the caller, account 0. -/
  | cancelLpRequest {s arr} : byteArrayRead x.data 0 = 22 → Twinned x s arr 12 1 cancelAliases →
      Served x (cancelLpRequest arr x.programAt 12 s)
  /-- Without one: eleven accounts, and the list repeats the request, account 5, in the place of the lot. -/
  | cancelLpRequestLotless {s arr} : byteArrayRead x.data 0 = 22 → Twinned x s arr 11 1 cancelAliases → Lent s arr 11 5 →
      Served x (cancelLpRequest arr x.programAt 11 s)
  /-- `CollectLpRequest`: account 7 may be account 5, and account 8 may be account 6. -/
  | collectRequest {s arr} : byteArrayRead x.data 0 = 23 → Twinned x s arr 10 1 collectAliases →
      Served x (collectRequest arr x.programAt s)

/-! ### The parts that they share -/

theorem count_checked (b : x.Small) {input count : UInt64} {used : Nat} {u : Unit} {t : SvmState} (B : Block x s input used)
    (h : (loadU64 input 0 >>= fun n => SolanaM.require (n == count) errAccounts) s = .ok u t) :
    t = s ∧ x.metas.length = count.toNat := by
  obtain ⟨_, _, h1, h⟩ := bind_ok.mp h
  obtain ⟨e1, x1⟩ := load64_ok.mp h1
  rw [x1] at h
  obtain ⟨c, x3⟩ := require_ok.mp h
  rw [e1, B.count] at c
  have := b.few
  exact ⟨x3, word_is (by omega) c⟩

theorem size_checked (b : x.Small) {input len : UInt64} {used : Nat} {u : Unit} {t : SvmState} (B : Block x s input used)
    (h : (loadU64 input 24 >>= fun n => SolanaM.require (n == len) errMalformed) s = .ok u t) :
    t = s ∧ x.data.size = len.toNat := by
  obtain ⟨_, _, h1, h⟩ := bind_ok.mp h
  obtain ⟨e1, x1⟩ := load64_ok.mp h1
  rw [x1] at h
  obtain ⟨c, x3⟩ := require_ok.mp h
  rw [e1, B.size] at c
  have := b.ends
  exact ⟨x3, word_is (by omega) c⟩

theorem shaped (b : x.Small) {input count len : UInt64} {used : Nat} {u : Unit} {t : SvmState} (B : Block x s input used)
    (h : shape input count len s = .ok u t) : t = s ∧ x.metas.length = count.toNat ∧ x.data.size = len.toNat := by
  unfold shape at h
  obtain ⟨_, _, h1, h⟩ := bind_ok.mp h
  obtain ⟨e1, x1⟩ := load64_ok.mp h1
  rw [x1] at h
  obtain ⟨_, _, h2, h⟩ := bind_ok.mp h
  obtain ⟨c, x2⟩ := require_ok.mp h2
  rw [x2] at h
  obtain ⟨e3, all⟩ := count_checked b B h
  rw [e1, B.size] at c
  have := b.ends
  exact ⟨e3, all, word_is (by omega) c⟩

/-- The two texts of the check are one. -/
theorem lp_shape (input count len : UInt64) : lpShape input count len = shape input count len := rfl

/-- An accepted walk over all accounts of the instruction, once there is room for the list. -/
theorem walked (b : x.Small) {input arr count bytes : UInt64} {size : Nat} {u : Unit} {s1 t : SvmState} (B : Block x s input 40)
    (h1 : stackAlloc bytes s = .ok arr s1) (h : collect (x.slot 0) arr count s1 = .ok u t) (all : x.metas.length = count.toNat)
    (data : x.data.size = size) (whole : (bytes + 7) &&& 0xFFFFFFFFFFFFFFF8 = bytes) (fit : 8 * count.toNat ≤ bytes.toNat)
    (small : bytes.toNat ≤ 240) (one : 1 ≤ count.toNat) :
    Given x t arr count.toNat size ∧ Block x t input 280 ∧ arr.toNat + bytes.toNat ≤ input.toNat := by
  have top : TOP = 0x300000000 := rfl
  obtain ⟨B1, sp, below⟩ := B.list h1 whole (by omega)
  have high := B1.high
  obtain ⟨w, H, d⟩ := collected b h one (Nat.le_of_eq all.symm) (by omega) (B1.none sp)
  have B2 := B1.walked w H.keeps (by omega)
  exact ⟨⟨⟨{ H with deep := by have := H.deep; omega }, all, data⟩, d⟩, { B2 with deep := by have := B2.deep; omega }, below⟩

/-- The same for the walk with permitted pairs. -/
theorem walked_paired (b : x.Small) {input arr count bytes aliases : UInt64} {size : Nat} {u : Unit} {s1 t : SvmState}
    (B : Block x s input 40) (h1 : stackAlloc bytes s = .ok arr s1) (h : collectPaired (x.slot 0) arr count aliases s1 = .ok u t)
    (all : x.metas.length = count.toNat) (data : x.data.size = size) (whole : (bytes + 7) &&& 0xFFFFFFFFFFFFFFF8 = bytes)
    (fit : 8 * count.toNat ≤ bytes.toNat) (small : bytes.toNat ≤ 240) (one : 1 ≤ count.toNat) :
    Twinned x t arr count.toNat size aliases ∧ Block x t input 280 ∧ arr.toNat + bytes.toNat ≤ input.toNat := by
  have top : TOP = 0x300000000 := rfl
  obtain ⟨B1, sp, below⟩ := B.list h1 whole (by omega)
  have high := B1.high
  obtain ⟨w, H, d⟩ := collected_paired b h one (Nat.le_of_eq all.symm) (by omega) (B1.none sp)
  have B2 := B1.walked w H.keeps (by omega)
  exact ⟨⟨⟨{ H with deep := by have := H.deep; omega }, all, data⟩, d⟩, { B2 with deep := by have := B2.deep; omega }, below⟩

/-- Room for the list, the place of the first account, the walk, then `rest`. -/
theorem listed (b : x.Small) {input count bytes : UInt64} {size : Nat} (B : Block x s input 40) (all : x.metas.length = count.toNat)
    (data : x.data.size = size) (whole : (bytes + 7) &&& 0xFFFFFFFFFFFFFFF8 = bytes) (fit : 8 * count.toNat ≤ bytes.toNat)
    (small : bytes.toNat ≤ 240) (one : 1 ≤ count.toNat) (rest : UInt64 → SolanaM Unit) :
    let run := (do let arr ← stackAlloc bytes; collect (← loadU64 input 8) arr count; rest arr) s
    Refused run ∨ ∃ arr t, Given x t arr count.toNat size ∧ Block x t input 280 ∧ run = rest arr t := by
  dsimp only
  rcases refused_or (stackAlloc bytes) _ s with r | ⟨arr, s1, h1, e⟩
  · exact .inl r
  have top : TOP = 0x300000000 := rfl
  obtain ⟨B1, -, -⟩ := B.list h1 whole (by omega)
  rw [e, load_then, B1.first]
  rcases refused_or (collect (x.slot 0) arr count) _ s1 with r | ⟨u, t, h3, e⟩
  · exact .inl r
  rw [e]
  obtain ⟨G, B2, -⟩ := walked b B h1 h3 all data whole fit small one
  exact .inr ⟨arr, t, G, B2, rfl⟩

/-- The same behind the check of the count and the length. -/
theorem shaped_listed (b : x.Small) {input count len bytes : UInt64} (B : Block x s input 40)
    (whole : (bytes + 7) &&& 0xFFFFFFFFFFFFFFF8 = bytes) (fit : 8 * count.toNat ≤ bytes.toNat)
    (small : bytes.toNat ≤ 240) (one : 1 ≤ count.toNat) (rest : UInt64 → SolanaM Unit) :
    let run := (do shape input count len; let arr ← stackAlloc bytes; collect (← loadU64 input 8) arr count; rest arr) s
    Refused run ∨ ∃ arr t, Given x t arr count.toNat len.toNat ∧ Block x t input 280 ∧ run = rest arr t := by
  dsimp only
  rcases refused_or (shape input count len) _ s with r | ⟨_, _, h, e⟩
  · exact .inl r
  obtain ⟨e1, all, size⟩ := shaped b B h
  rw [e, e1]
  exact listed b B all size whole fit small one rest

/-! ### The functions -/

theorem identity (b : x.Small) {input : UInt64} (B : Block x s input 40) (op : byteArrayRead x.data 0 = 1) :
    Refused (runIdentity input s) ∨ Served x (runIdentity input s) := by
  by_cases q : x.metas.length = 0 ∧ x.data.size = 33
  · exact .inr (.identity op q.1 q.2 B)
  · refine .inl fun u t h => q ?_
    unfold runIdentity at h
    obtain ⟨_, _, h1, -⟩ := bind_ok.mp h
    exact (shaped b B h1).2

/-- Data and program id behind the walk. -/
theorem with_data (b : x.Small) {input count len bytes : UInt64} {f : UInt64 → UInt64 → UInt64 → SolanaM Unit}
    (B : Block x s input 40) (whole : (bytes + 7) &&& 0xFFFFFFFFFFFFFFF8 = bytes) (fit : 8 * count.toNat ≤ bytes.toNat)
    (small : bytes.toNat ≤ 240) (one : 1 ≤ count.toNat) (served : ∀ t arr, Given x t arr count.toNat len.toNat →
      Served x (f arr x.dataAt x.programAt t)) :
    let run := (do shape input count len; let arr ← stackAlloc bytes; collect (← loadU64 input 8) arr count
                   f arr (← loadU64 input 16) (← loadU64 input 32)) s
    Refused run ∨ Served x run := by
  dsimp only
  rcases shaped_listed b (len := len) B whole fit small one (fun arr => do f arr (← loadU64 input 16) (← loadU64 input 32)) with
    r | ⟨arr, t, G, B', e⟩
  · exact .inl r
  · rw [e, load_then, load_then, B'.data, B'.program]
    exact .inr (served t arr G)

/-- The program id alone. -/
theorem without_data (b : x.Small) {input count len bytes : UInt64} {f : UInt64 → UInt64 → SolanaM Unit}
    (B : Block x s input 40) (whole : (bytes + 7) &&& 0xFFFFFFFFFFFFFFF8 = bytes) (fit : 8 * count.toNat ≤ bytes.toNat)
    (small : bytes.toNat ≤ 240) (one : 1 ≤ count.toNat) (served : ∀ t arr, Given x t arr count.toNat len.toNat →
      Served x (f arr x.programAt t)) :
    let run := (do shape input count len; let arr ← stackAlloc bytes; collect (← loadU64 input 8) arr count
                   f arr (← loadU64 input 32)) s
    Refused run ∨ Served x run := by
  dsimp only
  rcases shaped_listed b (len := len) B whole fit small one (fun arr => do f arr (← loadU64 input 32)) with
    r | ⟨arr, t, G, B', e⟩
  · exact .inl r
  · rw [e, load_then, B'.program]
    exact .inr (served t arr G)

theorem asserting (b : x.Small) {input : UInt64} (B : Block x s input 40) (op : byteArrayRead x.data 0 = 17) :
    Refused (runAssertPortfolio input s) ∨ Served x (runAssertPortfolio input s) := by
  unfold runAssertPortfolio
  rcases shaped_listed b (len := 51) (count := 2) (bytes := 16) B (by decide) (by decide) (by decide) (by decide)
    (fun arr => do PerpUpG0004.Wrapper.assertPortfolio (← acc arr 0) (← acc arr 1) (← loadU64 input 16)) with r | ⟨arr, t, G, B', e⟩
  · exact .inl r
  · refine .inr ?_
    rw [lp_shape, e]
    unfold acc
    rw [load_then, load_then, load_then, B'.data]
    exact .assertPortfolio op G

/-- The terminal redemption checks a flag in the data between the length and the count. -/
theorem terminal (b : x.Small) {input : UInt64} (B : Block x s input 40) (op : byteArrayRead x.data 0 = 7) :
    Refused (runRedeemResolved input s) ∨ Served x (runRedeemResolved input s) := by
  unfold runRedeemResolved
  rw [load_then, B.size]
  rcases refused_or (SolanaM.require (UInt64.ofNat x.data.size == 18) errMalformed) _ s with r | ⟨_, _, h, e⟩
  · exact .inl r
  obtain ⟨c, x2⟩ := require_ok.mp h
  have size : x.data.size = 18 := word_is (by have := b.ends; omega) c
  rw [e, x2, load_then, B.data]
  rcases refused_or (loadU8 x.dataAt 17) _ s with r | ⟨flag, _, h, e⟩
  · exact .inl r
  obtain ⟨e3, x3⟩ := load8_ok.mp h
  rw [e, x3]
  rcases refused_or (SolanaM.require (flag <= 1) errMalformed) _ s with r | ⟨_, _, h, e⟩
  · exact .inl r
  obtain ⟨c4, x4⟩ := require_ok.mp h
  have flag_ : byteArrayRead x.data 17 ≤ 1 := by
    rw [← B.keeps.data_byte b (o := 17) (by omega)]
    rw [e3] at c4
    exact of_decide_eq_true c4
  rw [e, x4, load_then, B.count]
  rcases refused_or (SolanaM.require (UInt64.ofNat x.metas.length == 16) errAccounts) _ s with r | ⟨_, _, h, e⟩
  · exact .inl r
  obtain ⟨c5, x5⟩ := require_ok.mp h
  have all := word_is (by have := b.few; omega) c5
  rw [e, x5]
  rcases listed b (bytes := 128) B all size (by decide) (by decide) (by decide) (by decide)
    (fun arr => do PerpUpG0004.Wrapper.redeemResolved arr (← loadU64 input 16) (← loadU64 input 32)) with r | ⟨arr, t, G, B', e⟩
  · exact .inl r
  · rw [e, load_then, load_then, B'.data, B'.program]
    exact .inr (.redeemResolved op flag_ G)

/-- The word behind the list, when it repeats an earlier one. -/
theorem Taken.lend {arr k p : UInt64} {n size : Nat} (g : Taken x s arr n size) (lk : k.toNat < n)
    (room : arr.toNat + 8 * (n + 1) ≤ TOP) (at_ : p = arr + 8 * UInt64.ofNat n) :
    Taken x (s.writeU64 p (s.readU64 (arr + 8 * k))) arr n size ∧ Lent (s.writeU64 p (s.readU64 (arr + 8 * k))) arr n k ∧
      Wrote (arr.toNat + 8 * n) 8 s (s.writeU64 p (s.readU64 (arr + 8 * k))) := by
  have top : TOP = 0x300000000 := rfl
  have H := g.handed
  have low := H.low
  have eight : (8 : UInt64).toNat = 8 := rfl
  have pn : p.toNat = arr.toNat + 8 * n := by
    have nn : (UInt64.ofNat n).toNat = n := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    rw [at_, place (n := n + 1) (by omega) room, nn]
  have other (i : UInt64) (l : i.toNat < n) :
      (s.writeU64 p (s.readU64 (arr + 8 * k))).readU64 (arr + 8 * i) = s.readU64 (arr + 8 * i) := by
    have q := place l H.high
    exact MemBytes.readU64_writeU64_disj s p _ _ (by omega) (by omega) (by omega)
  refine ⟨⟨⟨H.keeps.write (by omega) (by omega), H.few, low, H.deep, H.high, fun i l => ?_⟩, g.all, g.size⟩,
    ⟨room, ?_⟩, pn ▸ wrote64 s (by omega)⟩
  · rw [other i l]; exact H.list i l
  · rw [other k lk, ← at_, SvmState.readU64_writeU64_same]

theorem redeeming (b : x.Small) {input : UInt64} (B : Block x s input 40) (op : byteArrayRead x.data 0 = 16) :
    Refused (runRequestRedeem input s) ∨ Served x (runRequestRedeem input s) := by
  have top : TOP = 0x300000000 := rfl
  unfold runRequestRedeem
  rw [load_then, B.size]
  rcases refused_or (SolanaM.require (UInt64.ofNat x.data.size == 50) errMalformed) _ s with r | ⟨_, _, h, e⟩
  · exact .inl r
  obtain ⟨c, x2⟩ := require_ok.mp h
  have size : x.data.size = 50 := word_is (by have := b.ends; omega) c
  rw [e, x2, load_then, B.data]
  rcases refused_or (loadU8 x.dataAt 17) _ s with r | ⟨flag, _, h, e⟩
  · exact .inl r
  obtain ⟨e3, x3⟩ := load8_ok.mp h
  rw [e, x3]
  have flag_ : flag.toUInt64 = redeemFlags x := by
    unfold redeemFlags
    rw [← B.keeps.data_byte b (o := 17) (by omega), e3]
    rfl
  dsimp only
  rw [flag_]
  rcases refused_or (SolanaM.require (redeemFlags x &&& (0xff ^^^ (flagAcceptZero ||| flagNoLock)) == 0) errMalformed) _ s with
    r | ⟨_, _, h, e⟩
  · exact .inl r
  rw [e, (require_ok.mp h).2]
  rcases refused_or (stackAlloc 88) _ s with r | ⟨arr, s1, h1, e⟩
  · exact .inl r
  obtain ⟨B1, -, -⟩ := B.list h1 (by decide) (by rw [top]; decide)
  rw [e, load_then, B1.count]
  split
  · rename_i lot
    rcases refused_or (SolanaM.require (UInt64.ofNat x.metas.length == 11) errAccounts) _ s1 with r | ⟨_, _, h, e⟩
    · exact .inl r
    obtain ⟨c5, x5⟩ := require_ok.mp h
    have all := word_is (by have := b.few; omega) c5
    rw [e, x5, load_then, B1.first]
    rcases refused_or (collect (x.slot 0) arr 11) _ s1 with r | ⟨_, t, h, e⟩
    · exact .inl r
    obtain ⟨G, B2, -⟩ := walked b B h1 h all size (by decide) (by decide) (by decide) (by decide)
    rw [e, load_then, load_then, B2.data, B2.program]
    exact .inr (.requestRedeem op lot G)
  · rename_i lot
    rcases refused_or (SolanaM.require (UInt64.ofNat x.metas.length == 10) errAccounts) _ s1 with r | ⟨_, _, h, e⟩
    · exact .inl r
    obtain ⟨c5, x5⟩ := require_ok.mp h
    have all := word_is (by have := b.few; omega) c5
    rw [e, x5, load_then, B1.first]
    rcases refused_or (collect (x.slot 0) arr 10) _ s1 with r | ⟨_, t, h, e⟩
    · exact .inl r
    obtain ⟨G, B2, below⟩ := walked b B h1 h all size (by decide) (by decide) (by decide) (by decide)
    have high := B2.high
    have n88 : (88 : UInt64).toNat = 88 := rfl
    obtain ⟨T, L, w⟩ := G.lend (k := 4) (p := arr + 80) (by decide)
      (show arr.toNat + 8 * (10 + 1) ≤ TOP by omega) rfl
    have B3 := B2.keep T.handed.keeps (fun a l => w.mem a (.inr (by
      have : arr.toNat + 8 * 10 + 8 ≤ a.toNat := by omega
      exact this))) (by rw [w.sp]; exact B2.low) (by rw [w.sp]; exact B2.deep)
    rw [e]
    unfold acc
    rw [load_then]
    rcases refused_or (storeU64 arr 80 (t.readU64 (arr + 8 * 4))) _ t with r | ⟨_, _, h, e⟩
    · exact .inl r
    rw [e, store64_ok.mp h, load_then, load_then, B3.data, B3.program]
    exact .inr (.requestRedeemLotless op (by simpa using lot) ⟨T, G.different⟩ L)

/-- An instruction with a reserved lot as its last account, or without: then the word of the request is written there. -/
theorem optional (b : x.Small) {input many fewer bytes aliases k p : UInt64} {f : UInt64 → UInt64 → UInt64 → SolanaM Unit}
    (B : Block x s input 40) (whole : (bytes + 7) &&& 0xFFFFFFFFFFFFFFF8 = bytes) (next : many.toNat = fewer.toNat + 1)
    (fit : 8 * many.toNat ≤ bytes.toNat) (small : bytes.toNat ≤ 240) (one : 1 ≤ fewer.toNat) (lk : k.toNat < fewer.toNat)
    (at_ : p = 8 * UInt64.ofNat fewer.toNat)
    (served : ∀ t arr, Twinned x t arr many.toNat 1 aliases → Served x (f arr x.programAt many t))
    (lent : ∀ t arr, Twinned x t arr fewer.toNat 1 aliases → Lent t arr fewer.toNat k → Served x (f arr x.programAt fewer t)) :
    let run := (do
      SolanaM.require ((← loadU64 input 24) == 1) errMalformed
      let arr ← stackAlloc bytes
      let count ← loadU64 input 0
      if count == many then collectPaired (← loadU64 input 8) arr many aliases
      else
        SolanaM.require (count == fewer) errAccounts
        collectPaired (← loadU64 input 8) arr fewer aliases
        storeU64 arr p (← acc arr k)
      f arr (← loadU64 input 32) count) s
    Refused run ∨ Served x run := by
  have top : TOP = 0x300000000 := rfl
  dsimp only
  rw [load_then, B.size]
  rcases refused_or (SolanaM.require (UInt64.ofNat x.data.size == 1) errMalformed) _ s with r | ⟨_, _, h, e⟩
  · exact .inl r
  obtain ⟨c, x2⟩ := require_ok.mp h
  have size : x.data.size = 1 := word_is (by have := b.ends; omega) c
  rw [e, x2]
  rcases refused_or (stackAlloc bytes) _ s with r | ⟨arr, s1, h1, e⟩
  · exact .inl r
  obtain ⟨B1, -, -⟩ := B.list h1 whole (by omega)
  rw [e, load_then, B1.count]
  split
  · rename_i c5
    have all := word_is (by have := b.few; omega) c5
    rw [load_then, B1.first]
    rcases refused_or (collectPaired (x.slot 0) arr many aliases) _ s1 with r | ⟨_, t, h, e⟩
    · exact .inl r
    obtain ⟨G, B2, -⟩ := walked_paired b B h1 h all size whole fit small (by omega)
    rw [e, load_then, B2.program, eq_of_beq c5]
    exact .inr (served t arr G)
  · rcases refused_or (SolanaM.require (UInt64.ofNat x.metas.length == fewer) errAccounts) _ s1 with r | ⟨_, _, h, e⟩
    · exact .inl r
    obtain ⟨c5, x5⟩ := require_ok.mp h
    have all := word_is (by have := b.few; omega) c5
    rw [e, x5, load_then, B1.first]
    rcases refused_or (collectPaired (x.slot 0) arr fewer aliases) _ s1 with r | ⟨_, t, h, e⟩
    · exact .inl r
    obtain ⟨G, B2, below⟩ := walked_paired b B h1 h all size whole (by omega) small one
    have high := B2.high
    obtain ⟨T, L, w⟩ := G.lend (k := k) (p := arr + p) lk (by omega) (by rw [at_])
    have B3 := B2.keep T.handed.keeps (fun a l => w.mem a (.inr (by omega))) (by rw [w.sp]; exact B2.low)
      (by rw [w.sp]; exact B2.deep)
    rw [e]
    unfold acc
    rw [load_then]
    rcases refused_or (storeU64 arr p (t.readU64 (arr + 8 * k))) _ t with r | ⟨_, _, h, e⟩
    · exact .inl r
    rw [e, store64_ok.mp h, load_then, B3.program, eq_of_beq c5]
    exact .inr (lent _ arr ⟨T, G.paired⟩ L)

theorem collecting (b : x.Small) {input : UInt64} (B : Block x s input 40) (op : byteArrayRead x.data 0 = 23) :
    Refused (runCollectRequest input s) ∨ Served x (runCollectRequest input s) := by
  have top : TOP = 0x300000000 := rfl
  unfold runCollectRequest
  rcases refused_or (lpShape input 10 1) _ s with r | ⟨_, _, h, e⟩
  · exact .inl r
  obtain ⟨e1, all, size⟩ := shaped b B h
  rw [e, e1]
  rcases refused_or (stackAlloc 128) _ s with r | ⟨arr, s1, h1, e⟩
  · exact .inl r
  obtain ⟨B1, -, -⟩ := B.list h1 (by decide) (by rw [top]; decide)
  rw [e, load_then, B1.first]
  rcases refused_or (collectPaired (x.slot 0) arr 10 collectAliases) _ s1 with r | ⟨_, t, h, e⟩
  · exact .inl r
  obtain ⟨G, B2, -⟩ := walked_paired b B h1 h all size (by decide) (by decide) (by decide) (by decide)
  rw [e, load_then, B2.program]
  exact .inr (.collectRequest op G)

/-! ### The dispatch of the pool's instructions -/

theorem choose {c : Prop} [Decidable c] {f g : SolanaM Unit} (yes : c → Refused (f s) ∨ Served x (f s))
    (no : ¬ c → Refused (g s) ∨ Served x (g s)) : Refused ((if c then f else g) s) ∨ Served x ((if c then f else g) s) := by
  by_cases q : c
  · rw [ite_eq_left q]; exact yes q
  · rw [ite_eq_right q]; exact no q

/-- **The Wrapper from the loader's state.** Take the state that the runtime model's loader makes of any instruction whose input
    is `Small`. The run of the entry point is refused, or it is the run of one of the fifteen functions (`Served`): the
    instruction has exactly the accounts and the data length of that instruction, no account is repeated but where the instruction
    permits it, and the function finds each account as the chain stores it (`Handed.shows`). -/
theorem from_loader (b : x.Small) : Refused (entrypoint ACC_MEM_LO x.state) ∨ Served x (entrypoint ACC_MEM_LO x.state) := by
  rcases dispatched b with r | ⟨input, s, B, -, e⟩
  · exact .inl r
  rw [e]
  generalize op_ : byteArrayRead x.data 0 = op
  unfold dispatch
  split
  · rename_i c; exact identity b B (op_.trans (eq_of_beq c))
  split
  · rename_i c
    exact with_data b (f := PerpUpG0004.Wrapper.graduate) (count := 30) (len := 45) (bytes := 240) B
      (by decide) (by decide) (by decide) (by decide) fun t arr G => .graduate (op_.trans (eq_of_beq c)) G
  split
  · rename_i c
    exact with_data b (f := PerpUpG0004.Wrapper.reserveMarket) (count := 10) (len := 25) (bytes := 80) B
      (by decide) (by decide) (by decide) (by decide) fun t arr G => .reserveMarket (op_.trans (eq_of_beq c)) G
  have is {k : UInt64} (l : k.toNat < 256) (c : (op.toUInt64 == k) = true) : byteArrayRead x.data 0 = k.toUInt8 := by
    rw [op_, ← eq_of_beq c]; simp
  unfold runLp
  refine choose (fun c => ?_) fun _ => ?_
  · exact terminal b B (is (by decide) c)
  refine choose (fun c => ?_) fun _ => ?_
  · exact without_data b (f := settleFeesAlone) (count := 10) (len := 1) (bytes := 80) B
      (by decide) (by decide) (by decide) (by decide) fun t arr G => .settleFees (is (by decide) c) G
  refine choose (fun c => ?_) fun _ => ?_
  · exact without_data b (f := PerpUpG0004.Wrapper.claimFees) (count := 5) (len := 1) (bytes := 40) B
      (by decide) (by decide) (by decide) (by decide) fun t arr G => .claimFees (is (by decide) c) G
  refine choose (fun c => ?_) fun _ => ?_
  · exact with_data b (f := PerpUpG0004.Wrapper.requestDeposit) (count := 11) (len := 29) (bytes := 88) B
      (by decide) (by decide) (by decide) (by decide) fun t arr G => .requestDeposit (is (by decide) c) G
  refine choose (fun c => ?_) fun _ => ?_
  · exact with_data b (f := PerpUpG0004.Wrapper.settleLocked) (count := 17) (len := 9) (bytes := 136) B
      (by decide) (by decide) (by decide) (by decide) fun t arr G => .settleLocked (is (by decide) c) G
  refine choose (fun c => ?_) fun _ => ?_
  · exact without_data b (f := PerpUpG0004.Wrapper.collectLocked) (count := 8) (len := 1) (bytes := 64) B
      (by decide) (by decide) (by decide) (by decide) fun t arr G => .collectLocked (is (by decide) c) G
  refine choose (fun c => ?_) fun _ => ?_
  · exact without_data b (f := PerpUpG0004.Wrapper.recoverOrphan) (count := 13) (len := 1) (bytes := 104) B
      (by decide) (by decide) (by decide) (by decide) fun t arr G => .recoverOrphan (is (by decide) c) G
  refine choose (fun c => ?_) fun _ => ?_
  · exact redeeming b B (is (by decide) c)
  refine choose (fun c => ?_) fun _ => ?_
  · exact asserting b B (is (by decide) c)
  refine choose (fun c => ?_) fun _ => ?_
  · exact optional b (f := PerpUpG0004.Wrapper.executeLpRequest) (many := 21) (fewer := 20) (bytes := 168) (k := 14) (p := 160) B
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun t arr G => .executeLpRequest (is (by decide) c) G) fun t arr G L => .executeLpRequestLotless (is (by decide) c) G L
  refine choose (fun c => ?_) fun _ => ?_
  · exact optional b (f := PerpUpG0004.Wrapper.cancelLpRequest) (many := 12) (fewer := 11) (bytes := 128) (k := 5) (p := 88) B
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun t arr G => .cancelLpRequest (is (by decide) c) G) fun t arr G L => .cancelLpRequestLotless (is (by decide) c) G L
  refine choose (fun c => ?_) fun _ => ?_
  · exact collecting b B (is (by decide) c)
  · exact .inl fun _ _ h => by cases h

end PerpUpG0004.Loader.Wrapper
