/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  What an accepted transfer or mint moves. The Wrapper orders both from the Token program, whose part no theorem about the Wrapper
  can prove, because the statements hold for every behaviour of the called programs. `Exact` is that part, as a premise: an accepted
  transfer lowers the balance of its source and raises that of its destination by the ordered amount, and an accepted mint raises
  the supply and the balance of its destination by it. It covers every accepted call of this form that `answers` handles, whoever
  makes it, not only those of the Wrapper. It speaks about nothing else: not about refused calls, not about other orders or
  programs, and not about a call that misses one of its conditions: `Listing` for the places of the account infos, `Placement` for
  those of the accounts, and `Alone` for the keys.

  The premise asks no more than the runtime's own model of the Token program gives: `exact_model` derives it for every runtime that
  answers the calls to the Token program as this model does, whatever its other programs do.
-/
import PerpUpG0004.LpPassing
import PerpUpG0004.LpRedeemSteps
import LeanSVM.Verify.SplTokenSpecs
import LeanSVM.Verify.TokenCpiBridge

set_option autoImplicit false

namespace PerpUpG0004.LpTokens

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0004.Wrapper
open PerpUpG0004.LpSteps PerpUpG0004.LpPassing PerpUpG0004.LpRedeemSteps
open PerpUpG0004.LpCollected (held)
open PerpUpG0004.CallFrame (call_accepted call_checked window_of)

/-- What another program answers to a call. -/
abbrev Answers := (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8)

/-- The supply that the mint at `x` records. -/
def supplyAt (s : SvmState) (x : UInt64) : UInt64 := s.readU64 (x + 88 + mintSupply)

/-- The accounts `l` lie where the runtime puts accounts, each apart from the others. -/
def Placement (l : List UInt64) : Prop := (∀ x ∈ l, Account x) ∧ ∀ x ∈ l, ∀ y ∈ l, Aside x y

/-- The account at `x` has another key than each of `l`. -/
def Alone (s : SvmState) (x : UInt64) (l : List UInt64) : Prop := ∀ y ∈ l, readPubkey s (x + 8) ≠ readPubkey s (y + 8)

/-- PREMISE about the Token program, a hypothesis of the theorems that use it and never an axiom. -/
structure Exact (answers : Answers) : Prop where
  /-- An accepted transfer had the amount in its source. It moves exactly the ordered amount. -/
  pays : ∀ (c : Transfer) (s t : SvmState) (ix infos n seeds k rc : UInt64), s.cpiHandler = answers →
    sysInvokeSignedC ix infos n seeds k s = .ok rc t → Asks c s.mem (callOf s ix infos n seeds k) →
    Listing (· ∈ [c.source, c.mint, c.dest, c.signer]) (callOf s ix infos n seeds k) →
    readPubkey s (c.token + 8) = tokenProgram → Placement [c.source, c.mint, c.dest, c.signer] →
    Alone s c.source [c.mint, c.dest, c.signer] → Alone s c.dest [c.mint, c.signer] →
    (held s c.source).toNat = (held t c.source).toNat + c.amount.toNat ∧
      (held t c.dest).toNat = (held s c.dest).toNat + c.amount.toNat
  /-- An accepted mint creates exactly the ordered amount. -/
  mints : ∀ (token mint dest signer amount : UInt64) (s t : SvmState) (ix infos n seeds k rc : UInt64), s.cpiHandler = answers →
    sysInvokeSignedC ix infos n seeds k s = .ok rc t →
    Placed ⟨token, [(mint, 1, 0), (dest, 1, 0), (signer, 0, 1)], 7, some amount⟩ s.mem (callOf s ix infos n seeds k) →
    Listing (· ∈ [mint, dest, signer]) (callOf s ix infos n seeds k) →
    readPubkey s (token + 8) = tokenProgram → Placement [mint, dest, signer] →
    Alone s mint [dest, signer] → Alone s dest [signer] →
    (supplyAt t mint).toNat = (supplyAt s mint).toNat + amount.toNat ∧ (held t dest).toNat = (held s dest).toNat + amount.toNat

/-! ### What the premise says about the orders of the Wrapper -/

section
variable {s t : SvmState} {size : Nat} {token mint dest signer amount : UInt64}

/-- An accepted transfer of the Wrapper has moved the amount. The keys are those of the state before the instruction built the
    call. -/
theorem transfer_moves {c : Transfer} (e : Exact s.cpiHandler) (called : Carried c size s t) (nt : Near s c.token)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (name : readPubkey s (c.token + 8) = tokenProgram)
    (place : Placement [c.source, c.mint, c.dest, c.signer]) (a1 : Alone s c.source [c.mint, c.dest, c.signer])
    (a2 : Alone s c.dest [c.mint, c.signer]) : (held s c.source).toNat = (held t c.source).toNat + c.amount.toNat ∧
      (held t c.dest).toNat = (held s c.dest).toNat + c.amount.toNat := by
  obtain ⟨u, ix, infos, n, seeds, k, rc, us, same, ask, listing, run⟩ := called
  have nm {x : UInt64} (m : x ∈ [c.source, c.mint, c.dest, c.signer]) : readPubkey u (x + 8) = readPubkey s (x + 8) :=
    us.name (near (place.1 x m) top).1 (by decide)
  have al {x : UInt64} {l : List UInt64} (m : x ∈ [c.source, c.mint, c.dest, c.signer])
      (sub : ∀ y ∈ l, y ∈ [c.source, c.mint, c.dest, c.signer]) (a : Alone s x l) : Alone u x l := fun y my => by
    rw [nm m, nm (sub y my)]; exact a y my
  have w {x : UInt64} (m : x ∈ [c.source, c.mint, c.dest, c.signer]) : held u x = held s x :=
    us.word (near (place.1 x m) top).2 (by decide)
  have k := e.pays c u t ix infos n seeds k rc (setting_handler same) run ask listing ((us.name nt (by decide)).trans name) place
    (al (by simp) (by simp) a1) (al (by simp) (by simp) a2)
  rwa [w (by simp), w (by simp)] at k

/-- An accepted mint of the Wrapper has created the amount. -/
theorem mint_moves (e : Exact s.cpiHandler)
    (called : Called ⟨token, [(mint, 1, 0), (dest, 1, 0), (signer, 0, 1)], 7, some amount⟩ size s t)
    (same : settingOf t = settingOf s) (nt : Near s token)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (name : readPubkey s (token + 8) = tokenProgram)
    (place : Placement [mint, dest, signer]) (a1 : Alone s mint [dest, signer]) (a2 : Alone s dest [signer]) :
    (supplyAt t mint).toNat = (supplyAt s mint).toNat + amount.toNat ∧
      (held t dest).toNat = (held s dest).toNat + amount.toNat := by
  obtain ⟨u, ix, infos, n, seeds, k, us, ask, listing, run⟩ := called
  have nm {x : UInt64} (m : x ∈ [mint, dest, signer]) : readPubkey u (x + 8) = readPubkey s (x + 8) :=
    us.name (near (place.1 x m) top).1 (by decide)
  have al {x : UInt64} {l : List UInt64} (m : x ∈ [mint, dest, signer]) (sub : ∀ y ∈ l, y ∈ [mint, dest, signer])
      (a : Alone s x l) : Alone u x l := fun y my => by rw [nm m, nm (sub y my)]; exact a y my
  have w {x : UInt64} (m : x ∈ [mint, dest, signer]) : held u x = held s x := us.word (near (place.1 x m) top).2 (by decide)
  have w' : supplyAt u mint = supplyAt s mint := us.word (near (place.1 mint (by simp)) top).2 (by decide)
  have k := e.mints token mint dest signer amount u t ix infos n seeds k 0 (setting_handler ((call_setting run).symm.trans same))
    run ask listing ((us.name nt (by decide)).trans name) place (al (by simp) (by simp) a1) (al (by simp) (by simp) a2)
  rwa [w (by simp), w'] at k
end

/-! ### The model of the runtime meets the premise -/

section
variable {m after : UInt64 → UInt8} {inv : CpiInvocation} {slots : List CpiCallerSlot} {infos r : List CpiAccountInfo}

/-- The accounts that the model works on stand in the order of the list of the call, each with the key named there. -/
theorem resolved_first {w : CpiAccountMeta} {ws : List CpiAccountMeta} (h : resolveCpiMetaInfos m infos (w :: ws) slots = some r) :
    ∃ x q, r = x :: q ∧ memEq32 m x.keyPtr w.pubkeyPtr = true ∧ resolveCpiMetaInfos m infos ws slots = some q := by
  simp only [resolveCpiMetaInfos] at h
  split at h
  · cases h
  rename_i x found
  split at h
  · cases h
  rename_i q rest
  obtain rfl := Option.some.inj h
  refine ⟨x, q, rfl, ?_, rest⟩
  split at found
  · rename_i i e
    obtain rfl := Option.some.inj found
    exact List.find?_some (p := fun info : CpiAccountInfo => memEq32 m info.keyPtr w.pubkeyPtr) e
  · obtain ⟨cs, e, rfl⟩ := Option.map_eq_some_iff.mp found
    have := List.find?_some e
    simp only [Bool.and_eq_true] at this
    exact this.2

/-- An account that the call names as writable, as the model finds it: it is the one of the list with this key. -/
theorem found_at {K : UInt64 → Prop} {x : UInt64} {i : CpiAccountInfo} (q : Passed m inv K)
    (res : resolveDefaultCpiInfos m inv = some r)
    (mine : i ∈ r) (named : ∃ w ∈ decodeCpiMetas m inv.metasPtr inv.metasLen.toNat, w.isWritable = true ∧ w.pubkeyPtr = x + 8)
    (key : memEq32 m i.keyPtr (x + 8) = true)
    (alone : ∀ y, K y → memReadPubkey m (y + 8) = memReadPubkey m (x + 8) → y = x) :
    i ∈ cpiActiveInfos m inv ∧ i.lamportsPtr = x + 72 ∧ i.dataPtr = x + 88 ∧ i.keyPtr = x + 8 ∧ Target m inv i := by
  have name : Named m inv i := by
    obtain ⟨w, a, b, c⟩ := named
    exact ⟨w, a, b, by rw [c]; exact key⟩
  have active := resolved_active q.privileges res mine name
  have t := q.target active name
  obtain ⟨-, y, y1, y2, e, ky⟩ := q.infos i (cpiActiveInfos_mem active)
  have e72 : i.lamportsPtr.toNat = y.toNat + 72 := by rw [e]; exact plus (by simp; omega)
  have k : i.keyPtr = y + 8 := UInt64.toNat_inj.mp (by have := t.key; rw [plus (by simp; omega)]; simp; omega)
  have d : i.dataPtr = y + 88 := UInt64.toNat_inj.mp (by have := t.data; rw [plus (by simp; omega)]; simp; omega)
  obtain rfl := alone y ky (by rw [k] at key; exact (memEq32_iff ..).mp key)
  exact ⟨active, e, d, k, t⟩

/-- What the called program proposes for a word in the data of such an account is what the runtime stores. -/
theorem stored {ix infos n seeds k rc x o : UInt64} {s t : SvmState} {i : CpiAccountInfo}
    (run : sysInvokeSignedC ix infos n seeds k s = .ok rc t) (ax : Account x)
    (active : i ∈ cpiActiveInfos s.mem (callOf s ix infos n seeds k)) (data : i.dataPtr = x + 88)
    (may : cpiMetaAllowsWrite s.mem (callOf s ix infos n seeds k) i = true)
    (own : memEq32 s.mem i.ownerPtr (callOf s ix infos n seeds k).progKeyPtr = true) (small : i.dataLen.toNat ≤ 1000)
    (inside : o.toNat + 8 ≤ i.dataLen.toNat) :
    t.readU64 (x + 88 + o) = memReadU64 (s.cpiHandler s.mem (callOf s ix infos n seeds k)).2 (x + 88 + o) := by
  obtain ⟨-, mem⟩ := call_checked run
  generalize callOf s ix infos n seeds k = inv at active may own mem ⊢
  generalize (s.cpiHandler s.mem inv).2 = after at mem ⊢
  have big := ax.2
  have e88 : (x + 88).toNat = x.toNat + 88 := plus (by simp; omega)
  have eo : (x + 88 + o).toNat = x.toNat + 88 + o.toNat := by rw [plus (by omega), e88]
  refine read64_same (s := { s with mem := after }) (by omega) fun a a1 a2 => ?_
  have long : o.toNat + 8 ≤ (cpiWritebackDataLen i.dataLen (memReadU64 after (i.infoPtr + 16))).toNat := by
    have ten : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
    have cap : (i.dataLen + MAX_PERMITTED_DATA_INCREASE).toNat = i.dataLen.toNat + 10240 := plus (by omega)
    have limit : MAX_ACCOUNT_DATA_LEN.toNat = 10485760 := rfl
    have capped : o.toNat + 8 ≤ (cpiCappedDataLen i.dataLen (memReadU64 after (i.infoPtr + 16))).toNat := by
      unfold cpiCappedDataLen
      split
      · rename_i more
        have := UInt64.lt_iff_toNat_lt.mp more
        split <;> omega
      · exact inside
    unfold cpiWritebackDataLen
    split <;> omega
  have near : a - (x + 88) < cpiWritebackDataLen i.dataLen (memReadU64 after (i.infoPtr + 16)) := by
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), e88]
    omega
  rw [mem]
  have yes : ((cpiActiveInfos s.mem inv).filterMap
      (cpiWriteWindowOf s.mem after inv · (cpiModeOf s inv))).any (·.contains a) = true := by
    refine List.any_eq_true.mpr ⟨_, List.mem_filterMap.mpr ⟨i, active, by simp only [cpiWriteWindowOf, may]; rfl⟩, ?_⟩
    simp [CpiWriteWindow.contains, own, data, near]
  simp only [yes, ite_true]

/-- The model finds the Token program behind its key. -/
theorem token_call {token : UInt64} (p : inv.progKeyPtr = token + 8) (k : memReadPubkey m (token + 8) = tokenProgram) :
    isSplTokenV1Inv m inv := by
  rw [← p] at k
  simp only [memReadPubkey, tokenProgram, Pubkey.mk.injEq] at k
  exact ⟨k.1, k.2.1, k.2.2.1, k.2.2.2⟩

theorem answered (h : defaultCpiHandler m inv = (0, after)) : ∃ r, resolveDefaultCpiInfos m inv = some r := by
  cases e : resolveDefaultCpiInfos m inv with
  | none => unfold defaultCpiHandler at h; rw [e] at h; cases h
  | some r => exact ⟨r, rfl⟩

theorem metas_all {k : Nat} {l : List CpiAccountMeta} (len : inv.metasLen.toNat = k) (h : decodeCpiMetas m inv.metasPtr k = l) :
    decodeCpiMetas m inv.metasPtr inv.metasLen.toNat = l := by rw [len]; exact h

theorem listed_four {w1 w2 w3 w4 : CpiAccountMeta} (len : inv.metasLen = 4) (l : decodeCpiMetas m inv.metasPtr 4 = [w1, w2, w3, w4])
    (h : resolveDefaultCpiInfos m inv = some r) : ∃ x1 x2 x3 x4, r = [x1, x2, x3, x4] ∧ memEq32 m x1.keyPtr w1.pubkeyPtr = true ∧
      memEq32 m x2.keyPtr w2.pubkeyPtr = true ∧ memEq32 m x3.keyPtr w3.pubkeyPtr = true ∧
      memEq32 m x4.keyPtr w4.pubkeyPtr = true := by
  unfold resolveDefaultCpiInfos at h
  split at h
  · cases h
  rw [len, show (4 : UInt64).toNat = 4 from rfl, l] at h
  obtain ⟨x1, _, rfl, k1, h⟩ := resolved_first h
  obtain ⟨x2, _, rfl, k2, h⟩ := resolved_first h
  obtain ⟨x3, _, rfl, k3, h⟩ := resolved_first h
  obtain ⟨x4, _, rfl, k4, h⟩ := resolved_first h
  obtain rfl := Option.some.inj h
  exact ⟨x1, x2, x3, x4, rfl, k1, k2, k3, k4⟩

theorem listed_three {w1 w2 w3 : CpiAccountMeta} (len : inv.metasLen.toNat = 3) (l : decodeCpiMetas m inv.metasPtr 3 = [w1, w2, w3])
    (h : resolveDefaultCpiInfos m inv = some r) : ∃ x1 x2 x3, r = [x1, x2, x3] ∧ memEq32 m x1.keyPtr w1.pubkeyPtr = true ∧
      memEq32 m x2.keyPtr w2.pubkeyPtr = true ∧ memEq32 m x3.keyPtr w3.pubkeyPtr = true := by
  unfold resolveDefaultCpiInfos at h
  split at h
  · cases h
  rw [len, l] at h
  obtain ⟨x1, _, rfl, k1, h⟩ := resolved_first h
  obtain ⟨x2, _, rfl, k2, h⟩ := resolved_first h
  obtain ⟨x3, _, rfl, k3, h⟩ := resolved_first h
  obtain rfl := Option.some.inj h
  exact ⟨x1, x2, x3, rfl, k1, k2, k3⟩

theorem writes_allowed {idx : Nat} {i : CpiAccountInfo} (h : cpiCalleeIsWritable m inv idx i = true) :
    cpiMetaAllowsWrite m inv i = true := by
  unfold cpiCalleeIsWritable at h
  unfold cpiMetaAllowsWrite
  split at h
  · cases h
  · rename_i no
    rw [ite_eq_right no]
    dsimp only at h
    split at h
    · exact (Bool.and_eq_true _ _ ▸ h).2
    · cases h
end

/-- What the model checks of the two accounts that a mint may write. -/
theorem mint_checks {m after : UInt64 → UInt8} {inv : CpiInvocation} {x1 x2 x3 : CpiAccountInfo} {q : List CpiAccountInfo}
    (prog : isSplTokenV1Inv m inv) (len : inv.dataLen ≥ 9) (op : m inv.dataPtr = 7)
    (res : resolveDefaultCpiInfos m inv = some (x1 :: x2 :: x3 :: q)) (ok : defaultCpiHandler m inv = (0, after)) :
    cpiCalleeIsWritable m inv 0 x1 = true ∧ cpiCalleeIsWritable m inv 1 x2 = true ∧ memEq32 m x1.ownerPtr inv.progKeyPtr = true ∧
      memEq32 m x2.ownerPtr inv.progKeyPtr = true ∧ x1.dataLen = 82 ∧ x2.dataLen = 165 := by
  obtain ⟨p0, p1, p2, p3⟩ := prog
  have l1 : ¬ inv.dataLen < 1 := UInt64.not_lt.mpr (UInt64.le_trans (by decide) len)
  have l9 : ¬ inv.dataLen < 9 := UInt64.not_lt.mpr len
  unfold defaultCpiHandler at ok
  simp only [res, p0, p1, p2, p3, l1, l9, op, show ((7 : UInt8) == 3) = false by decide, show ((7 : UInt8) == 12) = false by decide,
    show ((7 : UInt8) == 7) = true by decide,
    show ((TOKEN_PROG_W0 ||| TOKEN_PROG_W1 ||| TOKEN_PROG_W2 ||| TOKEN_PROG_W3) == 0) = false
      by decide, show (TOKEN_PROG_W0 == 0x93a165d7e1f6dd06 && TOKEN_PROG_W1 == 0xac79ebce46e1cbd9 &&
        TOKEN_PROG_W2 == 0x91375b5fed85b41c && TOKEN_PROG_W3 == 0xa900ff7e85f58c3a) = true by decide,
    Bool.false_eq_true, ite_false, ite_true] at ok
  split at ok
  · cases ok
  rename_i no
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true', Bool.not_eq_false, beq_iff_eq] at no
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, -⟩, c4⟩, c5⟩, c6⟩, c7⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := no
  exact ⟨c1, c2, c4, c5, by simpa using c6, by simpa using c7⟩

/-- **The runtime's model of the Token program meets the premise**, together with any behaviour of the other programs. -/
theorem exact_model {answers : Answers}
    (model : ∀ m inv, memReadPubkey m inv.progKeyPtr = tokenProgram → answers m inv = defaultCpiHandler m inv) : Exact answers := by
  constructor
  · intro c s t ix infos n seeds k rc e run ask listing token place alone1 alone2
    have rc0 := call_accepted run
    have q : Passed s.mem (callOf s ix infos n seeds k) (· ∈ [c.source, c.mint, c.dest, c.signer]) :=
      passed_run run listing fun _ h => h
    have sto := @stored ix infos n seeds k rc
    obtain ⟨p, len, dl, metas, op, amount, -, -⟩ := ask
    have prog : memReadPubkey s.mem (callOf s ix infos n seeds k).progKeyPtr = tokenProgram := by rw [p]; exact token
    rw [e, model _ _ prog] at rc0
    generalize after' : (defaultCpiHandler s.mem (callOf s ix infos n seeds k)).2 = after
    have ok : defaultCpiHandler s.mem (callOf s ix infos n seeds k) = (0, after) := Prod.ext rc0 after'
    obtain ⟨r, res⟩ := answered ok
    obtain ⟨x1, x2, x3, x4, rfl, k1, k2, k3, k4⟩ := listed_four len metas res
    have ms := metas_all (by rw [len]; rfl) metas
    simp only [Alone, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at alone1 alone2
    obtain ⟨act1, l1, d1, key1, -⟩ := found_at q res (by simp) ⟨_, by rw [ms]; exact .head _, rfl, rfl⟩ k1 (by
      intro y my h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at my
      rcases my with rfl | rfl | rfl | rfl
      · rfl
      · exact absurd h.symm alone1.1
      · exact absurd h.symm alone1.2.1
      · exact absurd h.symm alone1.2.2)
    obtain ⟨act3, l3, d3, key3, -⟩ := found_at q res (by simp) ⟨_, by rw [ms]; exact .tail _ (.tail _ (.head _)), rfl, rfl⟩ k3 (by
      intro y my h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at my
      rcases my with rfl | rfl | rfl | rfl
      · exact absurd h alone1.2.1
      · exact absurd h.symm alone2.1
      · rfl
      · exact absurd h.symm alone2.2)
    have a1 := place.1 c.source (by simp); have a3 := place.1 c.dest (by simp)
    have h1 := a1.2; have h3 := a3.2
    have apart : c.source.toNat + 10328 ≤ c.dest.toNat ∨ c.dest.toNat + 10328 ≤ c.source.toNat :=
      (place.2 c.source (by simp) c.dest (by simp)).resolve_left fun q => alone1.2.1 (by rw [q])
    have n64 (x : UInt64) (l : x.toNat < 2 ^ 62) : (x + 88 + 64).toNat = x.toNat + 152 := by
      rw [plus (by rw [plus (by simp; omega)]; simp; omega), plus (by simp; omega)]; simp
    have n72 (x : UInt64) (l : x.toNat < 2 ^ 62) : (x + 72).toNat = x.toNat + 72 := plus (by simp; omega)
    have s1 := n64 _ h1; have s3 := n64 _ h3; have u1 := n72 _ h1; have u3 := n72 _ h3
    have e8 : (8 : UInt64).toNat = 8 := rfl
    have e65 : (65 : UInt64).toNat = 65 := rfl
    have full := SplTokenSpecs.defaultCpiHandler_splTransferChecked_full s.mem after (callOf s ix infos n seeds k) x1 x2 x3 x4 []
      (token_call p token) (by rw [dl]; decide) op res (by
        refine Bool.eq_false_iff.mpr fun z => ?_
        rw [key1, key3] at z
        exact alone1.2.1 ((memEq32_iff ..).mp z)) (by rw [d1, s1]; omega) (by rw [d3, s3]; omega) (by rw [l1, u1]; omega)
      (by rw [l3, u3]; omega) (by unfold spansDisjoint; rw [d1, d3, s1, s3, e8, e65]; omega)
      (by unfold spansDisjoint; rw [d1, l1, s1, u1, e8, e65]; omega) (by unfold spansDisjoint; rw [d3, l1, s3, u1, e8]; omega)
      (by unfold spansDisjoint; rw [d1, l3, s1, u3, e8, e65]; omega) (by unfold spansDisjoint; rw [d3, l3, s3, u3, e8]; omega) ok
    obtain ⟨w1, w3, -, o1, o3, z1, z3, -, -, -, -, -, -, enough, fits, b1, b3, -⟩ := full
    have t1 := sto run a1 act1 d1 (writes_allowed w1) o1 (o := 64) (by rw [z1]; decide) (by rw [z1]; decide)
    have t3 := sto run a3 act3 d3 (writes_allowed w3) o3 (o := 64) (by rw [z3]; decide) (by rw [z3]; decide)
    rw [e, model _ _ prog, after'] at t1 t3
    rw [amount] at enough fits b1 b3
    rw [d1] at b1 enough
    rw [d3] at b3 fits
    have v1 : held t c.source = held s c.source - c.amount := t1.trans b1
    have v3 : held t c.dest = held s c.dest + c.amount := t3.trans b3
    refine ⟨?_, ?_⟩
    · have le : c.amount.toNat ≤ (held s c.source).toNat := enough
      rw [v1, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr le)]
      omega
    · rw [v3]; exact plus fits
  · intro token mint dest signer amount s t ix infos n seeds k rc e run ask listing tok place alone1 alone2
    have rc0 := call_accepted run
    have q : Passed s.mem (callOf s ix infos n seeds k) (· ∈ [mint, dest, signer]) := passed_run run listing fun _ h => h
    have sto := @stored ix infos n seeds k rc
    obtain ⟨p, len, metas, op, ⟨dl, am⟩, -⟩ := ask
    have prog : memReadPubkey s.mem (callOf s ix infos n seeds k).progKeyPtr = tokenProgram := by rw [p]; exact tok
    rw [e, model _ _ prog] at rc0
    generalize after' : (defaultCpiHandler s.mem (callOf s ix infos n seeds k)).2 = after
    have ok : defaultCpiHandler s.mem (callOf s ix infos n seeds k) = (0, after) := Prod.ext rc0 after'
    obtain ⟨r, res⟩ := answered ok
    obtain ⟨x1, x2, x3, rfl, k1, k2, k3⟩ := listed_three len metas res
    have ms := metas_all len metas
    simp only [Alone, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at alone1 alone2
    obtain ⟨act1, l1, d1, key1, -⟩ := found_at q res (by simp) ⟨_, by rw [ms]; exact .head _, rfl, rfl⟩ k1 (by
      intro y my h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at my
      rcases my with rfl | rfl | rfl
      · rfl
      · exact absurd h.symm alone1.1
      · exact absurd h.symm alone1.2)
    obtain ⟨act2, l2, d2, key2, -⟩ := found_at q res (by simp) ⟨_, by rw [ms]; exact .tail _ (.head _), rfl, rfl⟩ k2 (by
      intro y my h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at my
      rcases my with rfl | rfl | rfl
      · exact absurd h alone1.1
      · rfl
      · exact absurd h.symm alone2)
    have a1 := place.1 mint (by simp); have a2 := place.1 dest (by simp)
    have h1 := a1.2; have h2 := a2.2
    have apart : mint.toNat + 10328 ≤ dest.toNat ∨ dest.toNat + 10328 ≤ mint.toNat :=
      (place.2 mint (by simp) dest (by simp)).resolve_left fun q => alone1.1 (by rw [q])
    have s1 : (mint + 88 + 36).toNat = mint.toNat + 124 := by
      rw [plus (by rw [plus (by simp; omega)]; simp; omega), plus (by simp; omega)]; simp
    have s2 : (dest + 88 + 64).toNat = dest.toNat + 152 := by
      rw [plus (by rw [plus (by simp; omega)]; simp; omega), plus (by simp; omega)]; simp
    have e8 : (8 : UInt64).toNat = 8 := rfl
    have effect := TokenCpiBridge.splV1_mintTo_handler_effect (token_call p tok) (by rw [dl]; decide) op res (by rw [d1, s1]; omega)
      (by rw [d2, s2]; omega) (by unfold spansDisjoint; rw [d1, d2, s1, s2, e8]; omega) ok
    obtain ⟨w1, w2, o1, o2, z1, z2⟩ := mint_checks (token_call p tok) (by rw [dl]; decide) op res ok
    obtain ⟨-, -, f1, f2, b1, b2, -⟩ := effect
    have t1 := sto run a1 act1 d1 (writes_allowed w1) o1 (o := 36) (by rw [z1]; decide) (by rw [z1]; decide)
    have t2 := sto run a2 act2 d2 (writes_allowed w2) o2 (o := 64) (by rw [z2]; decide) (by rw [z2]; decide)
    rw [e, model _ _ prog, after'] at t1 t2
    rw [am] at f1 f2 b1 b2
    rw [d1] at b1 f1
    rw [d2] at b2 f2
    have v1 : supplyAt t mint = supplyAt s mint + amount := t1.trans b1
    have v2 : held t dest = held s dest + amount := t2.trans b2
    exact ⟨by rw [v1]; exact plus f1, by rw [v2]; exact plus f2⟩

end PerpUpG0004.LpTokens
