/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  When the Token program takes a transfer out of an escrow. The Token program is not ours: that it answers as the runtime model's
  classic Token program does is the assumption `TokenAnswers`. Under it, a `TransferChecked` that its authority signs goes
  through if the two accounts can hold the asset, the escrow holds the amount and the account that receives it can take it.
-/
import PerpUpG0004.LpSteps
import LeanSVM.Verify.CallAccepted
import LeanSVM.Verify.InputCpiSpecs

set_option autoImplicit false

namespace PerpUpG0004.TokenTakes

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.CpiInvokeAuto PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Wrapper
open PerpUpG0004.LpSteps (Usable tokenProgram)

/-- **The Token program answers a `TransferChecked`, ten bytes that begin with 12, as the runtime model's does.** Nothing is assumed about its other instructions or
    any other program. -/
def TokenAnswers (h : VerifyCpiHandler) : Prop := ∀ m i, isSplTokenV1Inv m i → i.dataLen = 10 → m i.dataPtr = 12 → h m i = defaultCpiHandler m i

/-- lean-svm's rule for called programs, under which accounts are created, contains it. -/
theorem TokenAnswers.of_policy {p : Pubkey} {h : VerifyCpiHandler} (r : CpiPolicyNested p h) : TokenAnswers h :=
  fun m i t _ o => r.1 m i (.inr ⟨t, by rw [o]; decide⟩)

/-- The mint at `a`: initialised, with six decimals. -/
structure IsMint (s : SvmState) (a : UInt64) : Prop where
  program : readPubkey s (a + 40) = tokenProgram
  size : s.readU64 (a + 80) = 82
  live : s.readU8 (a + 88 + 45) = 1
  six : s.readU8 (a + 88 + 44) = 6

/-- The amount held by the token account at `a`. -/
def held (s : SvmState) (a : UInt64) : Nat := (s.readU64 (a + 88 + 64)).toNat

/-- **A transfer that can be made:** source and destination are initialised accounts of the mint, neither frozen nor wrapped SOL,
    the pool has authority over the source and nobody is its delegate, the source holds the amount, and the destination's
    balance stays below 2^64. -/
structure Can (s : SvmState) (c : Transfer) : Prop where
  token : readPubkey s (c.token + 8) = tokenProgram
  source : Usable s c.source (readPubkey s (c.mint + 8)) (readPubkey s (c.signer + 8))
  plain : s.readU32 (c.source + 88 + 109) = 0
  free : s.readU32 (c.source + 88 + 72) = 0
  mint : IsMint s c.mint
  dest : ∃ owner, Usable s c.dest (readPubkey s (c.mint + 8)) owner
  plain' : s.readU32 (c.dest + 88 + 109) = 0
  enough : c.amount.toNat ≤ held s c.source
  fits : held s c.dest + c.amount.toNat < 2 ^ 64

/-- The four accounts of a transfer as the call lists them. -/
def views (c : Transfer) : List AccountView := [c.source, c.mint, c.dest, c.signer]
def entries (c : Transfer) : List MetaEntry := [(c.source, 1, 0), (c.mint, 0, 0), (c.dest, 1, 0), (c.signer, 0, 1)]

/-- Four different accounts of the instruction, each beside the others. -/
structure Four (s : SvmState) (c : Transfer) : Prop where
  token : Account c.token
  all : ∀ a ∈ views c, Account a
  gap : ∀ a ∈ views c, ∀ b ∈ views c, a ≠ b → a.toNat + 160 ≤ b.toNat ∨ b.toNat + 160 ≤ a.toNat
  names : ((views c).map (accKey s)).Nodup
  small : s.readU64 (c.signer + 80) ≤ MAX_ACCOUNT_DATA_LEN

section
variable {s u : SvmState} {call : CpiCallArgs} {c : Transfer} {ix : LeanSVM.ByteSlice}

theorem same_view (q : Four s c) {a b : AccountView} (l : a ∈ views c) (l' : b ∈ views c) (e : accKey s a = accKey s b) : a = b := by
  have n := q.names
  simp only [views, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at n l l'
  obtain ⟨⟨n1, n2, n3⟩, ⟨n4, n5⟩, n6, -⟩ := n
  rcases l with rfl | rfl | rfl | rfl <;> rcases l' with rfl | rfl | rfl | rfl <;>
    first | rfl | exact absurd e (by assumption) | exact absurd e.symm (by assumption)

/-- The byte at `y` lies in neither of the two balances. -/
def Beyond (c : Transfer) (y : UInt64) : Prop :=
  (y.toNat < c.source.toNat + 152 ∨ c.source.toNat + 160 ≤ y.toNat) ∧ (y.toNat < c.dest.toNat + 152 ∨ c.dest.toNat + 160 ≤ y.toNat)

/-- The amount has gone from the one balance to the other. -/
structure Shifted (c : Transfer) (s t : SvmState) : Prop where
  source : t.readU64 (c.source + 88 + 64) = s.readU64 (c.source + 88 + 64) - c.amount
  dest : t.readU64 (c.dest + 88 + 64) = s.readU64 (c.dest + 88 + 64) + c.amount

/-- What the runtime writes back into the data of an account that the called program owns and may write. -/
theorem writes_back {call : CpiCallArgs} {u t : SvmState} {info : CpiAccountInfo} {k : Nat} {p v : UInt64} (ok : SignedCpiCallSpec call u t)
    (size : info.dataLen.toNat ≤ 4096) (may : cpiCalleeIsWritable u.mem (call.inv u) k info = true)
    (found : (call.inv u).infos.find? (fun j => memEq32 u.mem j.keyPtr info.keyPtr) = some info)
    (own : memEq32 u.mem info.ownerPtr (call.inv u).progKeyPtr = true) (room : p.toNat + 8 ≤ 2 ^ 64)
    (lo : info.dataPtr.toNat ≤ p.toNat) (hi : p.toNat + 8 ≤ info.dataPtr.toNat + info.dataLen.toNat)
    (new : memReadU64 (u.cpiHandler u.mem (call.inv u)).2 p = v) : t.readU64 p = v := by
  have wrt := cpiMetaAllowsWrite_of_calleeWritable _ _ _ _ may
  rw [← new]
  refine readU64_eq_of_memEqRange (s1 := t) (s2 := { u with mem := (u.cpiHandler u.mem (call.inv u)).2 }) room fun x hx => ?_
  have h1 := hx.1; have h2 := hx.2
  have n8 : (8 : UInt64).toNat = 8 := rfl
  have most : MAX_PERMITTED_DATA_INCREASE.toNat ≤ 2 ^ 32 := by decide
  exact ok.writeback_owned_mem (mem_cpiActiveInfos_of_writable_find? _ _ _ ok.privileges wrt found) wrt own (by omega)
    (UInt64.lt_iff_toNat_lt.mpr (by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]; omega))

/-- **The Token program takes the transfer** and changes nothing but the two balances. The authority signed the instruction or signs by
    its seeds. `u` is the state of the call, `s` one with the
    same accounts. -/
theorem takes (can : Can s c) (four : Four s c) (answers : TokenAnswers s.cpiHandler)
    (wire : CpiInvokeSpec s u call c.token ix (entries c) (views c)) (low : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (code : u.mem ix.ptr = 12 ∧ memReadU64 u.mem (ix.ptr + 1) = c.amount ∧ u.mem (ix.ptr + 9) = 6) (len : ix.len = 10)
    (listed : (call.inv u).metasPtr ≠ 0)
    (writes : SplTokenSpecs.accCallerWritable s c.source = true ∧ SplTokenSpecs.accCallerWritable s c.dest = true)
    (signed : SplTokenSpecs.accCallerSigner s c.signer = true ∨
      cpiSignedBySeeds u.mem u.callerProgramId (AccountView.keyPtr c.signer) call.seedsPtr call.seedsLen = true)
    (within : s.txDataAllocated ≤ MAX_TX_DATA_ALLOC) (linked : u.linkedCalleeProgs = []) :
    Admitted s u call ∧ (∀ y, Beyond c y → (s.cpiHandler u.mem (call.inv u)).2 y = u.mem y) ∧
      ∀ t, SignedCpiCallSpec call u t → Shifted c s t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hi : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have above (x : UInt64) (h : STACK_MEM_HI.toNat ≤ x.toNat) : u.mem x = s.mem x := wire.above x (by omega)
  obtain ⟨aT, aA, gap, names, small⟩ := four
  have a1 := aA c.source (by simp [views]); have a2 := aA c.mint (by simp [views])
  have a3 := aA c.dest (by simp [views]); have a4 := aA c.signer (by simp [views])
  -- reading an account in the state of the call
  have at_ {a : UInt64} (h : Account a) (o : UInt64) (l : o.toNat ≤ 4096) : (a + o).toNat = a.toNat + o.toNat := plus (by have := h.2; omega)
  have at2 {a : UInt64} (h : Account a) (o : UInt64) (l : o.toNat ≤ 4096) : (a + 88 + o).toNat = a.toNat + 88 + o.toNat := by
    have e := at_ h 88 (by decide)
    have n88 : (88 : UInt64).toNat = 88 := rfl
    rw [plus (by have := h.2; omega), e, n88]
  have k8 {a : UInt64} (h : Account a) : readPubkey u (a + 8) = readPubkey s (a + 8) := by
    have := at_ h 8 (by decide); have := h.1; have := h.2
    have n8 : (8 : UInt64).toNat = 8 := rfl
    exact key_same (by omega) fun x l _ => above x (by omega)
  have k40 {a : UInt64} (h : Account a) : readPubkey u (a + 40) = readPubkey s (a + 40) := by
    have := at_ h 40 (by decide); have := h.1; have := h.2
    have n8 : (40 : UInt64).toNat = 40 := rfl
    exact key_same (by omega) fun x l _ => above x (by omega)
  have kd {a : UInt64} (h : Account a) (o : UInt64) (l : o.toNat ≤ 4096) : readPubkey u (a + 88 + o) = readPubkey s (a + 88 + o) := by
    have := at2 h o l; have := h.1; have := h.2
    exact key_same (by omega) fun x l _ => above x (by omega)
  have w8 {a : UInt64} (h : Account a) (o : UInt64) (l : o.toNat ≤ 4096) : u.mem (a + 88 + o) = s.mem (a + 88 + o) := by
    have := at2 h o l; have := h.1
    exact above _ (by omega)
  have w64 {p : UInt64} (h : ACC_MEM_LO.toNat ≤ p.toNat) (l : p.toNat + 8 ≤ 2 ^ 64) : memReadU64 u.mem p = s.readU64 p :=
    readU64_eq_of_memEqRange (s1 := u) (s2 := s) (by exact l) fun x hx => above x (by have := hx.1; omega)
  have w32 {a : UInt64} (h : Account a) (o : UInt64) (l : o.toNat ≤ 4096) : memReadU32 u.mem (a + 88 + o) = s.readU32 (a + 88 + o) := by
    have := at2 h o l; have := h.1; have := h.2
    exact readU32_eq_of_memEqRange (s1 := u) (s2 := s) (by omega) fun x hx => above x (by have := hx.1; omega)
  have z88 (a : UInt64) (t : SvmState) : readPubkey t (a + 88 + 0) = readPubkey t (a + 88) := by rw [UInt64.add_zero]
  -- the call as it is decoded
  let inv := call.inv u
  let si := expectedCpiInfo s call.infosPtr c.source
  let mi := expectedCpiInfo s (call.infosPtr + 56) c.mint
  let di := expectedCpiInfo s (call.infosPtr + 56 + 56) c.dest
  let ai := expectedCpiInfo s (call.infosPtr + 56 + 56 + 56) c.signer
  have infos : inv.infos = [si, mi, di, ai] := wire.infos
  have metas : decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat = [⟨c.source + 8, true, false⟩, ⟨c.mint + 8, false, false⟩,
      ⟨c.dest + 8, true, false⟩, ⟨c.signer + 8, false, true⟩] := wire.metas
  have count : inv.metasLen.toNat = 4 := by
    have h := congrArg List.length metas
    rwa [decodeCpiMetas_length] at h
  have four_ : inv.metasLen = 4 := UInt64.toNat_inj.mp count
  have listed_ : (inv.metasPtr == 0) = false := beq_false_of_ne listed
  have key : inv.progKeyPtr = c.token + 8 := wire.programPtr
  have dat : inv.dataPtr = ix.ptr := wire.dataPtr
  have datLen : inv.dataLen = 10 := wire.dataLen.trans len
  have priv : inv.callerSlotPrivileges = s.callerSlotPrivileges := wire.privileges
  have nk {a b : AccountView} (l : a ∈ views c) (l' : b ∈ views c) (n : a ≠ b) : memEq32 u.mem (a + 8) (b + 8) = false := by
    refine Bool.eq_false_iff.mpr fun e => n (same_view ⟨aT, aA, gap, names, small⟩ l l' ?_)
    have e := (memEq32_iff_readPubkey u _ _).mp e
    rwa [k8 (aA a l), k8 (aA b l')] at e
  have guard : ((inv.metasLen != 0 && inv.metasPtr == 0) || inv.metasLen > 255) = false := by rw [four_, listed_]; decide
  have some_ : (inv.metasLen == 0 || inv.metasPtr == 0) = false := by rw [four_, listed_]; decide
  have mk (a : UInt64) : memEq32 u.mem a a = true := (memEq32_iff_readPubkey u _ _).mpr rfl
  have v1 : c.source ∈ views c := by simp [views]
  have v2 : c.mint ∈ views c := by simp [views]
  have v3 : c.dest ∈ views c := by simp [views]
  have v4 : c.signer ∈ views c := by simp [views]
  have n := names
  simp only [views, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at n
  obtain ⟨⟨n12, n13, n14⟩, ⟨n23, n24⟩, n34, -⟩ := n
  have m12 := nk v1 v2 fun e => n12 (by rw [e]); have m13 := nk v1 v3 fun e => n13 (by rw [e])
  have m14 := nk v1 v4 fun e => n14 (by rw [e]); have m23 := nk v2 v3 fun e => n23 (by rw [e])
  have m24 := nk v2 v4 fun e => n24 (by rw [e]); have m34 := nk v3 v4 fun e => n34 (by rw [e])
  have resolved : resolveDefaultCpiInfos u.mem inv = some [si, mi, di, ai] := by
    unfold resolveDefaultCpiInfos
    rw [guard, metas, infos]
    simp only [Bool.false_eq_true, ↓reduceIte, resolveCpiMetaInfos, List.find?_cons, show si.keyPtr = c.source + 8 from rfl,
      show mi.keyPtr = c.mint + 8 from rfl, show di.keyPtr = c.dest + 8 from rfl, show ai.keyPtr = c.signer + 8 from rfl, mk, m12, m13, m14,
      m23, m24, m34]
  have may {a : AccountView} (p : UInt64) (h : Account a) (w : SplTokenSpecs.accCallerWritable s a = true) :
      (cpiCallerPrivileges inv.callerSlotPrivileges u.mem (expectedCpiInfo s p a)).2 = true := by
    have := h.1; have := h.2
    rw [priv, SplTokenSpecs.cpiCallerPrivileges_eq_accCaller_hi (s0 := s) (sPrep := u) (acc := a) rfl rfl (by omega) (by omega) above]
    exact w
  have w0 : cpiCalleeIsWritable u.mem inv 0 si = true := by
    unfold cpiCalleeIsWritable
    rw [may _ a1 writes.1, Bool.or_assoc, some_, metas]
    simp [show si.keyPtr = c.source + 8 from rfl, mk]
  have w2 : cpiCalleeIsWritable u.mem inv 2 di = true := by
    unfold cpiCalleeIsWritable
    rw [may _ a3 writes.2, Bool.or_assoc, some_, metas]
    simp [show di.keyPtr = c.dest + 8 from rfl, mk]
  have s3 : cpiCalleeIsSigner u.mem inv 3 ai = true := by
    unfold cpiCalleeIsSigner
    have g : ((cpiCallerPrivileges inv.callerSlotPrivileges u.mem ai).1 ||
        cpiSignedBySeeds u.mem inv.callerProgramId ai.keyPtr inv.seedsPtr inv.seedsLen) = true := by
      have := a4.1; have := a4.2
      rw [priv, SplTokenSpecs.cpiCallerPrivileges_eq_accCaller_hi (s0 := s) (sPrep := u) (acc := c.signer) rfl rfl (by omega) (by omega) above]
      exact Bool.or_eq_true_iff.mpr signed
    rw [some_, metas, g]
    simp [show ai.keyPtr = c.signer + 8 from rfl, mk]
  obtain ⟨tok, src, sp, sf, mint, ⟨owner, dst⟩, dp, enough, fits⟩ := can
  obtain ⟨s1, s2, s3', s4, s5⟩ := src
  obtain ⟨d1, d2, d3, d4, d5⟩ := dst
  obtain ⟨p1, p2, p3, p4⟩ := mint
  have ok {p q : UInt64} (e : readPubkey u p = readPubkey u q) : memEq32 u.mem p q = true := (memEq32_iff_readPubkey u _ _).mpr e
  have kt : readPubkey u (c.token + 8) = tokenProgram := (k8 aT).trans tok
  have callIs : isSplTokenV1Inv u.mem inv := (isSplTokenV1Inv_iff_readPubkey u inv).mpr (by rw [key, kt]; rfl)
  have data1 {a : UInt64} (h : Account a) : readPubkey u (a + 88) = readPubkey s (a + 88) := by
    have := kd h 0 (by decide); rwa [z88, z88] at this
  have b64 {a : UInt64} (h : Account a) : memReadU64 u.mem (a + 88 + 64) = s.readU64 (a + 88 + 64) := by
    have := at2 h 64 (by decide); have := h.1; have := h.2
    have n64 : (64 : UInt64).toNat = 64 := rfl
    exact w64 (by omega) (by omega)
  have q1 := at2 a1 64 (by decide); have q3 := at2 a3 64 (by decide)
  have g13 := gap _ v1 _ v3 fun e => n13 (by rw [e])
  have n64 : (64 : UInt64).toNat = 64 := rfl
  have n8 : (8 : UInt64).toNat = 8 := rfl
  have hs := a1.2; have hd := a3.2; have hs' := a1.1; have hd' := a3.1
  have o1 : memEq32 u.mem si.ownerPtr inv.progKeyPtr = true := ok (by rw [key]; exact (k40 a1).trans (s1.trans kt.symm))
  have o3 : memEq32 u.mem di.ownerPtr inv.progKeyPtr = true := ok (by rw [key]; exact (k40 a3).trans (d1.trans kt.symm))
  have whole := defaultCpiHandler_splTransferChecked_succeeds u.mem inv si mi di ai [] callIs (by rw [datLen]; decide)
    (by rw [dat]; exact code.1) resolved w0 w2 s3
    o1 (ok (by rw [key]; exact (k40 a2).trans (p1.trans kt.symm))) o3 s2 d2 p2 ((w8 a2 45 (by decide)).trans p3)
    ((w8 a2 44 (by decide)).trans (by rw [dat]; exact p4.trans code.2.2.symm)) ((w8 a1 108 (by decide)).trans s5)
    ((w8 a3 108 (by decide)).trans d5) (ok ((data1 a1).trans (s3'.trans (k8 a2).symm))) (ok ((data1 a1).trans (s3'.trans (d3.symm.trans (data1 a3).symm))))
    ((w32 a1 109 (by decide)).trans sp) ((w32 a3 109 (by decide)).trans dp) (ok ((kd a1 32 (by decide)).trans (s4.trans (k8 a4).symm)))
    (by rw [show memReadU32 u.mem (si.dataPtr + 72) = 0 from (w32 a1 72 (by decide)).trans sf]; rfl) m13
    (by unfold spansDisjoint; show (c.source + 88 + 64).toNat + _ ≤ (c.dest + 88 + 64).toNat ∨ (c.dest + 88 + 64).toNat + _ ≤ (c.source + 88 + 64).toNat; omega)
    (by show (c.source + 88 + 64).toNat + 8 ≤ _; omega) (by show (c.dest + 88 + 64).toNat + 8 ≤ _; omega)
    (by rw [dat, code.2.1]; show _ ≤ (memReadU64 u.mem (c.source + 88 + 64)).toNat; rw [b64 a1]; exact enough)
    (by rw [dat, code.2.1]; show (memReadU64 u.mem (c.dest + 88 + 64)).toNat + _ < _; rw [b64 a3]; exact fits)
  obtain ⟨done, new1, new3⟩ := whole
  -- lengths: the answer changes the two balances only
  generalize same : memWriteU64 (memWriteU64 u.mem (si.dataPtr + 64) _) (di.dataPtr + 64) _ = prop at done new1 new3
  have byte (x : UInt64) (f1 : x.toNat < (c.source + 88 + 64).toNat ∨ (c.source + 88 + 64).toNat + 8 ≤ x.toNat)
      (f2 : x.toNat < (c.dest + 88 + 64).toNat ∨ (c.dest + 88 + 64).toNat + 8 ≤ x.toNat) : prop x = u.mem x := by
    rw [← same, memWriteU64_outside _ _ _ _ (by show (c.dest + 88 + 64).toNat + 8 ≤ _; omega) (fun h => by
        have h1 : (c.dest + 88 + 64).toNat ≤ _ := h.1; have h2 : _ < (c.dest + 88 + 64).toNat + (8 : UInt64).toNat := h.2; omega),
      memWriteU64_outside _ _ _ _ (by show (c.source + 88 + 64).toNat + 8 ≤ _; omega) (fun h => by
        have h1 : (c.source + 88 + 64).toNat ≤ _ := h.1; have h2 : _ < (c.source + 88 + 64).toNat + (8 : UInt64).toNat := h.2; omega)]
  have still {p : UInt64} (l : p.toNat + 8 ≤ 2 ^ 64) (f1 : p.toNat + 8 ≤ (c.source + 88 + 64).toNat ∨ (c.source + 88 + 64).toNat + 8 ≤ p.toNat)
      (f2 : p.toNat + 8 ≤ (c.dest + 88 + 64).toNat ∨ (c.dest + 88 + 64).toNat + 8 ≤ p.toNat) : memReadU64 prop p = memReadU64 u.mem p := by
    refine readU64_eq_of_memEqRange (s1 := { u with mem := prop }) (s2 := u) l fun x hx => ?_
    have h1 := hx.1; have h2 := hx.2
    exact byte x (by omega) (by omega)
  have ends := wire.infosEnd
  have four' : (views c).length = 4 := rfl
  rw [four'] at ends
  have each : ∀ info ∈ inv.infos, info.dataLen = memReadU64 u.mem (info.lamportsPtr + 8) ∧ memReadU64 u.mem (info.infoPtr + 16) = info.dataLen ∧
      info.dataLen ≤ MAX_ACCOUNT_DATA_LEN ∧ memReadU64 prop (info.lamportsPtr + 8) = memReadU64 u.mem (info.lamportsPtr + 8) ∧
      memReadU64 prop (info.infoPtr + 16) = memReadU64 u.mem (info.infoPtr + 16) := by
    intro info m
    have m' := m
    rw [wire.infos] at m'
    obtain ⟨a, ma, e, l1, l2⟩ := CallRecord.info_of_mem _ _ wire.infosEnd m'
    rw [four'] at l2
    have ha := aA a ma
    have h1 := ha.1; have h2 := ha.2
    have e80 : info.lamportsPtr + 8 = a + 80 := by rw [e]; show a + 72 + 8 = a + 80; rw [UInt64.add_assoc]; rfl
    have e80' := at_ ha 80 (by decide)
    have n80 : (80 : UInt64).toNat = 80 := rfl
    have e16 : (info.infoPtr + 16).toNat = info.infoPtr.toNat + 16 := plus (by show _ + 16 < _; omega)
    have ln : info.dataLen = s.readU64 (a + 80) := by rw [e]; rfl
    have far {b : UInt64} (vb : b ∈ views c) (e : (b + 88 + 64).toNat = b.toNat + 88 + (64 : UInt64).toNat) :
        (a + 80).toNat + 8 ≤ (b + 88 + 64).toNat ∨ (b + 88 + 64).toNat + 8 ≤ (a + 80).toNat := by
      by_cases q : a = b
      · subst q; omega
      · have := gap a ma b vb q; omega
    refine ⟨by rw [e80, ln, w64 (by omega) (by omega)], CallAccepted.lens_at _ _ m, ?_, by rw [e80]; exact still (by omega) (far v1 q1) (far v3 q3),
      still (by omega) (by omega) (by omega)⟩
    rw [ln]
    simp only [views, List.mem_cons, List.not_mem_nil, or_false] at ma
    rcases ma with rfl | rfl | rfl | rfl
    · rw [s2]; decide
    · rw [p2]; decide
    · rw [d2]; decide
    · exact small
  have result := (answers _ _ callIs datLen ((congrArg u.mem dat).trans code.1)).trans done
  refine ⟨fun _ => ⟨prop, ?_, result, ?_, ?_⟩, fun y f => ?_, fun t fine => ?_⟩
  · refine List.all_eq_true.mpr fun info h => ?_
    obtain ⟨h1, h2, h3, h4, h5⟩ := each info (cpiActiveInfos_mem h)
    split
    · rfl
    · simp [cpiGrowthOk, h4, h5, ← h1, h2, h3]
  · dsimp only
    intro mode
    simp [cpiModeOf, linked] at mode
    cases mode
  · rw [cpiTotalDataIncrease_eq_zero_of_le _ _ _ _ (fun info h _ _ => by
      obtain ⟨-, h2, -, -, h5⟩ := each info (cpiActiveInfos_mem h)
      rw [h5, h2]; exact UInt64.le_refl _), UInt64.add_zero]
    exact ⟨UInt64.le_refl _, within⟩
  · obtain ⟨f1, f2⟩ := f
    exact (congrFun (congrArg Prod.snd result) y).trans (byte y (by omega) (by omega))
  · have h : u.cpiHandler = s.cpiHandler := wire.handler
    have e1 : si.dataLen.toNat = 165 := by rw [show si.dataLen = 165 from s2]; rfl
    have e3 : di.dataLen.toNat = 165 := by rw [show di.dataLen = 165 from d2]; rfl
    have p1 : si.dataPtr.toNat = c.source.toNat + 88 := at_ a1 88 (by decide)
    have p3 : di.dataPtr.toNat = c.dest.toNat + 88 := at_ a3 88 (by decide)
    have amt : memReadU64 u.mem (inv.dataPtr + 1) = c.amount := by rw [dat]; exact code.2.1
    have r : (u.cpiHandler u.mem (call.inv u)).2 = prop := by rw [h]; exact congrArg Prod.snd result
    have f1 : (call.inv u).infos.find? (fun j => memEq32 u.mem j.keyPtr si.keyPtr) = some si := by
      rw [show (call.inv u).infos = _ from infos]
      simp only [List.find?_cons, show si.keyPtr = c.source + 8 from rfl, mk]
    have f3 : (call.inv u).infos.find? (fun j => memEq32 u.mem j.keyPtr di.keyPtr) = some di := by
      rw [show (call.inv u).infos = _ from infos]
      simp only [List.find?_cons, show si.keyPtr = c.source + 8 from rfl, show mi.keyPtr = c.mint + 8 from rfl,
        show di.keyPtr = c.dest + 8 from rfl, mk, m13, m23]
    rw [amt] at new1 new3
    exact ⟨writes_back fine (by omega) w0 f1 o1 (by omega) (by omega) (by omega) (by rw [r]; exact new1.trans (congrArg (· - _) (b64 a1))),
      writes_back fine (by omega) w2 f3 o3 (by omega) (by omega) (by omega) (by rw [r]; exact new3.trans (congrArg (· + _) (b64 a3)))⟩

end
end PerpUpG0004.TokenTakes
