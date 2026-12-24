/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Creating a record account: the orders to the system program that a request gives.
-/
import PerpUpG0003.LpRunning

namespace PerpUpG0003.LpCreate

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0003.LpExits PerpUpG0003.Wrapper

/-! ### The three orders -/

/-- An order to the system program at `system`: these accounts, this length of data, and data of which `data` holds. -/
def SystemOrder (system : UInt64) (accounts : List Seat) (len : UInt64) (data : (UInt64 → UInt8) → UInt64 → Prop) : Calls :=
  fun m inv => inv.progKeyPtr = system + 8 ∧ inv.metasLen.toNat = accounts.length ∧
    decodeCpiMetas m inv.metasPtr accounts.length = accounts.map seen ∧ inv.dataLen = len ∧ data m inv.dataPtr

/-- `Transfer` (2): `amount` lamports from `payer`, which signs, to `target`. -/
def fundOrder (system payer target amount : UInt64) : Calls :=
  SystemOrder system [(payer, 1, 1), (target, 1, 0)] 12 (fun m d => memReadU32 m d = 2 ∧ memReadU64 m (d + 4) = amount)

/-- `Allocate` (8): `size` bytes for `target`. -/
def allocateOrder (system target size : UInt64) : Calls :=
  SystemOrder system [(target, 1, 1)] 12 (fun m d => memReadU32 m d = 8 ∧ memReadU64 m (d + 4) = size)

/-- `Assign` (1): `target` goes to the program with the id `owner`. -/
def assignOrder (system target : UInt64) (owner : Pubkey) : Calls :=
  SystemOrder system [(target, 1, 1)] 36 (fun m d => memReadU32 m d = 1 ∧
    (⟨memReadU64 m (d + 4), memReadU64 m (d + 12), memReadU64 m (d + 20), memReadU64 m (d + 28)⟩ : Pubkey) = owner)

/-! ### An account that a call is not handed -/

/-- ASSUMED RUNTIME RULE, proved below for the runtime's built-in programs (`leftAlone_builtin`). No passed call of `l`
    whose account infos all stand for accounts apart from the one at `x` changes a byte of that account, header and data.
    It is a hypothesis of the theorems that use it, never an axiom. -/
def LeftAlone (s : SvmState) (l : List Calls) (x : UInt64) : Prop :=
  ∀ c ∈ l, ∀ (m : UInt64 → UInt8) (inv : CpiInvocation), c m inv → Passed m inv (fun y => y ≠ x ∧ Aside y x) →
    ∀ a : UInt64, x.toNat ≤ a.toNat → a.toNat < x.toNat + 4192 → (s.cpiHandler m inv).2 a = m a

/-- **The built-in programs obey `LeftAlone`,** for every list of calls and every account. -/
theorem leftAlone_builtin {s : SvmState} (h : s.cpiHandler = defaultCpiHandler) (l : List Calls) {x : UInt64} (ax : Account x) :
    LeftAlone s l x := by
  intro c _ m inv _ passed a low high
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have x1 := ax.1
  rw [h]
  refine passed.builtin (by omega) fun y _ y2 p i _ _ _ => ?_
  have apart := p.2.resolve_left p.1
  exact ⟨by omega, fun _ => by omega⟩

/-- After steps with the calls `l`, which hand over the accounts `H`, every account apart from those that the calls leave
    alone has the bytes it had. -/
def Spares (s : SvmState) (H : List UInt64) (t : SvmState) (l : List Calls) : Prop :=
  ∀ x, Account x → LeftAlone s l x → (∀ y ∈ H, y ≠ x ∧ Aside y x) →
    ∀ a : UInt64, x.toNat ≤ a.toNat → a.toNat < x.toNat + 4192 → t.mem a = s.mem a

theorem Spares.mono {s t : SvmState} {H K : List UInt64} {l : List Calls} (a : Spares s H t l) (h : ∀ y ∈ H, y ∈ K) : Spares s K t l :=
  fun x ax alone apart => a x ax alone fun y m => apart y (h y m)

theorem Spares.trans {s t u : SvmState} {H : List UInt64} {k l : List Calls} (a : Spares s H t k) (h : t.cpiHandler = s.cpiHandler)
    (b : Spares t H u l) : Spares s H u (k ++ l) := by
  intro x ax alone apart y lo hi
  have second : LeftAlone t l x := fun c m i inv c' q z p r => by
    rw [h]; exact alone c (List.mem_append_right _ m) i inv c' q z p r
  exact (b x ax second apart y lo hi).trans (a x ax (fun c m => alone c (List.mem_append_left _ m)) apart y lo hi)

/-- **One order to the system program.** It goes out as it stands in the block, once. The accounts of another program and
    the keys of the named accounts are as before. -/
theorem system_sent {s u : SvmState} {b i d n len seeds q system : UInt64} {size : Nat} {l : List Seat} {data : (UInt64 → UInt8) → UInt64 → Prop}
    {key : Pubkey} {A W : UInt64 → Prop} (us : Uses size s u) (e : b.toNat + size = s.stackSp.toNat) (top : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (rows : Rows u (b + 40) (b + i) l) (hd : Head u b (system + 8) (b + 40) n (b + d) len) (hn : n.toNat = l.length) (dat : data u.mem (b + d))
    (room : i.toNat + 56 * l.length ≤ size) (high : ∀ a ∈ l, Account a.1) (sys : Account system)
    (other : readPubkey s (system + 8) ≠ key) (keys : AddressesKept s A)
    (wide : ∀ x, W x → ∀ a ∈ l, Aside a.1 x) (named : ∀ x, A x → Account x → ∀ a ∈ l, Aside a.1 x) :
    Runs [SystemOrder system l len data] (fun t => Ran size s t ∧ (t.cpiHandler = s.cpiHandler → Leaves s t key A W) ∧
        (t.cpiHandler = s.cpiHandler → Spares s (l.map Prod.fst) t [SystemOrder system l len data]))
      (sysInvokeSignedC b (b + i) n seeds q >>= fun rc => SolanaM.require (rc == 0) rc) u := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  obtain ⟨h1, h2, h3, h4, h5⟩ := hd
  have bi : (b + i).toNat = b.toNat + i.toNat := plus (by omega)
  have asked : SystemOrder system l len data u.mem (callOf u b (b + i) n seeds q) :=
    ⟨h1, (congrArg UInt64.toNat h3).trans hn, (congrArg (fun q => decodeCpiMetas u.mem q l.length) h2).trans (rows_metas _ rows),
      h5, (congrArg (data u.mem) h4).mpr dat⟩
  refine ⟨.call asked (fun rc t _ n => ⟨quiet _ _, rc, t, by rw [beq_false_of_ne n]; rfl⟩) fun _ _ _ _ => .quiet (quiet _ _), ?_⟩
  intro _ t run
  obtain ⟨rc, t', call, z0⟩ := bind_ok.mp run
  obtain ⟨z, rfl⟩ := require_ok.mp z0
  obtain ⟨-, sp⟩ := call_recorded call (eq_of_beq z)
  have listed : Listing (fun y => y ∈ l.map Prod.fst) (callOf u b (b + i) n seeds q) :=
    rows_listing rows hn (by omega) high
  have each (P : UInt64 → Prop) (h : ∀ a ∈ l, P a.1) (y : UInt64) (m : y ∈ l.map Prod.fst) : P y := by
    obtain ⟨a, ma, rfl⟩ := List.mem_map.mp m
    exact h a ma
  have spared (handler : t.cpiHandler = s.cpiHandler) : Spares s (l.map Prod.fst) t [SystemOrder system l len data] := by
    intro x ax alone apart a p q'
    have hu : u.cpiHandler = s.cpiHandler := (call_handler call).symm.trans handler
    have far := ax.1
    exact (call_same call (by rw [hu]; exact alone _ List.mem_cons_self _ _ asked (passed_run call listed apart) a p q')).trans (us.mem a (by omega))
  refine ⟨⟨fun x k lx => (call_keeps call lx fun info m => ?_).trans (us.mem x k), by rw [sp]; exact us.low, by rw [sp]; exact us.room⟩, fun handler => ?_, spared⟩
  · change info ∈ decodeCpiInfos u.mem (b + i) n.toNat at m
    rw [hn] at m
    obtain ⟨a, m1, m2, m3, m4⟩ := rows_infos _ rows (by omega) info m
    have up := high a m1
    have u1 := up.1; have u2 := up.2
    have e72 : (a.1 + 72).toNat = a.1.toNat + 72 := plus (by simp; omega)
    rw [m2]
    omega
  have hu : u.cpiHandler = s.cpiHandler := (call_handler call).symm.trans handler
  have s1 := sys.1; have s2 := sys.2
  have e8 : (system + 8).toNat = system.toNat + 8 := plus (by simp; omega)
  refine ⟨handler, fun x ax w sh own => ?_, fun x m ax => ?_⟩
  · have x1 := ax.1; have x2 := ax.2
    have e40 : (x + 40).toNat = x.toNat + 40 := plus (by simp; omega)
    have before : Kept x s u := ⟨fun a ha => us.mem a (by have := ha.1; omega), hu⟩
    refine before.trans (call_shields call (sh.of hu) ?_ ?_ (listed.mono (each _ (wide x w))))
    · exact (us.key (by omega) (by omega)).trans own
    · rw [show (callOf u b (b + i) n seeds q).progKeyPtr = system + 8 from h1, us.key (p := system + 8) (by omega) (by omega)]
      exact other
  · have x1 := ax.1; have x2 := ax.2
    have e : (x + 8).toNat = x.toNat + 8 := plus (by simp; omega)
    exact key_same (by omega) fun a la r => (call_same call ((keys.of hu) _ _ x m (by omega) (by omega)
      (passed_run call listed (each _ (named x m ax))) a (by omega) (by omega))).trans (us.mem a (by omega))

instance (d s : UInt64) : Silent (pubkeyCopy d s) := by silent [pubkeyCopy]

/-- Copying a key, the two places not overlapping. -/
theorem copy_ok {d src : UInt64} {x : Unit} {s t : SvmState} (h : pubkeyCopy d src s = .ok x t) (wd : d.toNat + 32 < 2 ^ 64)
    (ws : src.toNat + 32 < 2 ^ 64) (apart : src.toNat + 32 ≤ d.toNat ∨ d.toNat + 32 ≤ src.toNat) :
    readPubkey t d = readPubkey s src ∧ Wrote d.toNat 32 s t := by
  have at' (p o : UInt64) (l : o.toNat ≤ 24) (w : p.toNat + 32 < 2 ^ 64) : (p + o).toNat = p.toNat + o.toNat := plus (by omega)
  have d8 : (d + 8).toNat = d.toNat + 8 := at' d 8 (by decide) wd
  have d16 : (d + 16).toNat = d.toNat + 16 := at' d 16 (by decide) wd
  have d24 : (d + 24).toNat = d.toNat + 24 := at' d 24 (by decide) wd
  have s8 : (src + 8).toNat = src.toNat + 8 := at' src 8 (by decide) ws
  have s16 : (src + 16).toNat = src.toNat + 16 := at' src 16 (by decide) ws
  have s24 : (src + 24).toNat = src.toNat + 24 := at' src 24 (by decide) ws
  steps [pubkeyCopy] at h
  obtain ⟨_, _, ⟨rfl, rfl⟩, _, rfl, _, _, ⟨rfl, rfl⟩, _, rfl, _, _, ⟨rfl, rfl⟩, _, rfl, _, _, ⟨rfl, rfl⟩, rfl⟩ := h
  have x1 := wrote64 s (p := d) (v := s.readU64 src) (by omega)
  have r8 : (s.writeU64 d (s.readU64 src)).readU64 (src + 8) = s.readU64 (src + 8) := x1.r64 (by omega) (by omega)
  rw [r8]
  have x2 := wrote64 (s.writeU64 d (s.readU64 src)) (p := d + 8) (v := s.readU64 (src + 8)) (by omega)
  have r16 : ((s.writeU64 d (s.readU64 src)).writeU64 (d + 8) (s.readU64 (src + 8))).readU64 (src + 16) = s.readU64 (src + 16) :=
    (x2.r64 (by omega) (by omega)).trans (x1.r64 (by omega) (by omega))
  rw [r16]
  have x3 := wrote64 ((s.writeU64 d (s.readU64 src)).writeU64 (d + 8) (s.readU64 (src + 8))) (p := d + 16) (v := s.readU64 (src + 16)) (by omega)
  have r24 : (((s.writeU64 d (s.readU64 src)).writeU64 (d + 8) (s.readU64 (src + 8))).writeU64 (d + 16) (s.readU64 (src + 16))).readU64 (src + 24) =
      s.readU64 (src + 24) :=
    (x3.r64 (by omega) (by omega)).trans ((x2.r64 (by omega) (by omega)).trans (x1.r64 (by omega) (by omega)))
  rw [r24]
  have x4 := wrote64 (((s.writeU64 d (s.readU64 src)).writeU64 (d + 8) (s.readU64 (src + 8))).writeU64 (d + 16) (s.readU64 (src + 16)))
    (p := d + 24) (v := s.readU64 (src + 24)) (by omega)
  refine ⟨?_, (((x1.wide (Nat.le_refl _) (n := 32) (by omega)).also (x2.wide (by omega) (by omega))).also (x3.wide (by omega) (by omega))).also
    (x4.wide (by omega) (by omega))⟩
  simp only [readPubkey, Pubkey.mk.injEq]
  refine ⟨?_, ?_, ?_, SvmState.readU64_writeU64_same ..⟩
  · rw [x4.r64 (by omega) (by omega), x3.r64 (by omega) (by omega), x2.r64 (by omega) (by omega), SvmState.readU64_writeU64_same]
  · rw [x4.r64 (by omega) (by omega), x3.r64 (by omega) (by omega), SvmState.readU64_writeU64_same]
  · rw [x4.r64 (by omega) (by omega), SvmState.readU64_writeU64_same]

/-! ### The three calls of the library and the program -/

/-- The twelve bytes of a transfer or of an allocation: a number and a word. -/
theorem twelve {s : SvmState} {p p4 v : UInt64} {op : UInt32} (e : p4.toNat = p.toNat + 4) (w : p.toNat + 12 < 2 ^ 64) :
    ((s.writeU32 p op).writeU64 p4 v).readU32 p = op ∧ ((s.writeU32 p op).writeU64 p4 v).readU64 (p + 4) = v ∧
      Wrote p.toNat 12 s ((s.writeU32 p op).writeU64 p4 v) := by
  have q : p + 4 = p4 := UInt64.toNat_inj.mp (by rw [plus (by simp; omega), e]; rfl)
  have w1 := wrote32 s (p := p) (v := op) (by omega)
  have w2 := wrote64 (s.writeU32 p op) (p := p4) (v := v) (by omega)
  refine ⟨?_, by rw [q, SvmState.readU64_writeU64_same],
    (w1.wide (Nat.le_refl _) (by omega)).also (w2.wide (by omega) (by omega))⟩
  exact (read32_same (by omega) fun x a b => w2.mem x (by omega)).trans (readU32_writeU32_same ..)

theorem transfer_run {system payer target amount : UInt64} {s : SvmState} {key : Pubkey} {A W : UInt64 → Prop} (room : 200 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (sys : Account system) (a1 : Account payer) (a2 : Account target)
    (other : readPubkey s (system + 8) ≠ key) (keys : AddressesKept s A)
    (wide : ∀ x, W x → Aside payer x ∧ Aside target x) (named : ∀ x, A x → Account x → Aside payer x ∧ Aside target x) :
    Runs [fundOrder system payer target amount] (fun t => Ran 200 s t ∧ (t.cpiHandler = s.cpiHandler → Leaves s t key A W) ∧
        (t.cpiHandler = s.cpiHandler → Spares s [payer, target] t [fundOrder system payer target amount]))
      (systemTransfer system payer target amount) s := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  unfold systemTransfer
  refine .next fun b s0 al => ?_
  obtain ⟨e, sp, us⟩ := alloc_ok al (by decide) (by simp; omega)
  have n : (200 : UInt64).toNat = 200 := rfl
  have ad (o : UInt64) (l : o.toNat ≤ 199) : (b + o).toNat = b.toNat + o.toNat := plus (by omega)
  have b184 : (b + 184).toNat = b.toNat + 184 := ad 184 (by decide)
  have b188 : (b + 188).toNat = b.toNat + 188 := ad 188 (by decide)
  have q4 : b + 184 + 4 = b + 188 := by rw [UInt64.add_assoc]; rfl
  have q16 : b + 40 + 16 = b + 56 := by rw [UInt64.add_assoc]; rfl
  refine .next fun _ s1 d1 => .next fun _ s2 d2 => ?_
  obtain rfl := store32_ok.mp d1
  obtain rfl := store64_ok.mp d2
  rw [UInt64.add_zero, q4, q16]
  obtain ⟨r32, r64, wd⟩ := twelve (s := s0) (p := b + 184) (p4 := b + 188) (v := amount) (op := 2) (by omega) (by omega)
  generalize (s0.writeU32 (b + 184) 2).writeU64 (b + 188) amount = v at r32 r64 wd ⊢
  refine .next fun _ s3 m1 => .next fun _ s4 m2 => .next fun _ s5 i1 => .next fun _ s6 i2 => .next fun _ u hd => ?_
  have f0 : Filled v v b 72 184 [] := Filled.start
  have q72 : b + 72 + 56 = b + 128 := by rw [UInt64.add_assoc]; rfl
  rw [q72] at i2
  have f2 : Filled v s6 b 72 184 [(payer, 1, 1), (target, 1, 0)] := by
    have eb : (b + 40).toNat = b.toNat + 40 := ad 40 (by decide)
    have k1 := entry_ok m1 (by omega)
    have eb2 : (b + 56).toNat = b.toNat + 56 := ad 56 (by decide)
    have eb3 : (b + 72).toNat = b.toNat + 72 := ad 72 (by decide)
    have eb4 : (b + 128).toNat = b.toNat + 128 := ad 128 (by decide)
    have k2 := entry_ok m2 (by omega)
    have k3 := info_ok i1 (by omega)
    have k4 := info_ok i2 (by omega)
    have t2 := k2.2.touched; have t3 := k3.2.touched; have t4 := k4.2.touched
    have eb8 : (b + 72 + 8).toNat = b.toNat + 80 := by rw [show b + 72 + 8 = b + 80 from by rw [UInt64.add_assoc]; rfl]; exact ad 80 (by decide)
    refine ⟨⟨⟨((k1.1.keep t2 (by omega) (fun x h => by omega)).keep t3 (by omega) (fun x h => by omega)).keep t4 (by omega) (fun x h => by omega),
        t4.word k3.1 (by omega) (fun x h => by omega)⟩, ⟨?_, ?_⟩, trivial⟩, ?_⟩
    · rw [q16]; exact (k2.1.keep t3 (by omega) (fun x h => by omega)).keep t4 (by omega) (fun x h => by omega)
    · rw [q72]; exact k4.1
    · have all := ((k1.2.touched.trans t2).trans t3).trans t4
      exact ⟨fun x h => all.mem x (by omega), all.sp, all.calls⟩
  obtain ⟨head, w5⟩ := head_ok hd (by omega)
  have t5 := w5.touched
  have all := f2.only.trans t5
  have use : Uses 200 s u := by
    have j := wd.touched.trans all
    exact ⟨fun x k => (j.mem x (by omega)).trans (us.mem x k), by rw [j.sp]; exact us.low, by rw [j.sp]; exact us.room, j.calls.trans us.calls⟩
  have dat : memReadU32 u.mem (b + 184) = 2 ∧ memReadU64 u.mem (b + 184 + 4) = amount := by
    refine ⟨?_, ?_⟩
    · show u.readU32 (b + 184) = 2
      exact (read32_same (by omega) fun x l h => all.mem x (by omega)).trans r32
    · show u.readU64 (b + 184 + 4) = amount
      have e188 : (b + 184 + 4).toNat = b.toNat + 188 := by rw [q4]; exact b188
      exact all.word r64 (by omega) (fun x h => by omega)
  exact system_sent (b := b) (i := 72) (d := 184) use e top
    (rows_keep t5 _ f2.rows (by have := ad 40 (by decide); have : (40 : UInt64).toNat = 40 := rfl; simp; omega)
      (by have := ad 72 (by decide); have : (72 : UInt64).toNat = 72 := rfl; simp; omega)
      (fun x h => by have := ad 40 (by decide); have : (40 : UInt64).toNat = 40 := rfl; simp; omega)
      (fun x h => by have := ad 72 (by decide); have : (72 : UInt64).toNat = 72 := rfl; simp; omega))
    head rfl dat (by simp) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨a1, a2⟩) sys other keys
    (fun x w => by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact wide x w)
    (fun x m ax => by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact named x m ax)

/-- The one account of an allocation or an assignment, noted. -/
theorem one_seat {b target : UInt64} {o p : Unit} {s v w : SvmState} {m : Nat} (h1 : writeMeta (b + 40) target 1 1 s = .ok o v)
    (h2 : writeAccountInfo (b + 56) target v = .ok p w) (hm : 112 ≤ m) (z : b.toNat + m < 2 ^ 64) : Filled s w b 56 m [(target, 1, 1)] := by
  have e40 : (b + 40).toNat = b.toNat + 40 := plus (n := 40) (by simp; omega)
  have e56 : (b + 56).toNat = b.toNat + 56 := plus (n := 56) (by simp; omega)
  have e64 : (b + 56 + 8).toNat = b.toNat + 64 := by
    rw [show b + 56 + 8 = b + 64 from by rw [UInt64.add_assoc]; rfl]; exact plus (n := 64) (by simp; omega)
  have k1 := entry_ok h1 (by omega)
  have k2 := info_ok h2 (by omega)
  have t2 := k2.2.touched
  have all := k1.2.touched.trans t2
  exact ⟨⟨⟨k1.1.keep t2 (by omega) (fun x h => by omega), k2.1⟩, trivial⟩, fun x h => all.mem x (by omega), all.sp, all.calls⟩

theorem allocate_run {system target size seeds : UInt64} {s : SvmState} {key : Pubkey} {A W : UInt64 → Prop} (room : 128 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (sys : Account system) (a1 : Account target)
    (other : readPubkey s (system + 8) ≠ key) (keys : AddressesKept s A)
    (wide : ∀ x, W x → Aside target x) (named : ∀ x, A x → Account x → Aside target x) :
    Runs [allocateOrder system target size] (fun t => Ran 128 s t ∧ (t.cpiHandler = s.cpiHandler → Leaves s t key A W) ∧
        (t.cpiHandler = s.cpiHandler → Spares s [target] t [allocateOrder system target size]))
      (allocateSigned system target size seeds) s := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  unfold allocateSigned
  refine .next fun b s0 al => .next fun _ s1 m1 => .next fun _ s2 i1 => .next fun _ s3 d1 => .next fun _ s4 d2 => .next fun _ u hd => ?_
  obtain ⟨e, sp, us⟩ := alloc_ok al (by decide) (by simp; omega)
  have n : (128 : UInt64).toNat = 128 := rfl
  have ad (o : UInt64) (l : o.toNat ≤ 127) : (b + o).toNat = b.toNat + o.toNat := plus (by omega)
  have b112 : (b + 112).toNat = b.toNat + 112 := ad 112 (by decide)
  have b116 : (b + 116).toNat = b.toNat + 116 := ad 116 (by decide)
  have q4 : b + 112 + 4 = b + 116 := by rw [UInt64.add_assoc]; rfl
  have f1 := one_seat (m := 112) m1 i1 (Nat.le_refl _) (by omega)
  obtain rfl := store32_ok.mp d1
  obtain rfl := store64_ok.mp d2
  obtain ⟨r32, r64, wd⟩ := twelve (s := s2) (p := b + 112) (p4 := b + 116) (v := size) (op := 8) (by omega) (by omega)
  generalize (s2.writeU32 (b + 112) 8).writeU64 (b + 116) size = v at r32 r64 wd hd
  obtain ⟨head, w5⟩ := head_ok hd (by omega)
  have t5 := w5.touched
  have t4 := wd.touched
  have after := t4.trans t5
  have use : Uses 128 s u := by
    have j := f1.only.trans after
    exact ⟨fun x k => (j.mem x (by omega)).trans (us.mem x k), by rw [j.sp]; exact us.low, by rw [j.sp]; exact us.room, j.calls.trans us.calls⟩
  have dat : memReadU32 u.mem (b + 112) = 8 ∧ memReadU64 u.mem (b + 112 + 4) = size := by
    refine ⟨?_, ?_⟩
    · show u.readU32 (b + 112) = 8
      exact (read32_same (by omega) fun x l h => t5.mem x (by omega)).trans r32
    · show u.readU64 (b + 112 + 4) = size
      have e116 : (b + 112 + 4).toNat = b.toNat + 116 := by rw [q4]; exact b116
      exact t5.word r64 (by omega) (fun x h => by omega)
  have e40 := ad 40 (by decide); have e56 := ad 56 (by decide)
  have n40 : (40 : UInt64).toNat = 40 := rfl
  have n56 : (56 : UInt64).toNat = 56 := rfl
  exact system_sent (b := b) (i := 56) (d := 112) use e top
    (rows_keep after _ f1.rows (by simp; omega) (by simp; omega) (fun x h => by simp; omega) (fun x h => by simp; omega))
    head rfl dat (by simp) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]; exact a1) sys other keys
    (fun x w => by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact wide x w)
    (fun x m ax => by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact named x m ax)

theorem assign_run {system target owner seeds : UInt64} {s : SvmState} {key : Pubkey} {A W : UInt64 → Prop} (room : 152 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (sys : Account system) (a1 : Account target) (own : Account (owner - 8))
    (other : readPubkey s (system + 8) ≠ key) (keys : AddressesKept s A)
    (wide : ∀ x, W x → Aside target x) (named : ∀ x, A x → Account x → Aside target x) :
    Runs [assignOrder system target (readPubkey s owner)] (fun t => Ran 152 s t ∧ (t.cpiHandler = s.cpiHandler → Leaves s t key A W) ∧
        (t.cpiHandler = s.cpiHandler → Spares s [target] t [assignOrder system target (readPubkey s owner)]))
      (assignSigned system target owner seeds) s := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have o1 := own.1; have o2 := own.2
  have ow : owner.toNat = (owner - 8).toNat + 8 := by
    have h : (owner - 8 + 8).toNat = (owner - 8).toNat + 8 := plus (by simp; omega)
    rwa [UInt64.sub_add_cancel] at h
  unfold assignSigned
  refine .next fun b s0 al => .next fun _ s1 m1 => .next fun _ s2 i1 => .next fun _ s3 d1 => .next fun _ s4 d2 => .next fun _ u hd => ?_
  obtain ⟨e, sp, us⟩ := alloc_ok al (by decide) (by simp; omega)
  have n : (152 : UInt64).toNat = 152 := rfl
  have ad (o : UInt64) (l : o.toNat ≤ 151) : (b + o).toNat = b.toNat + o.toNat := plus (by omega)
  have b112 : (b + 112).toNat = b.toNat + 112 := ad 112 (by decide)
  have b116 : (b + 116).toNat = b.toNat + 116 := ad 116 (by decide)
  have b124 : (b + 116 + 8).toNat = b.toNat + 124 := by
    rw [show b + 116 + 8 = b + 124 from by rw [UInt64.add_assoc]; rfl]; exact ad 124 (by decide)
  have b132 : (b + 116 + 16).toNat = b.toNat + 132 := by
    rw [show b + 116 + 16 = b + 132 from by rw [UInt64.add_assoc]; rfl]; exact ad 132 (by decide)
  have b140 : (b + 116 + 24).toNat = b.toNat + 140 := by
    rw [show b + 116 + 24 = b + 140 from by rw [UInt64.add_assoc]; rfl]; exact ad 140 (by decide)
  have f1 := one_seat (m := 112) m1 i1 (Nat.le_refl _) (by omega)
  obtain rfl := store32_ok.mp d1
  try rw [UInt64.add_zero] at d2
  try rw [UInt64.add_zero] at hd
  have w1 := wrote32 s2 (p := b + 112) (v := 1) (by omega)
  have before : Touched (fun x => b.toNat + 40 ≤ x ∧ x < b.toNat + 116) s0 (s2.writeU32 (b + 112) 1) := by
    have j := f1.only.trans w1.touched
    exact ⟨fun x h => j.mem x (by omega), j.sp, j.calls⟩
  obtain ⟨copied, wc⟩ := copy_ok d2 (by omega) (by omega) (by omega)
  have source (o : UInt64) (l : o.toNat ≤ 24) : (s2.writeU32 (b + 112) 1).readU64 (owner + o) = s.readU64 (owner + o) := by
    have eo : (owner + o).toNat = owner.toNat + o.toNat := plus (by omega)
    refine (read64_same (by omega) fun x h k => ?_).trans (us.r64 (by omega) (by omega))
    exact before.mem x (by omega)
  have same : readPubkey (s2.writeU32 (b + 112) 1) owner = readPubkey s owner := by
    have c0 := source 0 (by decide)
    rw [UInt64.add_zero] at c0
    simp only [readPubkey, Pubkey.mk.injEq]
    exact ⟨c0, source 8 (by decide), source 16 (by decide), source 24 (by decide)⟩
  rw [same] at copied
  simp only [readPubkey, Pubkey.mk.injEq] at copied
  obtain ⟨k0, k8, k16, k24⟩ := copied
  rw [b116] at wc
  obtain ⟨head, w5⟩ := head_ok hd (by omega)
  have t5 := w5.touched
  have t4 := wc.touched
  have after := (w1.touched.trans t4).trans t5
  have use : Uses 152 s u := by
    have j := f1.only.trans after
    exact ⟨fun x k => (j.mem x (by omega)).trans (us.mem x k), by rw [j.sp]; exact us.low, by rw [j.sp]; exact us.room, j.calls.trans us.calls⟩
  have q4 : b + 112 + 4 = b + 116 := by rw [UInt64.add_assoc]; rfl
  have q12 : b + 112 + 12 = b + 116 + 8 := by rw [UInt64.add_assoc, UInt64.add_assoc]; rfl
  have q20 : b + 112 + 20 = b + 116 + 16 := by rw [UInt64.add_assoc, UInt64.add_assoc]; rfl
  have q28 : b + 112 + 28 = b + 116 + 24 := by rw [UInt64.add_assoc, UInt64.add_assoc]; rfl
  have dat : memReadU32 u.mem (b + 112) = 1 ∧ (⟨memReadU64 u.mem (b + 112 + 4), memReadU64 u.mem (b + 112 + 12),
      memReadU64 u.mem (b + 112 + 20), memReadU64 u.mem (b + 112 + 28)⟩ : Pubkey) = readPubkey s owner := by
    refine ⟨?_, ?_⟩
    · show u.readU32 (b + 112) = 1
      exact (read32_same (by omega) fun x l h => (t4.trans t5).mem x (by omega)).trans (readU32_writeU32_same ..)
    · show (⟨u.readU64 (b + 112 + 4), u.readU64 (b + 112 + 12), u.readU64 (b + 112 + 20), u.readU64 (b + 112 + 28)⟩ : Pubkey) = _
      rw [q4, q12, q20, q28, t5.word k0 (by omega) (fun x h => by omega), t5.word k8 (by omega) (fun x h => by omega),
        t5.word k16 (by omega) (fun x h => by omega), t5.word k24 (by omega) (fun x h => by omega)]
      rfl
  have e40 := ad 40 (by decide); have e56 := ad 56 (by decide)
  have n40 : (40 : UInt64).toNat = 40 := rfl
  have n56 : (56 : UInt64).toNat = 56 := rfl
  exact system_sent (b := b) (i := 56) (d := 112) use e top
    (rows_keep after _ f1.rows (by simp; omega) (by simp; omega) (fun x h => by simp; omega) (fun x h => by simp; omega))
    head rfl dat (by simp) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]; exact a1) sys other keys
    (fun x w => by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact wide x w)
    (fun x m ax => by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact named x m ax)

/-! ### A record account -/

/-- The transfer that funding an address takes, when it holds `held` lamports: none if that is already `fund`. -/
def funding (system payer target held fund : UInt64) : List Calls :=
  if held < fund then [fundOrder system payer target (fund - held)] else []

/-- The orders that create a record account at `target` for the program with the id `owner`. -/
def creation (system payer target held fund size : UInt64) (owner : Pubkey) : List Calls :=
  funding system payer target held fund ++ [allocateOrder system target size, assignOrder system target owner]

/-- **Creating a record account.** At most one transfer of the lamports that are missing, then the allocation, then the
    assignment to the program whose id stands at `program`, and no other call. -/
theorem create_runs {payer system target program fund size seeds : UInt64} {s : SvmState} {key : Pubkey} {A W : UInt64 → Prop}
    (room : 480 ≤ s.stackSp.toNat) (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (sys : Account system) (a1 : Account payer) (a2 : Account target)
    (own : Account (program - 8)) (other : readPubkey s (system + 8) ≠ key) (keys : AddressesKept s A) (asys : A system) (aown : A (program - 8))
    (wide : ∀ x, W x → Aside payer x ∧ Aside target x) (named : ∀ x, A x → Account x → Aside payer x ∧ Aside target x) :
    Runs (creation system payer target (s.readU64 (target + 72)) fund size (readPubkey s program))
      (fun t => Ran 480 s t ∧ Leaves s t key A W ∧
        Spares s [payer, target] t (creation system payer target (s.readU64 (target + 72)) fund size (readPubkey s program)))
      (createRecord payer system target program fund size seeds) s := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have funded : Runs (funding system payer target (s.readU64 (target + 72)) fund)
      (fun t => Ran 200 s t ∧ Leaves s t key A W ∧ Spares s [payer, target] t (funding system payer target (s.readU64 (target + 72)) fund))
      (fundAddress payer target system fund) s := by
    unfold fundAddress
    refine .next fun held s0 h => ?_
    have h' : rawLoadU64 (target + 72) s = .ok held s0 := h
    obtain ⟨rfl, q⟩ := raw64_ok.mp h'
    subst s0
    unfold funding
    by_cases c : s.readU64 (target + 72) < fund
    · rw [ite_eq_left c, ite_eq_left c]
      have k := transfer_run (amount := fund - s.readU64 (target + 72)) (W := W) (by omega) top sys a1 a2 other keys wide named
      exact ⟨k.1, fun a t r => ⟨(k.2 a t r).1, (k.2 a t r).2.1 (k.1.handler r), (k.2 a t r).2.2 (k.1.handler r)⟩⟩
    · rw [ite_eq_right c, ite_eq_right c]
      exact .done fun _ t e => by
        obtain ⟨-, rfl⟩ := pure_ok.mp e
        exact ⟨⟨fun _ _ _ => rfl, Nat.le_refl _, Nat.le_add_right _ _⟩, ⟨rfl, fun x _ _ _ _ => ⟨fun _ _ => rfl, rfl⟩, fun _ _ _ => rfl⟩,
          fun _ _ _ _ _ _ _ => rfl⟩
  have sysKey {t : SvmState} (l : Leaves s t key A W) : readPubkey t (system + 8) ≠ key := by
    rw [l.named system asys sys]; exact other
  unfold createRecord creation
  refine ⟨funded.1.append fun x t e => ?_, ?_⟩
  · obtain ⟨r1, l1, -⟩ := funded.2 x t e
    have q1 := r1.room; have q2 := r1.low
    have first := allocate_run (size := size) (seeds := seeds) (W := W) (s := t) (by omega) (by omega) sys a2 (sysKey l1) (keys.of l1.handler)
      (fun x w => (wide x w).2) (fun x m ax => (named x m ax).2)
    refine first.1.append (l := [assignOrder system target (readPubkey s program)]) fun y u e' => ?_
    obtain ⟨r2, l2', -⟩ := first.2 y u e'
    have l2 := l1.trans (l2' (first.1.handler e'))
    have q3 := r2.room; have q4 := r2.low
    have second := assign_run (owner := program) (seeds := seeds) (W := W) (s := u) (by omega) (by omega) sys a2 own (sysKey l2) (keys.of l2.handler)
      (fun x w => (wide x w).2) (fun x m ax => (named x m ax).2)
    have id : readPubkey u program = readPubkey s program := by
      have h := l2.named (program - 8) aown own
      rwa [UInt64.sub_add_cancel] at h
    rw [id] at second
    exact second.1
  · intro a v run
    obtain ⟨x, t, e1, rest⟩ := bind_ok.mp run
    obtain ⟨y, u, e2, e3⟩ := bind_ok.mp rest
    obtain ⟨r1, l1, k1⟩ := funded.2 x t e1
    have q1 := r1.room; have q2 := r1.low
    have first := allocate_run (size := size) (seeds := seeds) (W := W) (s := t) (by omega) (by omega) sys a2 (sysKey l1) (keys.of l1.handler)
      (fun x w => (wide x w).2) (fun x m ax => (named x m ax).2)
    obtain ⟨r2, l2', k2'⟩ := first.2 y u e2
    have l2 := l1.trans (l2' (first.1.handler e2))
    have q3 := r2.room; have q4 := r2.low
    have second := assign_run (owner := program) (seeds := seeds) (W := W) (s := u) (by omega) (by omega) sys a2 own (sysKey l2) (keys.of l2.handler)
      (fun x w => (wide x w).2) (fun x m ax => (named x m ax).2)
    obtain ⟨r3, l3', k3'⟩ := second.2 a v e3
    have all := (r1.trans r2).trans r3
    have one : ∀ y ∈ [target], y ∈ [payer, target] := by simp
    have spared := (k1.trans l1.handler ((k2' (first.1.handler e2)).mono one)).trans l2.handler ((k3' (second.1.handler e3)).mono one)
    have id : readPubkey u program = readPubkey s program := by
      have h := l2.named (program - 8) aown own
      rwa [UInt64.sub_add_cancel] at h
    rw [id, List.append_assoc] at spared
    exact ⟨⟨all.mem, all.low, by have := all.room; omega⟩, l2.trans (l3' (second.1.handler e3)), spared⟩

end PerpUpG0003.LpCreate
