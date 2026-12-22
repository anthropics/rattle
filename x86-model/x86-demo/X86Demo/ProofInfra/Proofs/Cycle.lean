








































                                  systemFlags.rf := false })
        Nat.mod_eq_of_lt (show r.rip.toNat + 1 < 2 ^ 64 by omega)
        ⟨fun j b is => ?_⟩ new ?_
      (low : r.rip.toNat + bytes.length ≤ 2 ^ 47)
      env { r with rip := r.rip + Bits.ofNat 64 n } =
      have next : (r.rip + 1#64).toNat = r.rip.toNat + 1 :=
      obtain ⟨a, found, rfl, allowed⟩ := code.byte 0 b rfl
      Q (some (x.mem.get a, block)) { r with rip := r.rip + 1#64 } x) :
      r.systemFlags.tf = false ∧ Q r y) :
      refine .bind (.nextByte o saved (by omega) found allowed restarts old fun _ new => ?_)
      refine ih parsed (by simpa using within) (o.setRip _) (next ▸ by omega)
      rw [List.length_cons] at low k
      rw [X86.Decode.fetch]
      Segmentation.lastByte, ok]
      wrap64, Segmentation.longModeBase, Segmentation.checked, Segmentation.canonicalRange,
      · exact next ▸ Nat.add_right_comm .. ▸ code.byte (j + 1) b is
      · rwa [Bits.ofNat, Nat.add_comm, BitVec.ofNat_add, ← BitVec.add_assoc] at k
    (after : r.systemFlags.tf = false) : singleStep i start env r = .ret ((), r) := by
    (beq_iff_eq.2 same) (t := some _)] at next
    (code : PointsTo s.space s.footprint x.mem .execute r.rip.toNat bytes)
    (code : PointsTo s.space s.footprint x.mem .execute r.rip.toNat bytes) (restarts : s.Restarts x)
    (code : s.footprint.code a) (restarts : s.Restarts x) (old : s.Fetched x held)
    (decodes : Decodes s.env.cpu bytes i) (restarts : s.Restarts x)
    (first : a.msb = false) (last : (a + Bits.ofNat 64 (size - 1)).msb = false) :
    (first : m env r = .ret (a, r')) (rest : g a env r' = t) : (m >>= g) env r = t :=
    (found : s.space.lookup kind la.toNat = some a) (restarts : s.Restarts x) (k : Q a x) :
    (k : Q (some i) { r with rip := r.rip + Bits.ofNat 64 bytes.length } x) :
    (k : s.Runs i.dispatch { r with user := fetched r.user bytes.length } x fun _ r y =>
    (k : ∀ block, s.Fetched x block →
    (low : r.rip.toNat < 2 ^ 47) (found : s.space.lookup .execute r.rip.toNat = some a)
    (Nat.shiftRight_eq_zero _ _ (Nat.lt_of_lt_of_le low (Nat.pow_le_pow_right (by omega) le)))
    (o : Ordinary s.config r) (saved : Plain x.saved.user)
    (o : Ordinary s.config r) (saved : x.saved = r) (low : r.rip.toNat + bytes.length ≤ 2 ^ 47)
    (old : s.Fetched x held)
    (within : allows (seen ++ bytes) (some i) = true)
    (within : subset r bytes (some i) = true) (start : s.env.start = r)
    .b64 := by simp [Regs.addressWidth, o.long]
    .ret ((), { r with user := User.fetched r.user n }) := by
    .ret (0#4, r) := by
    cases kind <;> simp_all [AddressSpace.lookup, Mapping.allows, Access.isShadow]
    cases p <;> cases parsed
    cases p with
    checkLass seg a size kind env r = .ret ((), r) := by
    dialectOf r env r = .ret (⟨env.cpu, .long64, r.cr4.osxsave && r.xcr0.apx, false⟩, r) := by
    exact .done rfl (by simpa using k)
    exact k
    exact Wp.mono k fun _ _ ok => .done (singleStep_off i o.user.noStep ok.1) ok.2
    fun _ beyond => nomatch found.symm.trans beyond.refused⟩
    linearAddress .cs a 1 .execute env r = .ret (a, r) := by
    List.forall_mem_cons.2 ⟨⟨List.forall_mem_singleton.2 ⟨_, found⟩, code, rfl⟩, old⟩
    List.forall_mem_map.2 fun y m => ⟨(new y m).1, (new y m).2.1⟩
    List.map_map.trans (List.map_congr_left fun y m => (old y m).2.2)
    modifyRegs (fun r => { r with rip := r.addressWidth.wrap r.rip, interruptShadow := .none
    o.breakpoints (w := .code) nofun, none, o.dropUndefined, BitVec.zero_and]
    o.breakpoints (w := .memory) nofun, o.breakpoints (w := .port) nofun]
    o.system.noBreakpoints, o.unwatched on, Bits.zext]
    refine .bind (.done rfl (.bind (.done o.beforeFetch (.bind (.done o.dialect (.bind ?_))))))
    refine .done (o.afterFetch _) (.bind ?_)
    refine .fetch (decodes _) within o (saved ▸ o.user) low code restarts nofun (.bind ?_)
    rw [Runs, (o.fetched _).watching, Ordinary.run (start ▸ o)]
    rw [X86.Decode.fetch, show allows seen _ = true by simpa using within]
    s.Runs (X86.Decode.fetch allows seen held p) r x Q := by
    s.Runs (X86.Decode.nextByte held) r x Q := by
    s.Wp ((cycleWithin subset).run s.env.cpu r) x Q := by
    s.Wp (Physical.translate la ⟨kind, .user, .b64⟩) x Q := by
    Sem.breakpoints w env r = .ret ([], r) := by
    Sem.programAccess kind env r = .ret (⟨kind, .user, .b64⟩, r) := by
    simp [Dr7.kind, o.system.noBreakpoints, Bits.lane, Bits.slice, Bits.zext]
    simp [Regs.awaitsEndbranch, o.enforcement, CetControl.ofBits, Bits.bit]
    simp [Segmentation.lassViolation, Segmentation.wrongHalf, Access.isUser, first, last]
    simp [Segmentation.linear, o.mode, Segmentation.flat, Segmentation.start, o.long, o.width,
    simp [virtualInterruptDue, extensions, o.long]
    split
    split <;> omega
    | _ => cases parsed
    | next =>
    · exact old
    · nofun
  (congrArg (Prog.bind · _) first).trans rest
  cases b
  exact bind_done (o.programAccess kind) (when_false near)
  exact bind_done (when_false pending) o.codeBreakpoint
  exact bind_done rfl (bind_done (when_done (m := checkEndbranch) (when_false landed)) rfl)
  exact congrArg (fun x => (x != 0#4 || false || false) && true) BitVec.zero_and
  exact Wp.bind whole
  generalize (if Physical.aligned a 8 then [] else held) = block at old ⊢
  have all : ∀ b ∈ Bytes.loc ((a, _) :: block), s.space.Permits .execute [b] ∧ s.footprint.code b :=
  have extensions := o.system.noExtensions
  have found : Segmentation.linear r .cs a 1 .execute = .ret a := by
  have landed : env.start.awaitsEndbranch = false := by
  have long := o.system.longMode
  have near : Segmentation.lassViolation r ⟨kind, .user, .b64⟩ a size = false := by
  have new : s.Fetched x ((a, x.mem.get a) :: block) :=
  have next := k _ new
  have none l : hitsAt [] l = 0#4 := rfl
  have off i : r.debug.dr7.kind i = .off := by
  have old : s.Fetched x (if Physical.aligned a 8 then [] else held) := by
  have pending : r.trapPending = false := by rw [Regs.trapPending, o.hidden]; rfl
  have same : (Bytes.loc block).map x.mem.get = block.map (·.2) :=
  have shadow : (r.interruptShadow == .movSs) = false := by rw [o.hidden]; rfl
  have shadow : Access.isShadow ⟨kind, .user, .b64⟩ = false := by
  have shifted k (le : 47 ≤ k) : a >>> k = 0#64 := BitVec.eq_of_toNat_eq
  have tags := o.system.noPointerMasking
  have virtual : virtualInterruptDue r = false := by
  have whole : s.Runs (cycleWithin subset) r x fun _ => Q := by
  induction bytes generalizing p r seen held with
  Nat.testBit_lt_two_pow (Nat.lt_trans low (by omega))
  refine .bind (.done rfl (.bind (.bind (.done (o.linearCode (canonical_low low)) (.bind ?_)))))
  refine .done (o.checkSeparation _ _ (msb_low low) (by simpa using msb_low low)) (.bind ?_)
  refine .done (o.programAccess _) (.lift (.translate saved low found restarts ?_))
  refine bind_done (a := ()) (when_false (by rw [virtual]; rfl)) (bind_done rfl ?_)
  refine bind_done rfl (when_false ?_)
  refine bind_done rfl ?_
  refine ⟨?_, ?_, fun cause => restarts la _ cause (by rw [found]; rfl),
  refine ⟨fun b m => (all b m).1 b (.head _), fun b m => (all b m).2, ?_⟩
  rfl
  rfl
  rfl
  rfl
  rfl
  rfl
  rfl
  rfl
  rfl
  rw [found]
  rw [o.inUser, o.width]
  rw [o.unwatched (w := .code) nofun, o.unwatched (w := .port) nofun, ite_self, BitVec.zero_and]
  rw [Physical.translate, wrap64]
  rw [Regs.trapDue, o.hidden]
  rw [Segmentation.canonical, canonicalAt, shifted]
  rw [shadow]
  rw [show InterruptShadow.none = r.interruptShadow by rw [o.hidden]; rfl]
  rwa [← if_pos (c := ((Bytes.loc block).map x.mem.get == block.map (·.2)) = true) (e := none)
  show Prog.bind (Prog.bind (Segmentation.linear r .cs a 1 .execute) _) _ = _
  show Prog.ret (Access.mk _ (if r.inUserMode then _ else _) r.addressWidth, r) = _
  simp [Debug.watching, off, Ne.symm on]
  simp [Regs.cetControl, o.inUser, o.system.noCet]
  simp [Regs.inUserMode, o.system.ring3]
  simp [X86.Sem.breakpoints, comparedSlots, showsIf, quirkIf, bind, pure, regs, cpu, Prog.bind,
  simp only [Bool.and_eq_true] at long
  simp only [Bool.or_eq_false_iff] at extensions
  simp only [Bool.or_eq_false_iff] at tags
  simp only [dialectOf, tags.2, Bool.false_and, o.mode]
  simp only [modifyRegs, (o.setRip _).width, wrap64]
  simp only [Regs.mode, o.system.cr0, o.user.code, long.1.1.2, Bool.not_true, Bool.and_false]
  simp only [singleStep, Instr.stepTrap, bind, regs, Prog.bind, before, after]
  simp only [watchingAccesses, activeBreakpoints, bind, regs, Prog.bind, pure,
  simp only [X86.Sem.codeBreakpoint, codeHits, bind, regs, Prog.bind,
  subst start
  | cons b rest ih =>
  | nil =>
  · exact quiet
  · rfl
  · rfl
  · rw [AddressSpace.translate, found]
  · simp [Req.Modelled, shadow, saved.keys, canonical_low low, Access.isUser]
  · unfold Cr4.linearBits
  ∀ y ∈ held, s.space.Permits .execute [y.1] ∧ s.footprint.code y.1 ∧ x.mem.get y.1 = y.2
  ⟨{ o.user with }, o.system, o.hidden⟩
  ⟨{ o.user with }, o.system, o.hidden⟩
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## Addresses in the lower half -/
/-! ## Checks that pass -/
/-! ## Fetching -/
/-! ## The mode -/
/-! Fetching, decoding and the checks around an instruction. -/
/-- An instruction cycle comes down to the meaning of the instruction. -/
/-- The bytes are code, and are in memory. -/
@[expose] public section
def Fetched (s : WpEnv) (x : InstrState) (held : Bytes) : Prop :=
end WpEnv
end X86.User
module
namespace WpEnv
namespace X86.User
open Decode Sem
public import X86Demo.ProofInfra.Bytes
public import X86Demo.ProofInfra.Proofs.Rules
theorem bind_done {α β : Type} {m : Sem α} {g : α → Sem β} {a r' t}
theorem canonical_low {a : U64} (low : a.toNat < 2 ^ 47) : Segmentation.canonical r a = true := by
theorem msb_low {a : U64} (low : a.toNat < 2 ^ 47) : a.msb = false :=
theorem Ordinary.afterFetch (o : Ordinary h r) (n) :
theorem Ordinary.beforeFetch (o : Ordinary h r) : X86.beforeFetch r env r = .ret ((), r) := by
theorem Ordinary.breakpoints (o : Ordinary h r) {w} (on : w ≠ .off) :
theorem Ordinary.checkSeparation (o : Ordinary h r) {a : U64} {size : Nat} (seg kind)
theorem Ordinary.codeBreakpoint (o : Ordinary h r) : Sem.codeBreakpoint env r = .ret ((), r) := by
theorem Ordinary.dialect (o : Ordinary h r) :
theorem Ordinary.dropHeldHits (o : Ordinary h r) : Sem.dropHeldHits env r = .ret ((), r) := by
theorem Ordinary.dropUndefined (o : Ordinary h r) : Sem.dropUndefined 0#4 env r =
theorem Ordinary.enforcement (o : Ordinary h r) : r.cetControl = .ofBits 0#64 := by
theorem Ordinary.fetched (o : Ordinary h r) (n) : Ordinary h { r with user := fetched r.user n } :=
theorem Ordinary.inUser (o : Ordinary h r) : r.inUserMode = true := by
theorem Ordinary.linearCode (o : Ordinary h r) {a : U64} (ok : Segmentation.canonical r a = true) :
theorem Ordinary.long (o : Ordinary h r) : r.in64BitMode = true := congrArg Mode.is64Bit o.mode
theorem Ordinary.mode (o : Ordinary h r) : r.mode = .long64 := by
theorem Ordinary.programAccess (o : Ordinary h r) (kind) :
theorem Ordinary.run (o : Ordinary h env.start) (i : Instr) : i.run env r = i.dispatch env r := by
theorem Ordinary.setRip (o : Ordinary h r) (rip : U64) : Ordinary h { r with rip := rip } :=
theorem Ordinary.unwatched (o : Ordinary h r) {w} (on : w ≠ .off) : r.debug.watching w = [] := by
theorem Ordinary.watching (o : Ordinary h r) (m) {d} : watchingAccesses d m env r = m env r := by
theorem Ordinary.width (o : Ordinary h r) : r.addressWidth =
theorem Runs.fetch {p : Parser Instr} {bytes seen held i Q allows} (parsed : p.run bytes = some i)
theorem Runs.nextByte {a held Q} (o : Ordinary s.config r) (saved : Plain x.saved.user)
theorem singleStep_off {start : Regs} (i) (before : start.systemFlags.tf = false)
theorem when_done {b m} (quiet : m env r = .ret ((), r)) : when b m env r = .ret ((), r) := by
theorem when_false {b m} (no : b = false) : when b m env r = .ret ((), r) := no ▸ rfl
theorem Wp.cycle {bytes i} {Q : Regs → InstrState → Prop} {subset : InstrSet}
theorem Wp.translate {la : U64} {kind a Q} (saved : Plain x.saved.user) (low : la.toNat < 2 ^ 47)
theorem wrap64 (a : U64) : Size32Up.wrap .b64 a = a := by simp [Size32Up.wrap, Bits.zext]
variable {h : UserConfig} {r : Regs} {env : Env}
variable {s : WpEnv} {x : InstrState}
