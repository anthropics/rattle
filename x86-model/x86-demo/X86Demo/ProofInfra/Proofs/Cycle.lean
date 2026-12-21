-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86Demo.ProofInfra.Bytes
public import X86Demo.ProofInfra.Proofs.Rules

/-! Fetching, decoding and the checks around an instruction. -/

@[expose] public section
namespace X86.User
open Decode Sem
variable {h : UserConfig} {r : Regs} {env : Env}

theorem bind_done {α β : Type} {m : Sem α} {g : α → Sem β} {a r' t}
    (first : m env r = .ret (a, r')) (rest : g a env r' = t) : (m >>= g) env r = t :=
  (congrArg (Prog.bind · _) first).trans rest

theorem when_false {b m} (no : b = false) : when b m env r = .ret ((), r) := no ▸ rfl

theorem when_done {b m} (quiet : m env r = .ret ((), r)) : when b m env r = .ret ((), r) := by
  cases b
  · rfl
  · exact quiet

/-! ## The mode -/

theorem Ordinary.mode (o : Ordinary h r) : r.mode = .long64 := by
  have long := o.system.longMode
  simp only [Bool.and_eq_true] at long
  simp only [Regs.mode, o.system.cr0, o.user.code, long.1.1.2, Bool.not_true, Bool.and_false]
  rfl

theorem Ordinary.long (o : Ordinary h r) : r.in64BitMode = true := congrArg Mode.is64Bit o.mode

theorem Ordinary.width (o : Ordinary h r) : r.addressWidth =
    .b64 := by simp [Regs.addressWidth, o.long]

theorem Ordinary.inUser (o : Ordinary h r) : r.inUserMode = true := by
  simp [Regs.inUserMode, o.system.ring3]

theorem Ordinary.enforcement (o : Ordinary h r) : r.cetControl = .ofBits 0#64 := by
  simp [Regs.cetControl, o.inUser, o.system.noCet]

theorem Ordinary.unwatched (o : Ordinary h r) {w} (on : w ≠ .off) : r.debug.watching w = [] := by
  have off i : r.debug.dr7.kind i = .off := by
    simp [Dr7.kind, o.system.noBreakpoints, Bits.lane, Bits.slice, Bits.zext]
  simp [Debug.watching, off, Ne.symm on]

theorem Ordinary.setRip (o : Ordinary h r) (rip : U64) : Ordinary h { r with rip := rip } :=
  ⟨{ o.user with }, o.system, o.hidden⟩

theorem wrap64 (a : U64) : Size32Up.wrap .b64 a = a := by simp [Size32Up.wrap, Bits.zext]

theorem Ordinary.fetched (o : Ordinary h r) (n) : Ordinary h { r with user := fetched r.user n } :=
  ⟨{ o.user with }, o.system, o.hidden⟩

theorem Ordinary.afterFetch (o : Ordinary h r) (n) :
    modifyRegs (fun r => { r with rip := r.addressWidth.wrap r.rip, interruptShadow := .none
                                  systemFlags.rf := false })
      env { r with rip := r.rip + Bits.ofNat 64 n } =
    .ret ((), { r with user := User.fetched r.user n }) := by
  simp only [modifyRegs, (o.setRip _).width, wrap64]
  rw [show InterruptShadow.none = r.interruptShadow by rw [o.hidden]; rfl]
  rfl

/-! ## Addresses in the lower half -/

theorem canonical_low {a : U64} (low : a.toNat < 2 ^ 47) : Segmentation.canonical r a = true := by
  have shifted k (le : 47 ≤ k) : a >>> k = 0#64 := BitVec.eq_of_toNat_eq
    (Nat.shiftRight_eq_zero _ _ (Nat.lt_of_lt_of_le low (Nat.pow_le_pow_right (by omega) le)))
  rw [Segmentation.canonical, canonicalAt, shifted]
  · rfl
  · unfold Cr4.linearBits
    split <;> omega

theorem msb_low {a : U64} (low : a.toNat < 2 ^ 47) : a.msb = false :=
  Nat.testBit_lt_two_pow (Nat.lt_trans low (by omega))

theorem Ordinary.programAccess (o : Ordinary h r) (kind) :
    Sem.programAccess kind env r = .ret (⟨kind, .user, .b64⟩, r) := by
  show Prog.ret (Access.mk _ (if r.inUserMode then _ else _) r.addressWidth, r) = _
  rw [o.inUser, o.width]
  rfl

theorem Ordinary.linearCode (o : Ordinary h r) {a : U64} (ok : Segmentation.canonical r a = true) :
    linearAddress .cs a 1 .execute env r = .ret (a, r) := by
  have found : Segmentation.linear r .cs a 1 .execute = .ret a := by
    simp [Segmentation.linear, o.mode, Segmentation.flat, Segmentation.start, o.long, o.width,
      wrap64, Segmentation.longModeBase, Segmentation.checked, Segmentation.canonicalRange,
      Segmentation.lastByte, ok]
  show Prog.bind (Prog.bind (Segmentation.linear r .cs a 1 .execute) _) _ = _
  rw [found]
  rfl

theorem Ordinary.checkSeparation (o : Ordinary h r) {a : U64} {size : Nat} (seg kind)
    (first : a.msb = false) (last : (a + Bits.ofNat 64 (size - 1)).msb = false) :
    checkLass seg a size kind env r = .ret ((), r) := by
  have near : Segmentation.lassViolation r ⟨kind, .user, .b64⟩ a size = false := by
    simp [Segmentation.lassViolation, Segmentation.wrongHalf, Access.isUser, first, last]
  exact bind_done (o.programAccess kind) (when_false near)

/-! ## Checks that pass -/

theorem Ordinary.breakpoints (o : Ordinary h r) {w} (on : w ≠ .off) :
    Sem.breakpoints w env r = .ret ([], r) := by
  simp [X86.Sem.breakpoints, comparedSlots, showsIf, quirkIf, bind, pure, regs, cpu, Prog.bind,
    o.system.noBreakpoints, o.unwatched on, Bits.zext]

theorem Ordinary.dropUndefined (o : Ordinary h r) : Sem.dropUndefined 0#4 env r =
    .ret (0#4, r) := by
  refine bind_done rfl ?_
  rw [o.unwatched (w := .code) nofun, o.unwatched (w := .port) nofun, ite_self, BitVec.zero_and]
  rfl

theorem Ordinary.codeBreakpoint (o : Ordinary h r) : Sem.codeBreakpoint env r = .ret ((), r) := by
  have none l : hitsAt [] l = 0#4 := rfl
  simp only [X86.Sem.codeBreakpoint, codeHits, bind, regs, Prog.bind,
    o.breakpoints (w := .code) nofun, none, o.dropUndefined, BitVec.zero_and]
  rfl

theorem Ordinary.dropHeldHits (o : Ordinary h r) : Sem.dropHeldHits env r = .ret ((), r) := by
  refine bind_done rfl (when_false ?_)
  rw [Regs.trapDue, o.hidden]
  exact congrArg (fun x => (x != 0#4 || false || false) && true) BitVec.zero_and

theorem Ordinary.beforeFetch (o : Ordinary h r) : X86.beforeFetch r env r = .ret ((), r) := by
