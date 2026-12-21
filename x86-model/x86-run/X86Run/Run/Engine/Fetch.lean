
















            Bits.zext,
        advanced r v := by
        bind, pure, regs, X86.Sem.cpu, Prog.bind, idle]
        i.run ⟨cpu, r⟩ (advanced r v) := by
        Nat.shiftRight_eq_div_pow, Bits.toNat] at * <;> omega
        reads (List.forall_mem_cons.2 ⟨y, old⟩)
        rfl
        rw [Nat.add_comm, Bits.ofNat, BitVec.ofNat_add, BitVec.add_assoc]
        simp only [h.1, h.2]
        simp only [Instr.stepTrap, bind, regs, Prog.bind]
      ((singleStep i r ⟨cpu, r⟩ x.2).bind fun y => .ret y.2) = finish i ⟨cpu, r⟩ x := by
      (.ret (some (b, block), { r with rip := r.rip + 1#64 })) := by
      (.ret (some i, { r with rip := la + Bits.ofNat 64 bytes.length })) := by
      (∃ a, ok (.translate la ⟨.execute, .user, .b64⟩) (.ok a) ∧ code (a, b)) ∧
      .b64 := if_pos (beq_iff_eq.2 long)
      Bits.ofFlags]
      decide_eq_false_iff_not] at *
      dropUndefined, codeHits, breakpoints, comparedSlots, off,
      exact .bind first (ih fed h new)
      Fetches ok code (la + 1#64) rest
      have : i.stepTrap r ⟨cpu, r⟩ x.2 = .ret (false, x.2) := by
      have sum : la + Bits.ofNat 64 (rest.length + 1) = la + 1#64 + Bits.ofNat 64 rest.length := by
      have ⟨_, new, first⟩ := nextByte_leads (env := env) (r := { r with rip := la }) user long c x
      obtain ⟨c, ⟨a, x, y⟩, h⟩ := h
      Prog.bind, unwatched off, when, shadow, touched, raiseIf, vip,
      rw [fetch]
      rw [List.length_cons, sum]
      rw [← same]; exact unwatched off kind
      Segmentation.canonicalRange, Segmentation.lastByte, canonical, wide, width, wrap64]
      Segmentation.flat, Segmentation.checked, Segmentation.start, Segmentation.longModeBase,
      Segmentation.lastByte, Segmentation.wrongHalf, Access.isUser, sign, when, raiseIf]
      showsIf, quirkIf, hitsAt, X86.Sem.cpu,
      simp [activeBreakpoints, breakpoints, comparedSlots, showsIf, quirkIf, none,
      simp [Segmentation.canonical, Cr4.linearBits, five, BitVec.toNat_eq,
      simp [singleStep, bind, pure, regs, Prog.bind, this, when]
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at h
      watchingAccesses i.trapChoice i.run ⟨cpu, r⟩ (advanced r v) =
      { r with rip := v, interruptShadow := .none, systemFlags.rf := false } =
    (fed : decodeBytes (dialect cpu r.system) bytes = some i)
    (h : Fetches ok code la bytes)
    (h : Fetches ok code r.rip bytes) (reads : Reads ok code) :
    (low : r.rip.toNat < 2 ^ 47) (found : ok (.translate r.rip ⟨.execute, .user, .b64⟩) (.ok a))
    (mode : UserMode host r.system)
    (next : Leads ok (f a) u) : Leads ok (t.bind f) u := by
    (reads : Reads ok code) (new : ∀ y ∈ (a, b) :: held, code y) :
    (reads : Reads ok code) (old : ∀ y ∈ held, code y) :
    (settled : NothingPending r.hidden) (size : r.cs.codeSize = .code64)
    (singleStep i env.start env x.2).bind fun y => .ret y.2
    (user : r.inUserMode = true) (long : r.mode = .long64) (fed : p.run bytes = some i)
    bind, Prog.bind_assoc, modifyRegs, Prog.bind,
    cases five : r.cr4.la57 <;>
    cases p <;> cases fed
    cases p with
    d.watching w = [] := by
    exact .refl _
    half]
    have : activeBreakpoints ⟨cpu, r⟩ (advanced r v) = .ret (⟨[], [], []⟩, advanced r v) := by
    have := mode.noExtensions
    have idle (w) (kind : w ≠ .off) : (advanced r v).debug.watching w = [] := by
    have none : (advanced r v).debug.dr7.enables = 0#8 := by rw [← same]; exact off
    la.toNat < 2 ^ 47 ∧
    Leads ok (fetch (fun _ _ => true) seen held p env { r with rip := la })
    Leads ok (instructionCycle.run cpu r) (afterFetch cpu r i (Bits.ofNat 64 bytes.length)) := by
    List Byte → Prop
    next h =>
    next rf => rw [← shadow, ← Bool.eq_false_iff.2 rf]
    omega
    Prog.bind, before,
    Prog.bind_assoc]
    rfl
    simp [beforeFetch, checkBreakpoints, memoryBreakpoint, codeBreakpoint, bind, pure, regs,
    simp [checkLass, bind, pure, regs, Prog.bind, access, Segmentation.lassViolation,
    simp [dialectOf, dialect, untagged, long, bind, pure, X86.Sem.cpu, Prog.bind]
    simp [linearAddress, bind, pure, regs, lift, Prog.bind, when, Segmentation.linear, long,
    simp [programAccess, bind, pure, regs, Prog.bind, user, width]
    simp only [Bits.msb, Bits.bit, ← BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_decide, Bits.toNat,
    simp only [List.length_nil, BitVec.add_zero]
    simp only [watchingAccesses, bind, this, Prog.bind]
    simp_all [virtualInterruptDue, Regs.in64BitMode, Mode.is64Bit]
    split
    split
    split
    unfold advanced
    unfold finish
    wide, wrap64, same, watch, last]
    | _ => cases fed
    | next k =>
    · exact fun y m => new y (List.mem_singleton.1 m ▸ .head _)
    · exact new
    · rfl
    · rw [← shadow]
    ∃ block, (∀ y ∈ block, code y) ∧ Leads ok (nextByte held env r)
  (i.run ⟨cpu, r⟩ (advanced r (r.rip + length))).bind (finish i ⟨cpu, r⟩)
  else .ret x.2
  else { r with rip := rip }
  exact .refl _
  exact .refl _
  generalize e : Prog.ret a = d at h
  have access : programAccess .execute env r = .ret (⟨.execute, .user, .b64⟩, r) := by
  have active : r.efer.lma = true := by have := mode.longMode; simp_all
  have before : beforeFetch r ⟨cpu, r⟩ r = .ret ((), r) := by
  have canonical : Segmentation.canonical r r.rip = true := by
  have e : linearAddress .cs r.rip 1 .execute env r = .ret (r.rip, r) := by
  have half : checkLass .cs r.rip 1 .execute env r = .ret ((), r) := by
  have last (x : Unit × Regs) :
  have long : r.mode = .long64 := by rw [Regs.mode, mode.cr0, active, size, Bool.and_comm]; rfl
  have new : ∀ y ∈ (a, b) :: if Physical.aligned a 8 then [] else held, code y := by
  have off := mode.noBreakpoints
  have parser : dialectOf r ⟨cpu, r⟩ r = .ret (dialect cpu r.system, r) := by
  have same (v : Bits 64) :
  have shadow : r.interruptShadow = .none := congrArg (·.interruptShadow) settled
  have sign : r.rip.msb = false := by
  have touched : r.trapPending = false := by rw [Regs.trapPending, settled]; rfl
  have untagged : r.efer.uaie = false := by have := mode.noPointerMasking; simp_all
  have vip : virtualInterruptDue r = false := by
  have watch (v : Bits 64) :
  have wide (v : Bits 64) : Regs.addressWidth { r with rip := v } =
  have wide : r.in64BitMode = true := beq_iff_eq.2 long
  have width : r.addressWidth = .b64 := if_pos wide
  if r.systemFlags.rf then { r with rip := rip, systemFlags.rf := false }
  if x.2.systemFlags.tf || env.start.systemFlags.tf then
  induction bytes generalizing seen held p la with
  induction h with
  refine .bind (fetch_leads (beq_iff_eq.2 mode.ring3) long fed h reads nofun) ?_
  refine ⟨_, new, .ask found (.ask (reads _ new) ?_)⟩
  rw [← wrap64 r.rip] at found
  simp [Debug.watching, Dr7.kind, off, Bits.lane, Bits.slice, Bits.zext, kind.symm]
  simp only [instructionCycle, cycleWithin, cycleWith, Sem.run, bind, regs, parser,
  simp only [nextByte, locateCode, translateLinear, fetchCode, bind, regs, Prog.bind, e, access,
  simp only [Prog.bind, pure, modifyRegs, List.map_cons, List.drop_one, List.tail_cons, BEq.rfl]
  simp only [runFetched, Instr.runWithTraps, Instr.runWithTrapsAs,
  | [] => True
  | ask x _ ih => exact .ask x (ih e)
  | ask {q k a t} (answer : ok q a) (rest : Leads ok (k a) t) : Leads ok (.ask q k) t
  | b :: rest =>
  | cons b rest ih =>
  | nil =>
  | refl (t) : Leads ok t t
  | refl => subst e; exact next
  ∀ block : Bytes, (∀ y ∈ block, code y) → ok (.fetch block.loc) (some (block.map (·.2)))
  ⟨cpu, .long64, r.cr4.osxsave && r.xcr0.apx, false⟩
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Fetching a whole instruction: what the cycle becomes once every byte has been answered. -/
/-- Bytes that are `code` can be fetched together. -/
/-- The bytes can be fetched from `la` on, in the lower half of the addresses. -/
/-- The cycle after its fetch. -/
/-- The first tree becomes the second by answers that satisfy `ok`. -/
def advanced (r : Regs) (rip : Bits 64) : Regs :=
def afterFetch (cpu : CpuModel) (r : Regs) (i : Instr) (length : Bits 64) : Prog Regs :=
def dialect (cpu : CpuModel) (r : SystemRegs) : Dialect :=
def Fetches (ok : (q : Req) → q.Ans → Prop) (code : PAddr × Byte → Prop) (la : Bits 64) :
def finish (i : Instr) (env : Env) (x : Unit × Regs) : Prog Regs :=
def Reads (ok : (q : Req) → q.Ans → Prop) (code : PAddr × Byte → Prop) : Prop :=
end X86.User.Runner
import X86.Proofs.Monad
import X86User.Machine.Entry
inductive Leads (ok : (q : Req) → q.Ans → Prop) : Prog α → Prog α → Prop
namespace X86.User.Runner
open Decode Sem
theorem cycle_leads {host : UserConfig} {cpu} {r : Regs} {i bytes}
theorem fetch_leads {env i} {bytes seen : List Byte} {p} {r : Regs} {la : Bits 64}
theorem Leads.bind {t : Prog α} {a} {f : α → Prog β} {u} (h : Leads ok t (.ret a))
theorem nextByte_leads {env} {r : Regs} {b a} (user : r.inUserMode = true) (long : r.mode = .long64)
theorem unwatched {d : Debug} {w} (off : d.dr7.enables = 0#8) (kind : w ≠ .off) :
theorem wrap64 (x : Bits 64) : Size32Up.wrap .b64 x = x := by simp [Size32Up.wrap, Bits.zext]
variable {code : PAddr × Byte → Prop} {held : Bytes}
variable {ok : (q : Req) → q.Ans → Prop}
variable {α β : Type}
