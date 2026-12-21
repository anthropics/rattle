-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.Execve.Loaded
public import X86User.Proofs.Fair
public import X86User.Proofs.Plain
public import X86Demo.ProofInfra.Proofs.Calls
public import X86Demo.ProofInfra.Proofs.Linear

/-! A program whose every state steps follows its plan. -/

@[expose] public section
namespace X86.User
open Linux
open Insn Sem
variable {σ ω : Type} {h : UserConfig} {r : Regs}

theorem upper_half {a : U64} (high : a.field 47 17 = 0x1FFFF) : 2 ^ 64 - 2 ^ 47 ≤ a.toNat := by
  simp only [Bits.field, Bits.slice, Bits.zext, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, Bits.toNat] at high ⊢
  omega

theorem masked_tf (mask : U64) (off : r.systemFlags.tf = false) :
    (SystemFlags.ofBits (r.rflags &&& mask)).tf = false := by
  simp [SystemFlags.ofBits, Regs.rflags, Flags.toBits, SystemFlags.toBits, Bits.ofFlags, off,
    Bits.setBit, Bits.splice, Bits.slice, Bits.zext, Bits.bit, Bits.ofBool]

theorem RestoreKept.same : ∀ x, RestoreKept x x
  | none => trivial
  | some _ => .inr ⟨_, rfl, fun _ => id⟩

/-- The registers on entry to the kernel. -/
def kernelEntry (r : Regs) (ssp : U64) (t : Tracker) (line : Loc) : Regs :=
  { r with
    gpr := (r.gpr.set .rcx r.rip).set .r11 r.rflags, rip := r.lstar, cpl := 0#2
    flags := .ofBits (r.rflags &&& ~~~r.fmask), systemFlags := .ofBits (r.rflags &&& ~~~r.fmask)
    cs := .flatCode64 { r.star.kernel with rpl := 0#2 } 0#2
    ss := .flatData (r.star.kernel.plus 1#13) 0#2, ssp := ssp, monitored := line
    cet.kernel.tracker := t }

theorem Ordinary.called (o : Ordinary h r) {n ssp t line} :
    SyscallEntry r (kernelEntry { r with user := User.fetched r.user n } ssp t line) :=
  ⟨rfl, ⟨(congrArg (fun x : HiddenRegs => { x with monitored := line }) o.hidden :), rfl⟩,
    rfl, rfl, rfl, o.user.data, rfl, rfl, rfl⟩

theorem WpEnv.Runs.systemCall {s : WpEnv} {x Q} (o : Ordinary s.config r)
    (k : ∀ ssp t line, Q () (kernelEntry r ssp t line) x) : s.Runs execSyscall r x Q := by
  have enabled := o.system.syscall
  have long := o.system.longMode
  have entry := o.system.lstar
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at enabled long entry
  have canonical := canonical_high (r := r) (upper_half entry.1)
  have shadow : r.shadowEnabled = false := by
    simp [Regs.shadowEnabled, o.enforcement, CetControl.ofBits, Bits.bit]
  have checked : checkFastTarget r.lstar s.env r = .ret ((), r) :=
    bind_done rfl (when_done (bind_done (o.linearCode canonical) rfl))
  have tracked ssp line :
      s.Runs (setTracker .waiting) (kernelEntry r ssp r.cet.kernel.tracker line) x Q :=
    .bind (.done rfl (.when (fun _ => k _ _ _) fun _ => k _ _ _))
  have ⟨line, noted⟩ :
      ∃ line, noteFarTransfer s.env r = .ret ((), { r with monitored := line }) := by
    cases ends : s.env.cpu.hasQuirk .farTransferEndsMonitor
    · exact ⟨_, bind_done rfl (when_false ends)⟩
    · exact ⟨[], bind_done rfl (ends ▸ rfl)⟩
  refine .bind (.done rfl ?_)
  rw [enabled.1, enabled.2, long.1.1.2]
  refine .bind (.done rfl (.bind (.done o.dropHeldHits (.bind (.done rfl ?_)))))
  rw [stackBits, o.long, if_pos rfl]
  refine .bind (.done checked ?_)
  rw [canonical]
  refine .bind (.done rfl (.bind (.done rfl (.bind (.done rfl (.bind (.bind (.done rfl ?_))))))))
  rw [widenFrom, o.long]
  refine .bind (.bind (.done rfl ?_))
  rw [o.long]
  refine .done (bind_done noted rfl) (.done rfl (.bind ?_))
  rw [enterShadowFast, Regs.shadowActive, shadow]
  refine .bind (.done rfl (.bind (.done rfl (.bind (.done rfl (.when (fun _ => ?_) fun _ => ?_))))))
  all_goals exact tracked _ _

namespace Linux
variable {f : Footprint} {W : World interface ω} {goal : TraceSpec interface} {i : Nat}
  {p : Program σ} {x : σ} {v : View interface State} {subset : InstrSet}

theorem Program.again {u} (now : (p.plan i).Inv x u v) : Resumed ((p.plan i).After x true) u v :=
  fun _ => .inr ⟨rfl, { now.1 with }, now.2⟩

theorem Program.retire {y : InstrState} (user : r.inUserMode = true)
    (kept : CommitsInModel y.saved r true)
    (after : (p.plan i).After x false r.user { v with mem := y.mem }) :
    (p.plan i).Done f p.scope.linux W goal i x v r y := by
  rw [Spec.Done, user]
  exact ⟨kept, after⟩

theorem Program.follows (valid : f.Valid) (quiet : W.Passive)
    (steps : ∀ x a v, p.At x a v → p.Steps subset h f W goal i x a v) :
    Refines (isaWithin subset) h f p.scope.linux W goal i (p.plan i) where
  valid := valid
  quiet := quiet
  answers := answerExists
