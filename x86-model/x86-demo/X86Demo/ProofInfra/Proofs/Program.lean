






















        (.imp_right fun after _ idle => back plain idle entry (after _)) }
        (.inl ⟨y, next, { now.1 with }, now.2.1, there⟩)⟩
        (code.decodes j) restarts
        (pageFault_wp (cause := cause) now.2.1 (Option.some_get granted).symm (again now))
        (∀ number, reply.signal = some number → goal.post after.trace (.killed number)) ∧
        ∀ pending b, Returns a next reply.result b → p.After x b (holding after pending)) :
        ⟨rfl, ⟨settled, .same _⟩, ⟨rfl, rfl, now.1.data⟩, ⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩
      (Bits.ofNat 64 (base + offset + length)) := by
      (Sent bytes.length) v fun reply after =>
      answered := fun reply sent allowed => (exchange.answered reply sent allowed).imp_right
      cases fetches.next
      exact paging_wp rfl (stay _ _ _ { now.1 with } now.2.1 rfl)
      exact ⟨now.1.noStep, retire o.inUser
      paging_wp rfl
      refine (computes _ _ r o rfl restarts _ (o.fetched _) (fetches.next ▸ rfl)).mono ?_
      refine .systemCall (o.fetched _) fun _ _ _ => ⟨masked_tf _ now.1.noStep, o.called, ?_⟩
      refine cycle fetches ?_
      refine cycle fetches ?_
      rintro _ _ ⟨_, m, _⟩ ⟨rfl, b, rfl, y, next, there⟩
      s.Runs (setTracker .waiting) (kernelEntry r ssp r.cet.kernel.tracker line) x Q :=
      simp_all [intRegs, IntRegs.set, returned, Table.get_set']⟩
      subset r ((code.drop offset).take length) (some insn)) :
      WpEnv.Wp.cycle (s := s) (Q := Q) (code.inSubset _ o rfl) rfl o rfl code.low code.code
      ∃ line, noteFarTransfer s.env r = .ret ((), { r with monitored := line }) := by
    (after : (p.plan i).After x false r.user { v with mem := y.mem }) :
    (after : ∀ b, Returns a next result b → p.After x b v) :
    (buffer : PointsTo v.kernel.space f v.mem .read start.toNat bytes)
    (decodes : ∀ cpu, Decodes cpu ((code.drop offset).take length) insn)
    (entry : intRegs u = { (a.set .rcx rcx).set .r11 r11 with rip := next })
    (entry : intRegs u = { (a.set .rcx rcx).set .r11 r11 with rip := next }) :
    (exchange : Exchange W goal i (.syscall .write [.value fd, .input bytes, .value count] false)
    (held : PointsTo v.kernel.space f v.mem .execute base code) (offset length : Nat)
    (k : ∀ ssp t line, Q () (kernelEntry r ssp t line) x) : s.Runs execSyscall r x Q := by
    (kept : CommitsInModel y.saved r true)
    (low : base + code.length < 2 ^ 47)
    (number : a.gpr.get .rax = 231#64)
    (p.plan i).Done f p.scope.linux W goal i x v r y := by
    (post : goal.post v.trace (.exited ((a.gpr.get .rdi).slice 0 8))) :
    (rip : a.rip = Bits.ofNat 64 (base + offset)) (inside : offset + length ≤ code.length)
    (size : count.toNat = bytes.length)
    (steps : ∀ x a v, p.At x a v → p.Steps subset h f W goal i x a v) :
    (SystemFlags.ofBits (r.rflags &&& mask)).tf = false := by
    (t : Transfer a.gpr 1#64 fd start count) (one : 1#64 = fd)
    (within : ∀ r, Ordinary h r → intRegs r.user = a →
    .bind (.done rfl (.when (fun _ => k _ _ _) fun _ => k _ _ _))
    bind_done rfl (when_done (bind_done (o.linearCode canonical) rfl))
    Bits.setBit, Bits.splice, Bits.slice, Bits.zext, Bits.bit, Bits.ofBool]
    buffer size
    cases ends : s.env.cpu.hasQuirk .farTransferEndsMonitor
    cases steps x _ v now.2.2 with
    cet.kernel.tracker := t }
    cs := .flatCode64 { r.star.kernel with rpl := 0#2 } 0#2
    e.data.2.1 ▸ by decide⟩
    Fetches subset h f a v ((code.drop offset).take length) insn
    flags := .ofBits (r.rflags &&& ~~~r.fmask), systemFlags := .ofBits (r.rflags &&& ~~~r.fmask)
    gpr := (r.gpr.set .rcx r.rip).set .r11 r.rflags, rip := r.lstar, cpl := 0#2
    have cycle {bytes insn next Q} (code : Fetches subset h f (intRegs r.user) v bytes insn next) :=
    have o : Ordinary h r := ⟨now.1, mode.1, settled⟩
    have restarts : s.Restarts ⟨r, v.mem, false⟩ := fun _ _ cause granted =>
    let raised := (p.plan i).Raised f p.scope.linux W goal i x v
    let s : WpEnv := ⟨h, v.kernel.space, f, raised, h.cfg.cpu j, r⟩
    List.length_take_of_le (List.length_drop ▸ by omega)
    Nat.shiftRight_eq_div_pow, Bits.toNat] at high ⊢
    p.Steps subset h f W goal i x a v :=
    p.Steps subset h f W goal i x a v := by
    Refines (isaWithin subset) h f p.scope.linux W goal i (p.plan i) where
    Resumed ((p.plan i).After x false) (returned u result) v := by
    rfl, rfl, rfl, o.user.data, rfl, rfl, rfl⟩
    rw [isaWithin_plain mode.1.runsPlainly]
    simp [Regs.shadowEnabled, o.enforcement, CetControl.ofBits, Bits.bit]
    ss := .flatData (r.star.kernel.plus 1#13) 0#2, ssp := ssp, monitored := line
    SyscallEntry r (kernelEntry { r with user := User.fetched r.user n } ssp t line) :=
    Transfer u.gpr number fd start count := by
    { exchange with
    | call fetches stay =>
    | compute fetches computes =>
    · exact ⟨[], bind_done rfl (ends ▸ rfl)⟩
    · exact ⟨_, bind_done rfl (when_false ends)⟩
    ⟨congrArg IntRegs.rip entry, rfl, fun _ _ => by
  .call fetches fun _ _ _ plain idle entry => write_wp (t.call entry) idle (one ▸ idle.output)
  all_goals exact tracked _ _
  answers := answerExists
  calm _ _ _ now := now.2.1.calm
  current _ _ _ now := switchTo_alone now.2.1.stores.2
  exact (BitVec.ofNat_add ..).symm
  exact exitGroup_wp idle (gpr ▸ number) (gpr ▸ post)
  exact fun _ => .inl ⟨y, step, { plain with }, idle, there⟩
  exact gpr ▸ t.entered rcx r11
  exact ⟨kept, after⟩
  fun _ => .inr ⟨rfl, { now.1 with }, now.2⟩
  have address : a.rip.toNat = base + offset := rip ▸ Nat.mod_eq_of_lt (by omega)
  have canonical := canonical_high (r := r) (upper_half entry.1)
  have checked : checkFastTarget r.lstar s.env r = .ret ((), r) :=
  have enabled := o.system.syscall
  have entry := o.system.lstar
  have gpr : u.gpr = (a.gpr.set .rcx rcx).set .r11 r11 := congrArg IntRegs.gpr entry
  have gpr : u.gpr = (a.gpr.set .rcx rcx).set .r11 r11 := congrArg IntRegs.gpr entry
  have gpr : u.gpr = (a.gpr.set .rcx rcx).set .r11 r11 := congrArg IntRegs.gpr entry
  have long := o.system.longMode
  have shadow : r.shadowEnabled = false := by
  have size : ((code.drop offset).take length).length = length :=
  have tracked ssp line :
  have ⟨line, noted⟩ :
  have ⟨y, step, there⟩ := after (intRegs (returned u result))
  instruction x r v j now mode settled := by
  interrupt _ _ _ now := paging_wp rfl (interrupt_wp now.2.1 (again now))
  kept : ∀ {g v}, a.gpr.get g = v → [.rax, .rcx, .r11].contains g = false → b.gpr.get g = v
  omega
  quiet := quiet
  rax : b.gpr.get .rax = result
  refine .bind (.bind (.done rfl ?_))
  refine .bind (.done checked ?_)
  refine .bind (.done rfl (.bind (.done o.dropHeldHits (.bind (.done rfl ?_)))))
  refine .bind (.done rfl (.bind (.done rfl (.bind (.done rfl (.bind (.bind (.done rfl ?_))))))))
  refine .bind (.done rfl (.bind (.done rfl (.bind (.done rfl (.when (fun _ => ?_) fun _ => ?_))))))
  refine .bind (.done rfl ?_)
  refine .call fetches fun u rcx r11 _ idle entry => ?_
  refine .done (bind_done noted rfl) (.done rfl (.bind ?_))
  refine ⟨address ▸ (held.drop offset).take length, by omega, fun _ => decodes _, ?_, within⟩
  rip : b.rip = next
  rw [canonical]
  rw [enabled.1, enabled.2, long.1.1.2]
  rw [enterShadowFast, Regs.shadowActive, shadow]
  rw [o.long]
  rw [size, rip]
  rw [Spec.Done, user]
  rw [stackBits, o.long, if_pos rfl]
  rw [widenFrom, o.long]
  simp [SystemFlags.ofBits, Regs.rflags, Flags.toBits, SystemFlags.toBits, Bits.ofFlags, off,
  simp only [Bits.field, Bits.slice, Bits.zext, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at enabled long entry
  valid := valid
  { r with
  {p : Program σ} {x : σ} {v : View interface State} {subset : InstrSet}
  | none => trivial
  | some _ => .inr ⟨_, rfl, fun _ => id⟩
  ⟨e.cs ▸ rfl, e.systemFlags ▸ rfl, e.systemFlags ▸ rfl, e.pkru, e.data.1,
  ⟨rfl, ⟨(congrArg (fun x : HiddenRegs => { x with monitored := line }) o.hidden :), rfl⟩,
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## System calls -/
/-! A program whose every state steps follows its plan. -/
/-- An instruction in code that starts at `base`. -/
/-- The registers after a call: RCX and R11 are lost. -/
/-- The registers on entry to the kernel. -/
@[expose] public section
def kernelEntry (r : Regs) (ssp : U64) (t : Tracker) (line : Loc) : Regs :=
end Linux
end X86.User
module
namespace Linux
namespace X86.User
open Insn Sem
open Linux
public import X86Demo.ProofInfra.Proofs.Calls
public import X86Demo.ProofInfra.Proofs.Linear
public import X86User.Linux.Execve.Loaded
public import X86User.Proofs.Fair
public import X86User.Proofs.Plain
structure Returns (a : IntRegs) (next result : U64) (b : IntRegs) : Prop where
theorem EntryRegs.plain {entry u} (e : EntryRegs entry u) : Plain u :=
theorem Fetches.inCode {a : IntRegs} {base code insn}
theorem masked_tf (mask : U64) (off : r.systemFlags.tf = false) :
theorem Ordinary.called (o : Ordinary h r) {n ssp t line} :
theorem Program.again {u} (now : (p.plan i).Inv x u v) : Resumed ((p.plan i).After x true) u v :=
theorem Program.back {u rcx r11 result} (plain : Plain u) (idle : v.kernel.Plain i)
theorem Program.follows (valid : f.Valid) (quiet : W.Passive)
theorem Program.retire {y : InstrState} (user : r.inUserMode = true)
theorem Program.Steps.exit (fetches : Fetches subset h f a v code (.far .syscall) next)
theorem Program.Steps.write (fetches : Fetches subset h f a v code (.far .syscall) next)
theorem RestoreKept.same : ∀ x, RestoreKept x x
theorem Transfer.call {u number rcx r11} (t : Transfer a.gpr number fd start count)
theorem upper_half {a : U64} (high : a.field 47 17 = 0x1FFFF) : 2 ^ 64 - 2 ^ 47 ≤ a.toNat := by
theorem WpEnv.Runs.systemCall {s : WpEnv} {x Q} (o : Ordinary s.config r)
variable {a : IntRegs} {next fd start count : U64} {code bytes : List Byte}
variable {f : Footprint} {W : World interface ω} {goal : TraceSpec interface} {i : Nat}
variable {σ ω : Type} {h : UserConfig} {r : Regs}
