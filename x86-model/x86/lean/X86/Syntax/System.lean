



























  deriving DecidableEq
  deriving DecidableEq
  | aesenc128kl | aesdec128kl | aesenc256kl | aesdec256kl
  | aesencwide128kl | aesdecwide128kl | aesencwide256kl | aesdecwide256kl
  | clrssbsy (token : Address)
  | clts | rdmsr | wrmsr | wrmsrns | rdmsrlist | wrmsrlist
  | clui | stui | testui | uiret
  | cpuid | rdtsc | rdtscp | rdpmc | rdpru | rdpkru | wrpkru
  | encls | enclu | getsec | pconfig | pbndkb | tdcall
  | encodekey128 | encodekey256
  | endbr32 | endbr64
  | erets | eretu | swapgs | clac | stac | hlt
  | fxrstor (pointers : Size32Up) (src : Address)
  | fxsave (pointers : Size32Up) (dst : Address)
  | incssp (size : Size32Up) (count : Gpr)
  | invd | wbinvd | wbnoinvd | repneWbinvd | hreset
  | invept (kind : Gpr) (descriptor : Address)
  | invlpg (target : Address)
  | invlpga (addressSize : Size16Up)
  | invlpgb (addressSize : Size16Up)
  | invpcid (kind : Gpr) (descriptor : Address)
  | invvpid (kind : Gpr) (descriptor : Address)
  | keyLocker (op : KeyLockerOp)
  | ldmxcsr (src : Address)
  | lgdt (size : Size16Up) (src : Address)
  | lidt (size : Size16Up) (src : Address)
  | lkgs (selector : RegMem .b16)
  | lldt (selector : RegMem .b16)
  | lmsw (src : RegMem .b16)
  | loadiwkey (first second : VReg)
  | ltr (selector : RegMem .b16)
  | monitor (seg : Seg) (addressSize : Size16Up)
  | monitorx (seg : Seg) (addressSize : Size16Up)
  | movFromCr (dst : Gpr) (cr : ControlReg)
  | movFromDr (dst : Gpr) (dr : Bits 3)
  | movToCr (cr : ControlReg) (src : Gpr)
  | movToDr (dr : Bits 3) (src : Gpr)
  | mwait | mwaitx
  | ptwrite (size : Size32Up) (src : RegMem size.size)
  | pvalidate (seg : Seg) (addressSize : Size16Up)
  | random (op : RandomOp) (size : Size16Up) (dst : Gpr)
  | rdmsrImm (dst : Gpr) (index : Bits 32)
  | rdpid (dst : Gpr)
  | rdssp (size : Size32Up) (dst : Gpr)
  | rsm
  | rstorssp (token : Address)
  | saveprevssp
  | senduipi (index : Gpr)
  | setssbsy
  | sgdt (size : Size16Up) (dst : Address)
  | sidt (size : Size16Up) (dst : Address)
  | sldt (dst : RegMem16)
  | smsw (dst : RegMem16)
  | snp (op : SnpOp)
  | stmxcsr (dst : Address)
  | str (dst : RegMem16)
  | sysexit (size : Size32Up)
  | sysret (size : Size32Up)
  | tlbsync
  | tpause (control : Gpr)
  | umonitor (seg : Seg) (addressSize : Size16Up) (address : Gpr)
  | umwait (control : Gpr)
  | urdmsr (dst : Gpr) (index : RegImm .b64)
  | uwrmsr (index : RegImm .b64) (src : Gpr)
  | vldmxcsr (src : Address)
  | vmclear (pointer : Address)
  | vmload (addressSize : Size16Up)
  | vmmcall | stgi | clgi | skinit
  | vmptrld (pointer : Address)
  | vmptrst (dst : Address)
  | vmread (size : Size32Up) (dst : RegMem size.size) (field : Gpr)
  | vmrun (addressSize : Size16Up)
  | vmsave (addressSize : Size16Up)
  | vmwrite (size : Size32Up) (field : Gpr) (src : RegMem size.size)
  | vmxoff | vmlaunch | vmresume | vmcall | vmfunc | enclv | seamcall | seamops | seamret
  | vmxon (pointer : Address)
  | vstmxcsr (dst : Address)
  | vzeroupper | vzeroall | emms
  | wrmsrnsImm (index : Bits 32) (src : Gpr)
  | wrss (size : Size32Up) (dst : Address) (src : Gpr)
  | wruss (size : Size32Up) (dst : Address) (src : Gpr)
  | xabort (reason : Bits 8)
  | xbegin (offset : Bits 64)
  | xend | xtest | xsusldtrk | xresldtrk
  | xgetbv | xsetbv
  | xrstor (op : RestoreOp) (pointers : Size32Up) (src : Address)
  | xsave (op : SaveOp) (pointers : Size32Up) (dst : Address)
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## Control-flow enforcement -/
/-! ## Enclaves, trusted launch, memory encryption and wrapped keys -/
/-! ## Instructions that run only at privilege level 0 -/
/-! ## Managing x87 and vector state -/
/-! ## System instructions that user code may be allowed to run, and RSM -/
/-! ## Transactions -/
/-! ## User interrupts -/
/-! ## Virtual machines -/
/-! ## Waiting -/
/-! Saved state and system instructions. -/
/-- `pointers` is the width of the two x87 pointers in memory. EDX:EAX selects the groups of
/-- `snp` and `keyLocker` omit the operands that are never used. -/
/-- A `pointer` holds the physical address of a page. -/
/-- All but `xsave` may skip state that is initial. `xsaveopt` may skip state unchanged since it
/-- Instructions on the table of page owners. -/
/-- VMRUN, VMLOAD and VMSAVE find the VMCB's physical address in RAX. -/
@[expose] public section
end X86.Insn
inductive CetInstr
inductive Confidential
inductive KeyLockerOp
inductive Privileged
inductive RandomOp | rdrand | rdseed
inductive RestoreOp | xrstor | xrstors
inductive SaveOp | xsave | xsaveopt | xsavec | xsaves
inductive SnpOp | rmpadjust | rmpquery | rmpread | rmpupdate | psmash
inductive StateInstr
inductive SvmOp
inductive SystemInstr
inductive TsxInstr
inductive UintrInstr
inductive VmxOp
inductive WaitInstr
module
namespace X86.Insn
public import X86.Syntax.General
registers that `xsave` and `xrstor` act on. -/
was restored, `xsavec` packs the area, and `xsaves`, for the kernel, does both. -/
