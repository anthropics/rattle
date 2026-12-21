-- Copyright (c) 2016 Intel Corporation
-- Copyright (c) 2019 Intel Corporation
-- Copyright (c) 2020 Intel Corporation
-- Copyright (c) 2021 Intel Corporation
-- Copyright (c) 2022 Intel Corporation
-- Copyright (c) 2023 Intel Corporation
-- Copyright (c) 2024 Intel Corporation
--
--   Licensed under the Apache License, Version 2.0 (the "License");
--   you may not use this file except in compliance with the License.
--   You may obtain a copy of the License at
--
--       http://www.apache.org/licenses/LICENSE-2.0
--
--   Unless required by applicable law or agreed to in writing, software
--   distributed under the License is distributed on an "AS IS" BASIS,
--   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
--   See the License for the specific language governing permissions and
--   limitations under the License.
-- Modified by Anthropic, 2026-12-13
module

public import X86.Decode.Line
public import X86.Decode.GeneralField
public import X86.Decode.SimdField
public import X86.Decode.SystemField

/-! Opcodes after 0F. SDM 2D Table A-3.

Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/

@[expose] public section
namespace X86.Decode
open Insn DecodeM Field

def row0F0x : List Line :=
  [op 0x0F00 [.digit 0] do return .system (.sldt (← regMem16)),  -- SLDT
   op 0x0F00 [.digit 1] do return .system (.str (← regMem16)),  -- STR
   op 0x0F00 [.digit 2] do return .privileged (.lldt (← rm)),  -- LLDT
   op 0x0F00 [.digit 3] do return .privileged (.ltr (← rm)),  -- LTR
   op 0x0F00 [.digit 4] do return .segment (.verr (← rm)),  -- VERR
   op 0x0F00 [.locked, .memory, .digit 5] do  -- VERW
     amdMayIgnore .lockedVerw .lock
     return .segment (.verw (← rm)),
   op 0x0F00 [.digit 5] do return .segment (.verw (← rm)),  -- VERW
   op 0x0F00 [.only64, .mandatory .pF2, .digit 6, .has .lkgs] do  -- LKGS
     return .privileged (.lkgs (← rm)),
   op 0x0F01 [.memory, .digit 0] do return .system (.sgdt (← tableOpSize) (← mem)),  -- SGDT
   op 0x0F01 [.memory, .digit 1] do return .system (.sidt (← tableOpSize) (← mem)),  -- SIDT
   op 0x0F01 [.memory, .digit 2] do return .privileged (.lgdt (← tableOpSize) (← mem)),  -- LGDT
   op 0x0F01 [.memory, .digit 3] do return .privileged (.lidt (← tableOpSize) (← mem)),  -- LIDT
   op 0x0F01 [.digit 4] do return .system (.smsw (← regMem16)),  -- SMSW
   op 0x0F01 [.mandatory .pF3, .memory, .digit 5, .has .cetSs] do  -- RSTORSSP
     return .cet (.rstorssp (← mem)),
   op 0x0F01 [.digit 6] do return .privileged (.lmsw (← rm)),  -- LMSW
   op 0x0F01 [.memory, .digit 7] do return .privileged (.invlpg (← mem)),  -- INVLPG
   op 0x0F01 [.mandatory .np, .modrm 0xC0, .has .vmx] (pure (.vmx .enclv)),  -- ENCLV
   op 0x0F01 [.mandatory .np, .modrm 0xC1, .has .vmx] (pure (.vmx .vmcall)),  -- VMCALL
   op 0x0F01 [.modrm 0xC1, .has .hypervisor] unmodelled,  -- VMCALL is left to the hypervisor.
   op 0x0F01 [.mandatory .np, .modrm 0xC2, .has .vmx] (pure (.vmx .vmlaunch)),  -- VMLAUNCH
   op 0x0F01 [.mandatory .np, .modrm 0xC3, .has .vmx] (pure (.vmx .vmresume)),  -- VMRESUME
   op 0x0F01 [.mandatory .np, .modrm 0xC4, .has .vmx] (pure (.vmx .vmxoff)),  -- VMXOFF
   op 0x0F01 [.mandatory .np, .modrm 0xC5, .has .pconfig]  -- PCONFIG
     (pure (.confidential .pconfig)),
   op 0x0F01 [.mandatory .np, .modrm 0xC6, .has .wrmsrns] (pure (.privileged .wrmsrns)),  -- WRMSRNS
   op 0x0F01 [.only64, .mandatory .pF2, .modrm 0xC6, .has .msrlist]  -- RDMSRLIST
     (pure (.privileged .rdmsrlist)),
   op 0x0F01 [.only64, .mandatory .pF3, .modrm 0xC6, .has .msrlist]  -- WRMSRLIST
     (pure (.privileged .wrmsrlist)),
   op 0x0F01 [.only64, .mandatory .np, .modrm 0xC7, .has .pbndkb]  -- PBNDKB
     (pure (.confidential .pbndkb)),
   op 0x0F01 [.mandatory .np, .modrm 0xC8, .has .monitor] do  -- MONITOR
     return .wait (.monitor (← dataSeg) (← addressSize)),
   op 0x0F01 [.mandatory .np, .modrm 0xC9, .has .monitor] (pure (.wait .mwait)),  -- MWAIT
   op 0x0F01 [.mandatory .np, .modrm 0xC9, .has .mwait] (pure (.wait .mwait)),  -- MWAIT
   op 0x0F01 [.mandatory .np, .modrm 0xCA, .has .smap] (pure (.privileged .clac)),  -- CLAC
   op 0x0F01 [.only64, .mandatory .pF2, .modrm 0xCA, .has .fred]  -- ERETS
     (pure (.privileged .erets)),
   op 0x0F01 [.only64, .mandatory .pF3, .modrm 0xCA, .has .fred]  -- ERETU
     (pure (.privileged .eretu)),
   op 0x0F01 [.mandatory .np, .modrm 0xCB, .has .smap] (pure (.privileged .stac)),  -- STAC
   lenient .tdcallInGuest <|  -- TDCALL
       op 0x0F01 [.intel, .mandatory .p66, .modrm 0xCC, .has .hypervisor]
     (pure (.confidential .tdcall)),
   op 0x0F01 [.mandatory .p66, .modrm 0xCC, .has .vmx] (pure (.confidential .tdcall)),  -- TDCALL
   op 0x0F01 [.only64, .mandatory .p66, .modrm 0xCD, .has .vmx] (pure (.vmx .seamret)),  -- SEAMRET
   op 0x0F01 [.only64, .mandatory .p66, .modrm 0xCE, .has .vmx] (pure (.vmx .seamops)),  -- SEAMOPS
   op 0x0F01 [.only64, .mandatory .p66, .modrm 0xCF, .has .vmx]  -- SEAMCALL
     (pure (.vmx .seamcall)),
   op 0x0F01 [.mandatory .np, .modrm 0xCF, .has .sgx] (pure (.confidential .encls)),  -- ENCLS
   op 0x0F01 [.mandatory .np, .modrm 0xD0, .has .xsave] (pure (.state .xgetbv)),  -- XGETBV
   op 0x0F01 [.mandatory .np, .modrm 0xD1, .has .xsave] (pure (.state .xsetbv)),  -- XSETBV
   op 0x0F01 [.mandatory .np, .modrm 0xD4, .has .vmx] (pure (.vmx .vmfunc)),  -- VMFUNC
   op 0x0F01 [.modrm 0xD4, .has .hypervisor] unmodelled,  -- VMFUNC is left to the hypervisor.
   op 0x0F01 [.mandatory .np, .modrm 0xD5, .has .rtm] (pure (.tsx .xend)),  -- XEND
   op 0x0F01 [.mandatory .np, .modrm 0xD6, .has .rtm] (pure (.tsx .xtest)),  -- XTEST
   op 0x0F01 [.mandatory .np, .modrm 0xD6, .has .hle] (pure (.tsx .xtest)),  -- XTEST
   op 0x0F01 [.mandatory .np, .modrm 0xD7, .has .sgx] (pure (.confidential .enclu)),  -- ENCLU
   op 0x0F01 [.mandatory .np, .modrm 0xD8, .has .svm] do  -- VMRUN
     return .svm (.vmrun (← addressSize)),
   op 0x0F01 [.mandatory .np, .modrm 0xD9, .has .svm] (pure (.svm .vmmcall)),  -- VMMCALL
   op 0x0F01 [.mandatory .pF2, .modrm 0xD9, .has .svm] (pure (.svm .vmmcall)),  -- VMMCALL
   op 0x0F01 [.mandatory .pF3, .modrm 0xD9, .has .svm] (pure (.svm .vmmcall)),  -- VMMCALL
   op 0x0F01 [.modrm 0xD9, .has .hypervisor] unmodelled,  -- VMMCALL is left to the hypervisor.
   op 0x0F01 [.mandatory .np, .modrm 0xDA, .has .svm] do  -- VMLOAD
     return .svm (.vmload (← addressSize)),
   op 0x0F01 [.mandatory .np, .modrm 0xDB, .has .svm] do  -- VMSAVE
     return .svm (.vmsave (← addressSize)),
   op 0x0F01 [.mandatory .np, .modrm 0xDC, .has .svm] (pure (.svm .stgi)),  -- STGI
   op 0x0F01 [.mandatory .np, .modrm 0xDC, .has .svmLock] (pure (.svm .stgi)),  -- STGI
   op 0x0F01 [.mandatory .np, .modrm 0xDC, .has .skinit] (pure (.svm .stgi)),  -- STGI
   op 0x0F01 [.mandatory .np, .modrm 0xDD, .has .svm] (pure (.svm .clgi)),  -- CLGI
   op 0x0F01 [.mandatory .np, .modrm 0xDE, .has .skinit] (pure (.svm .skinit)),  -- SKINIT
   lenient .skinitWithSvmLock <| op 0x0F01 [.mandatory .np, .modrm 0xDE, .has .svmLock]  -- SKINIT
     (pure (.svm .skinit)),
   op 0x0F01 [.mandatory .np, .modrm 0xDE, .has .svm] (pure (.svm .skinit)),  -- SKINIT
   op 0x0F01 [.mandatory .np, .modrm 0xDF, .has .svm] do  -- INVLPGA
     return .privileged (.invlpga (← addressSize)),
   op 0x0F01 [.mandatory .np, .modrm 0xE8, .has .serialize]  -- SERIALIZE
     (pure (.cache .serialize)),
   op 0x0F01 [.mandatory .pF2, .modrm 0xE8, .has .tsxLdtrk] (pure (.tsx .xsusldtrk)),  -- XSUSLDTRK
   op 0x0F01 [.mandatory .pF3, .modrm 0xE8, .has .cetSs] (pure (.cet .setssbsy)),  -- SETSSBSY
   op 0x0F01 [.mandatory .pF2, .modrm 0xE9, .has .tsxLdtrk] (pure (.tsx .xresldtrk)),  -- XRESLDTRK
   op 0x0F01 [.mandatory .pF3, .modrm 0xEA, .has .cetSs] (pure (.cet .saveprevssp)),  -- SAVEPREVSSP
   op 0x0F01 [.only64, .mandatory .pF3, .modrm 0xEC, .has .uintr] (pure (.uintr .uiret)),  -- UIRET
   op 0x0F01 [.only64, .mandatory .pF3, .modrm 0xED, .has .uintr]  -- TESTUI
     (pure (.uintr .testui)),
   op 0x0F01 [.mandatory .np, .modrm 0xEE, .has .pku] (pure (.system .rdpkru)),  -- RDPKRU
   op 0x0F01 [.only64, .mandatory .pF3, .modrm 0xEE, .has .uintr] (pure (.uintr .clui)),  -- CLUI
   op 0x0F01 [.mandatory .np, .modrm 0xEF, .has .pku] (pure (.system .wrpkru)),  -- WRPKRU
   op 0x0F01 [.only64, .mandatory .pF3, .modrm 0xEF, .has .uintr] (pure (.uintr .stui)),  -- STUI
   op 0x0F01 [.only64, .modrm 0xF8] (pure (.privileged .swapgs)),  -- SWAPGS
   op 0x0F01 [.modrm 0xF9, .has .rdtscp] (pure (.system .rdtscp)),  -- RDTSCP
   op 0x0F01 [.mandatory .pF3, .modrm 0xFA, .has .mcommit] (pure (.cache .mcommit)),  -- MCOMMIT
   op 0x0F01 [.mandatory .np, .modrm 0xFA, .has .monitorx] do  -- MONITORX
     return .wait (.monitorx (← dataSeg) (← addressSize)),
   op 0x0F01 [.mandatory .np, .modrm 0xFB, .has .monitorx] (pure (.wait .mwaitx)),  -- MWAITX
   op 0x0F01 [.noRep, .modrm 0xFC, .has .clzero] do  -- CLZERO
     return .cache (.clzero (← dataSeg) (← addressSize)),
   op 0x0F01 [.noRep, .modrm 0xFD, .has .rdpru] (pure (.system .rdpru)),  -- RDPRU
   op 0x0F01 [.only64, .mandatory .pF3, .modrm 0xFD, .has .rmpquery]  -- RMPQUERY
     (pure (.confidential (.snp .rmpquery))),
   op 0x0F01 [.only64, .mandatory .pF2, .modrm 0xFD, .has .rmpread]  -- RMPREAD
     (pure (.confidential (.snp .rmpread))),
   op 0x0F01 [.mandatory .np, .modrm 0xFE, .has .invlpgb] do  -- INVLPGB
     return .privileged (.invlpgb (← addressSize)),
   op 0x0F01 [.only64, .mandatory .pF3, .modrm 0xFE, .has .snp]  -- RMPADJUST
     (pure (.confidential (.snp .rmpadjust))),
   op 0x0F01 [.not64, .locked, .mandatory .pF2, .modrm 0xFE, .has .snp] do  -- RMPUPDATE
     amdMayIgnore .lockedRmpupdate .lock
     return .confidential (.snp .rmpupdate),
   op 0x0F01 [.mandatory .pF2, .modrm 0xFE, .has .snp]  -- RMPUPDATE
     (pure (.confidential (.snp .rmpupdate))),
   op 0x0F01 [.mandatory .np, .modrm 0xFF, .has .invlpgb] (pure (.privileged .tlbsync)),  -- TLBSYNC
   op 0x0F01 [.only64, .mandatory .pF3, .modrm 0xFF, .has .snp]  -- PSMASH
     (pure (.confidential (.snp .psmash))),
   op 0x0F01 [.mandatory .pF2, .modrm 0xFF, .has .snp] do  -- PVALIDATE
     return .confidential (.pvalidate (← dataSeg) (← addressSize)),
   op 0x0F02 [] do return .segment (.lar (← opSize) (← regGpr) (← rm)),  -- LAR
   op 0x0F03 [] do return .segment (.lsl (← opSize) (← regGpr) (← rm)),  -- LSL
   op 0x0F05 [.only64] (pure (.far .syscall)),  -- SYSCALL
   op 0x0F05 [.amd] (pure (.far .syscall)),  -- SYSCALL
   op 0x0F06 [] (pure (.privileged .clts)),  -- CLTS
   op 0x0F07 [.only64] do return .privileged (.sysret (← opSize32or64)),  -- SYSRET
   op 0x0F07 [.amd, .not64] (pure (.privileged (.sysret .b32))),  -- SYSRET
   op 0x0F08 [] (pure (.privileged .invd)),  -- INVD
   op 0x0F09 [.mandatory .pF2, .has .wbnoinvd] (pure (.privileged .repneWbinvd)),  -- WBINVD
   op 0x0F09 [.mandatory .pF3, .has .wbnoinvd] (pure (.privileged .wbnoinvd)),  -- WBNOINVD
   op 0x0F09 [] (pure (.privileged .wbinvd)),  -- WBINVD
   op 0x0F0B [] (pure (.move .ud2)),  -- UD2
   op 0x0F0D [.memory, .digit 1] do return .cache (.prefetch .w (← mem)),  -- PREFETCHW
   op 0x0F0D [.memory, .digit 3] do return .cache (.prefetch .w (← mem)),  -- PREFETCHW
   -- AMD refuses the register form.
   op 0x0F0D [.amd, .register] (pure (.move .ud2)),
   op 0x0F0D [.memory] do return .cache (.prefetch .none (← mem)),  -- PREFETCH
   op 0x0F0D [.register] (ignoringOperand (.move .nop))]  -- NOP

def row0F1x : List Line :=
  [vector .np 0x0F10 [sse [.sse], vexAvx, evex [] .w0 .fullMem] do  -- MOVUPS
     return .simdMove (.mov .unaligned .single (← form masking) (← vecReg) (← vecMem)),
   vector .p66 0x0F10 [sse [.sse2], vexAvx, evex [] .w1 .fullMem] do  -- MOVUPD
     return .simdMove (.mov .unaligned .double (← form masking) (← vecReg) (← vecMem)),
   given [.register] <| vector .pF3 0x0F10 [sse [.sse], vexAvx, evexScalar32] do  -- MOVSS
     return .simdMove (.movScalar .b32 (← merged masking vecReg vecRm)),
   given [.memory] <| vector .pF3 0x0F10 [sse [.sse], vexAvx, evexScalar32] do  -- MOVSS
     return .simdMove (.movScalarLoad .b32 (← scalarForm masking) (← vecReg) (← mem)),
   given [.register] <| vector .pF2 0x0F10 [sse [.sse2], vexAvx, evexScalar64] do  -- MOVSD
     return .simdMove (.movScalar .b64 (← merged masking vecReg vecRm)),
   given [.memory] <| vector .pF2 0x0F10 [sse [.sse2], vexAvx, evexScalar64] do  -- MOVSD
     return .simdMove (.movScalarLoad .b64 (← scalarForm masking) (← vecReg) (← mem)),
   given [.register] <| vector .np 0x0F11 [sse [.sse], vexAvx, evex [] .w0 .fullMem] do  -- MOVUPS
     return .simdMove (.mov .unaligned .single (← form masking) (← vecRm) (.reg (← vecReg))),
   given [.memory] <| vector .np 0x0F11 [sse [.sse], vexAvx, evex [] .w0 .fullMem] do  -- MOVUPS
     return .simdMove (.movStore .unaligned .single (← form mergeMask) (← mem) (← vecReg)),
   given [.register] <| vector .p66 0x0F11 [sse [.sse2], vexAvx, evex [] .w1 .fullMem] do  -- MOVUPD
     return .simdMove (.mov .unaligned .double (← form masking) (← vecRm) (.reg (← vecReg))),
   given [.memory] <| vector .p66 0x0F11 [sse [.sse2], vexAvx, evex [] .w1 .fullMem] do  -- MOVUPD
     return .simdMove (.movStore .unaligned .double (← form mergeMask) (← mem) (← vecReg)),
   given [.register] <| vector .pF3 0x0F11 [sse [.sse], vexAvx, evexScalar32] do  -- MOVSS
     return .simdMove (.movScalar .b32 (← merged masking vecRm vecReg)),
   given [.memory] <| vector .pF3 0x0F11 [sse [.sse], vexAvx, evexScalar32] do  -- MOVSS
     return .simdMove (.movScalarStore .b32 (← scalarForm mergeMask) (← mem) (← vecReg)),
   given [.register] <| vector .pF2 0x0F11 [sse [.sse2], vexAvx, evexScalar64] do  -- MOVSD
     return .simdMove (.movScalar .b64 (← merged masking vecRm vecReg)),
   given [.memory] <| vector .pF2 0x0F11 [sse [.sse2], vexAvx, evexScalar64] do  -- MOVSD
     return .simdMove (.movScalarStore .b64 (← scalarForm mergeMask) (← mem) (← vecReg)),
   vector .np 0x0F12 [sse [.sse], vexAvx128, evex128 [] .w0 (.bytes 8)] do  -- MOVLPS MOVHLPS
     return .simdMove (.movHalf .single .low (← mergeInto vecMem)),
   given [.memory] <| vector .p66 0x0F12  -- MOVLPD
       [sse [.sse2], vexAvx128, evex128 [] .w1 (.bytes 8)] do
     return .simdMove (.movHalf .double .low (← mergeInto vecMem)),
   vector .pF3 0x0F12 [sse [.sse3], vexAvx, evex [] .w0 .fullMem] do  -- MOVSLDUP
     return .simdMove (.duplicateHalf .low (← unary vecMem)),
   vector .pF2 0x0F12 [sse [.sse3], vexAvx, evex [] .w1 .movddup] do  -- MOVDDUP
     return .simdMove (.movddup (← unary vecMem)),
   vector .np 0x0F13 [sse [.sse], vexAvx128, evex128 [] .w0 (.bytes 8)] do  -- MOVLPS
     return .simdMove (.movHalfStore .single .low (← encoding) (← mem) (← vecReg)),
   vector .p66 0x0F13 [sse [.sse2], vexAvx128, evex128 [] .w1 (.bytes 8)] do  -- MOVLPD
     return .simdMove (.movHalfStore .double .low (← encoding) (← mem) (← vecReg)),
   vector .np 0x0F14 [sse [.sse], vexAvx, evex32] do  -- UNPCKLPS
     return .simdShuffle (.unpck .low .single (.vec (← packed vecSource))),
   vector .p66 0x0F14 [sse [.sse2], vexAvx, evex64] do  -- UNPCKLPD
     return .simdShuffle (.unpck .low .double (.vec (← packed vecSource))),
   vector .np 0x0F15 [sse [.sse], vexAvx, evex32] do  -- UNPCKHPS
     return .simdShuffle (.unpck .high .single (.vec (← packed vecSource))),
   vector .p66 0x0F15 [sse [.sse2], vexAvx, evex64] do  -- UNPCKHPD
     return .simdShuffle (.unpck .high .double (.vec (← packed vecSource))),
   vector .np 0x0F16 [sse [.sse], vexAvx128, evex128 [] .w0 (.bytes 8)] do  -- MOVHPS MOVLHPS
     return .simdMove (.movHalf .single .high (← mergeInto vecMem)),
   given [.memory] <| vector .p66 0x0F16  -- MOVHPD
       [sse [.sse2], vexAvx128, evex128 [] .w1 (.bytes 8)] do
     return .simdMove (.movHalf .double .high (← mergeInto vecMem)),
   vector .pF3 0x0F16 [sse [.sse3], vexAvx, evex [] .w0 .fullMem] do  -- MOVSHDUP
     return .simdMove (.duplicateHalf .high (← unary vecMem)),
   vector .np 0x0F17 [sse [.sse], vexAvx128, evex128 [] .w0 (.bytes 8)] do  -- MOVHPS
     return .simdMove (.movHalfStore .single .high (← encoding) (← mem) (← vecReg)),
   vector .p66 0x0F17 [sse [.sse2], vexAvx128, evex128 [] .w1 (.bytes 8)] do  -- MOVHPD
     return .simdMove (.movHalfStore .double .high (← encoding) (← mem) (← vecReg)),
   op 0x0F18 [.memory, .digit 0] do return .cache (.prefetch .nta (← mem)),  -- PREFETCHNTA
   op 0x0F18 [.memory, .digit 1] do return .cache (.prefetch .t0 (← mem)),  -- PREFETCHT0
   op 0x0F18 [.memory, .digit 2] do return .cache (.prefetch .t1 (← mem)),  -- PREFETCHT1
   op 0x0F18 [.memory, .digit 3] do return .cache (.prefetch .t2 (← mem)),  -- PREFETCHT2
   op 0x0F18 [.memory, .digit 4, .has .movrs] do  -- PREFETCHRST2
     return .cache (.prefetch .rst2 (← mem)),
   op 0x0F18 [.memory, .digit 6] do return .cache (.prefetch .it1 (← mem)),  -- PREFETCHIT1
   op 0x0F18 [.memory, .digit 7] do return .cache (.prefetch .it0 (← mem)),  -- PREFETCHIT0
   op 0x0F1C [.mandatory .np, .memory, .digit 0, .has .cldemote] do  -- CLDEMOTE
     return .cache (.cldemote (← mem)),
   op 0x0F1E [.mandatory .pF3, .register, .digit 1] do  -- RDSSP
     return .cet (.rdssp (← opSize32or64) (← rmGpr)),
   op 0x0F1E [.mandatory .pF3, .modrm 0xFA] (pure (.cet .endbr64)),  -- ENDBR64
   op 0x0F1E [.mandatory .pF3, .modrm 0xFB] (pure (.cet .endbr32)),  -- ENDBR32
   -- What 0F 18 to 0F 1F mean when no line above claims them.
   ops 0x0F18 8 [] (ignoringOperand (.move .nop))]  -- NOP

def row0F2x : List Line :=
  [op 0x0F20 [] do return .privileged (.movFromCr (← rmGpr) (← controlReg)),  -- MOV
   op 0x0F21 [] do return .privileged (.movFromDr (← rmGpr) (← debugReg)),  -- MOV
   op 0x0F22 [] do return .privileged (.movToCr (← controlReg) (← rmGpr)),  -- MOV
   op 0x0F23 [] do return .privileged (.movToDr (← debugReg) (← rmGpr)),  -- MOV
   vector .np 0x0F28 [sse [.sse], vexAvx, evex [] .w0 .fullMem] do  -- MOVAPS
     return .simdMove (.mov .aligned .single (← form masking) (← vecReg) (← vecMem)),
   vector .p66 0x0F28 [sse [.sse2], vexAvx, evex [] .w1 .fullMem] do  -- MOVAPD
     return .simdMove (.mov .aligned .double (← form masking) (← vecReg) (← vecMem)),
   given [.register] <| vector .np 0x0F29 [sse [.sse], vexAvx, evex [] .w0 .fullMem] do  -- MOVAPS
     return .simdMove (.mov .aligned .single (← form masking) (← vecRm) (.reg (← vecReg))),
   given [.memory] <| vector .np 0x0F29 [sse [.sse], vexAvx, evex [] .w0 .fullMem] do  -- MOVAPS
     return .simdMove (.movStore .aligned .single (← form mergeMask) (← mem) (← vecReg)),
   given [.register] <| vector .p66 0x0F29 [sse [.sse2], vexAvx, evex [] .w1 .fullMem] do  -- MOVAPD
     return .simdMove (.mov .aligned .double (← form masking) (← vecRm) (.reg (← vecReg))),
   given [.memory] <| vector .p66 0x0F29 [sse [.sse2], vexAvx, evex [] .w1 .fullMem] do  -- MOVAPD
     return .simdMove (.movStore .aligned .double (← form mergeMask) (← mem) (← vecReg)),
   vector .np 0x0F2A [sse [.sse]] do  -- CVTPI2PS
     return .simdConvert (.fromMmx .single (← vecReg) (← mmxMem)),
   vector .p66 0x0F2A [sse [.sse2]] do  -- CVTPI2PD
     return .simdConvert (.fromMmx .double (← vecReg) (← mmxMem)),
   vector .pF3 0x0F2A  -- CVTSI2SS
       [sse [.sse], vexAvx, evexScalar [] .size32 (.bytes 4), evexScalar [] .size64 (.bytes 8)] do
     return .simdConvert (← convertFromGpr .signed .single),
   vector .pF2 0x0F2A  -- CVTSI2SD
       [sse [.sse2], vexAvx, evexScalar [] .size32 (.bytes 4), evexScalar [] .size64 (.bytes 8)] do
     return .simdConvert (← convertFromGpr .signed .double),
   vector .np 0x0F2B [sse [.sse], vexAvx, evex [] .w0 .fullMem] do  -- MOVNTPS
     return .simdMove (.movntp .single (← form (pure ())) (← mem) (← vecReg)),
   vector .p66 0x0F2B [sse [.sse2], vexAvx, evex [] .w1 .fullMem] do  -- MOVNTPD
     return .simdMove (.movntp .double (← form (pure ())) (← mem) (← vecReg)),
   vector .pF3 0x0F2B [sse [.sse4a]] do  -- MOVNTSS
     return .simdMove (.movntScalar .b32 (← mem) (← vecReg)),
   vector .pF2 0x0F2B [sse [.sse4a]] do  -- MOVNTSD
     return .simdMove (.movntScalar .b64 (← mem) (← vecReg)),
   vector .np 0x0F2C [sse [.sse]] do  -- CVTTPS2PI
     return .simdConvert (.toMmx .truncated .single (← mmxReg) (← vecMem)),
   vector .p66 0x0F2C [sse [.sse2]] do  -- CVTTPD2PI
     return .simdConvert (.toMmx .truncated .double (← mmxReg) (← vecMem)),
   vector .pF3 0x0F2C [sse [.sse], vexAvx, evexScalar [] .wig (.bytes 4)] do  -- CVTTSS2SI
     return .simdConvert
       (.toGpr .truncated .single .signed (← opSize32or64) (← regGpr) (← scalarSource sae)),
   vector .pF2 0x0F2C [sse [.sse2], vexAvx, evexScalar [] .wig (.bytes 8)] do  -- CVTTSD2SI
     return .simdConvert
       (.toGpr .truncated .double .signed (← opSize32or64) (← regGpr) (← scalarSource sae)),
   vector .np 0x0F2D [sse [.sse]] do  -- CVTPS2PI
     return .simdConvert (.toMmx .rounded .single (← mmxReg) (← vecMem)),
   vector .p66 0x0F2D [sse [.sse2]] do  -- CVTPD2PI
     return .simdConvert (.toMmx .rounded .double (← mmxReg) (← vecMem)),
   vector .pF3 0x0F2D [sse [.sse], vexAvx, evexScalar [] .wig (.bytes 4)] do  -- CVTSS2SI
     return .simdConvert
       (.toGpr .rounded .single .signed (← opSize32or64) (← regGpr) (← scalarSource er)),
   vector .pF2 0x0F2D [sse [.sse2], vexAvx, evexScalar [] .wig (.bytes 8)] do  -- CVTSD2SI
     return .simdConvert
       (.toGpr .rounded .double .signed (← opSize32or64) (← regGpr) (← scalarSource er)),
   vector .np 0x0F2E [sse [.sse], vexAvx, evexScalar32] do  -- UCOMISS
     return .simdFloat (.comis .quiet .single (← vecReg) (← scalarSource sae)),
   vector .p66 0x0F2E [sse [.sse2], vexAvx, evexScalar64] do  -- UCOMISD
     return .simdFloat (.comis .quiet .double (← vecReg) (← scalarSource sae)),
   vector .pF3 0x0F2E [evexWhen .avx10v2 .w0 (.bytes 4)] do  -- VUCOMXSS
     checkComxLength
     return .simdFloat (.vcomx .quiet .single (← vecReg) (← floatScalar sae)),
   vector .pF2 0x0F2E [evexWhen .avx10v2 .w1 (.bytes 8)] do  -- VUCOMXSD
     checkComxLength
     return .simdFloat (.vcomx .quiet .double (← vecReg) (← floatScalar sae)),
   vector .np 0x0F2F [sse [.sse], vexAvx, evexScalar32] do  -- COMISS
     return .simdFloat (.comis .signaling .single (← vecReg) (← scalarSource sae)),
   vector .p66 0x0F2F [sse [.sse2], vexAvx, evexScalar64] do  -- COMISD
     return .simdFloat (.comis .signaling .double (← vecReg) (← scalarSource sae)),
   vector .pF3 0x0F2F [evexWhen .avx10v2 .w0 (.bytes 4)] do  -- VCOMXSS
     checkComxLength
     return .simdFloat (.vcomx .signaling .single (← vecReg) (← floatScalar sae)),
   vector .pF2 0x0F2F [evexWhen .avx10v2 .w1 (.bytes 8)] do  -- VCOMXSD
     checkComxLength
     return .simdFloat (.vcomx .signaling .double (← vecReg) (← floatScalar sae))]

def row0F3x : List Line :=
  [op 0x0F30 [] (pure (.privileged .wrmsr)),  -- WRMSR
   op 0x0F31 [] (pure (.system .rdtsc)),  -- RDTSC
   op 0x0F32 [] (pure (.privileged .rdmsr)),  -- RDMSR
   op 0x0F33 [] (pure (.system .rdpmc)),  -- RDPMC
   op 0x0F34 [.has .sep] (pure (.far .sysenter)),  -- SYSENTER
   op 0x0F35 [.has .sep] do return .privileged (.sysexit (← opSize32or64)),  -- SYSEXIT
   op 0x0F37 [.mandatory .np, .has .smx] (pure (.confidential .getsec))]  -- GETSEC

def row0F4x : List Line :=
  [ops 0x0F40 16 [.has .cmov] do  -- CMOVcc
     return .move (.cmovcc (← cond) (← opSize) (.inPlace (← regGpr)) (← rm)),
   vector .np 0x0F41 [vex256 [.avx512f] .w0] do  -- KANDW
     return .opmask (.binary .kand .b16 (← maskReg) (← vvvvMask) (← maskRm)),
   vector .np 0x0F41 [vex256 [.avx512bw] .w1] do  -- KANDQ
     return .opmask (.binary .kand .b64 (← maskReg) (← vvvvMask) (← maskRm)),
   vector .p66 0x0F41 [vex256 [.avx512dq] .w0] do  -- KANDB
     return .opmask (.binary .kand .b8 (← maskReg) (← vvvvMask) (← maskRm)),
   vector .p66 0x0F41 [vex256 [.avx512bw] .w1] do  -- KANDD
     return .opmask (.binary .kand .b32 (← maskReg) (← vvvvMask) (← maskRm)),
   vector .np 0x0F42 [vex256 [.avx512f] .w0] do  -- KANDNW
     return .opmask (.binary .kandn .b16 (← maskReg) (← vvvvMask) (← maskRm)),
   vector .np 0x0F42 [vex256 [.avx512bw] .w1] do  -- KANDNQ
     return .opmask (.binary .kandn .b64 (← maskReg) (← vvvvMask) (← maskRm)),
   vector .p66 0x0F42 [vex256 [.avx512dq] .w0] do  -- KANDNB
     return .opmask (.binary .kandn .b8 (← maskReg) (← vvvvMask) (← maskRm)),
   vector .p66 0x0F42 [vex256 [.avx512bw] .w1] do  -- KANDND
     return .opmask (.binary .kandn .b32 (← maskReg) (← vvvvMask) (← maskRm)),
   vector .np 0x0F44 [vex128 [.avx512f] .w0] do  -- KNOTW
     return .opmask (.knot .b16 (← maskReg) (← maskRm)),
   vector .np 0x0F44 [vex128 [.avx512bw] .w1] do  -- KNOTQ
     return .opmask (.knot .b64 (← maskReg) (← maskRm)),
   vector .p66 0x0F44 [vex128 [.avx512dq] .w0] do  -- KNOTB
     return .opmask (.knot .b8 (← maskReg) (← maskRm)),
   vector .p66 0x0F44 [vex128 [.avx512bw] .w1] do  -- KNOTD
     return .opmask (.knot .b32 (← maskReg) (← maskRm)),
   vector .np 0x0F45 [vex256 [.avx512f] .w0] do  -- KORW
     return .opmask (.binary .kor .b16 (← maskReg) (← vvvvMask) (← maskRm)),
   vector .np 0x0F45 [vex256 [.avx512bw] .w1] do  -- KORQ
     return .opmask (.binary .kor .b64 (← maskReg) (← vvvvMask) (← maskRm)),
   vector .p66 0x0F45 [vex256 [.avx512dq] .w0] do  -- KORB
     return .opmask (.binary .kor .b8 (← maskReg) (← vvvvMask) (← maskRm)),
   vector .p66 0x0F45 [vex256 [.avx512bw] .w1] do  -- KORD
     return .opmask (.binary .kor .b32 (← maskReg) (← vvvvMask) (← maskRm)),
   vector .np 0x0F46 [vex256 [.avx512f] .w0] do  -- KXNORW
     return .opmask (.binary .kxnor .b16 (← maskReg) (← vvvvMask) (← maskRm)),
   vector .np 0x0F46 [vex256 [.avx512bw] .w1] do  -- KXNORQ
     return .opmask (.binary .kxnor .b64 (← maskReg) (← vvvvMask) (← maskRm)),
   vector .p66 0x0F46 [vex256 [.avx512dq] .w0] do  -- KXNORB
     return .opmask (.binary .kxnor .b8 (← maskReg) (← vvvvMask) (← maskRm)),
   vector .p66 0x0F46 [vex256 [.avx512bw] .w1] do  -- KXNORD
     return .opmask (.binary .kxnor .b32 (← maskReg) (← vvvvMask) (← maskRm)),
   vector .np 0x0F47 [vex256 [.avx512f] .w0] do  -- KXORW
     return .opmask (.binary .kxor .b16 (← maskReg) (← vvvvMask) (← maskRm)),
   vector .np 0x0F47 [vex256 [.avx512bw] .w1] do  -- KXORQ
     return .opmask (.binary .kxor .b64 (← maskReg) (← vvvvMask) (← maskRm)),
   vector .p66 0x0F47 [vex256 [.avx512dq] .w0] do  -- KXORB
     return .opmask (.binary .kxor .b8 (← maskReg) (← vvvvMask) (← maskRm)),
   vector .p66 0x0F47 [vex256 [.avx512bw] .w1] do  -- KXORD
     return .opmask (.binary .kxor .b32 (← maskReg) (← vvvvMask) (← maskRm)),
   vector .np 0x0F4A [vex256 [.avx512dq] .w0] do  -- KADDW
     return .opmask (.binary .kadd .b16 (← maskReg) (← vvvvMask) (← maskRm)),
   vector .np 0x0F4A [vex256 [.avx512bw] .w1] do  -- KADDQ
     return .opmask (.binary .kadd .b64 (← maskReg) (← vvvvMask) (← maskRm)),
   vector .p66 0x0F4A [vex256 [.avx512dq] .w0] do  -- KADDB
     return .opmask (.binary .kadd .b8 (← maskReg) (← vvvvMask) (← maskRm)),
   vector .p66 0x0F4A [vex256 [.avx512bw] .w1] do  -- KADDD
     return .opmask (.binary .kadd .b32 (← maskReg) (← vvvvMask) (← maskRm)),
   vector .np 0x0F4B [vex256 [.avx512bw] .w0] do  -- KUNPCKWD
     return .opmask (.kunpck .b16 (← maskReg) (← vvvvMask) (← maskRm)),
   vector .np 0x0F4B [vex256 [.avx512bw] .w1] do  -- KUNPCKDQ
     return .opmask (.kunpck .b32 (← maskReg) (← vvvvMask) (← maskRm)),
   vector .p66 0x0F4B [vex256 [.avx512f] .w0] do  -- KUNPCKBW
     return .opmask (.kunpck .b8 (← maskReg) (← vvvvMask) (← maskRm))]

def row0F5x : List Line :=
  [vector .np 0x0F50 [sse [.sse], vexAvx] do  -- MOVMSKPS
     return .simdMove (.movmsk .b32 (← form invalid) (← regGpr) (← vecRm)),
   vector .p66 0x0F50 [sse [.sse2], vexAvx] do  -- MOVMSKPD
     return .simdMove (.movmsk .b64 (← form invalid) (← regGpr) (← vecRm)),
   vector .np 0x0F51 [sse [.sse], vexAvx, evex32] do  -- SQRTPS
     return .simdFloat (.sqrtPacked .single (← unary (floatSource er))),
   vector .p66 0x0F51 [sse [.sse2], vexAvx, evex64] do  -- SQRTPD
     return .simdFloat (.sqrtPacked .double (← unary (floatSource er))),
   vector .pF3 0x0F51 [sse [.sse], vexAvx, evexScalar32] do  -- SQRTSS
     return .simdFloat (.sqrtScalar .single (← scalar (floatScalar er))),
   vector .pF2 0x0F51 [sse [.sse2], vexAvx, evexScalar64] do  -- SQRTSD
     return .simdFloat (.sqrtScalar .double (← scalar (floatScalar er))),
   vector .np 0x0F52 [sse [.sse], vexAvx] do  -- RSQRTPS
     return .simdMath (.estimatePacked .rsqrt (← unary invalid)),
   vector .pF3 0x0F52 [sse [.sse], vexAvx] do  -- RSQRTSS
     return .simdMath (.estimateScalar .rsqrt (← scalar invalid)),
   vector .np 0x0F53 [sse [.sse], vexAvx] do  -- RCPPS
     return .simdMath (.estimatePacked .rcp (← unary invalid)),
   vector .pF3 0x0F53 [sse [.sse], vexAvx] do  -- RCPSS
     return .simdMath (.estimateScalar .rcp (← scalar invalid)),
   vector .np 0x0F54 [sse [.sse], vexAvx, evex [.avx512dq] .w0 (.full 4)] do  -- ANDPS
     return .simdInt (.floatLogic .and .single (← packed vecSource)),
   vector .p66 0x0F54 [sse [.sse2], vexAvx, evex [.avx512dq] .w1 (.full 8)] do  -- ANDPD
     return .simdInt (.floatLogic .and .double (← packed vecSource)),
   vector .np 0x0F55 [sse [.sse], vexAvx, evex [.avx512dq] .w0 (.full 4)] do  -- ANDNPS
     return .simdInt (.floatLogic .andn .single (← packed vecSource)),
   vector .p66 0x0F55 [sse [.sse2], vexAvx, evex [.avx512dq] .w1 (.full 8)] do  -- ANDNPD
     return .simdInt (.floatLogic .andn .double (← packed vecSource)),
   vector .np 0x0F56 [sse [.sse], vexAvx, evex [.avx512dq] .w0 (.full 4)] do  -- ORPS
     return .simdInt (.floatLogic .or .single (← packed vecSource)),
   vector .p66 0x0F56 [sse [.sse2], vexAvx, evex [.avx512dq] .w1 (.full 8)] do  -- ORPD
     return .simdInt (.floatLogic .or .double (← packed vecSource)),
   vector .np 0x0F57 [sse [.sse], vexAvx, evex [.avx512dq] .w0 (.full 4)] do  -- XORPS
     return .simdInt (.floatLogic .xor .single (← packed vecSource)),
   vector .p66 0x0F57 [sse [.sse2], vexAvx, evex [.avx512dq] .w1 (.full 8)] do  -- XORPD
     return .simdInt (.floatLogic .xor .double (← packed vecSource)),
   vector .np 0x0F58 [sse [.sse], vexAvx, evex32] do  -- ADDPS
     return .simdFloat (.packed .add .single (← packed (floatSource er))),
   vector .p66 0x0F58 [sse [.sse2], vexAvx, evex64] do  -- ADDPD
     return .simdFloat (.packed .add .double (← packed (floatSource er))),
   vector .pF3 0x0F58 [sse [.sse], vexAvx, evexScalar32] do  -- ADDSS
     return .simdFloat (.scalar .add .single (← scalar (floatScalar er))),
   vector .pF2 0x0F58 [sse [.sse2], vexAvx, evexScalar64] do  -- ADDSD
     return .simdFloat (.scalar .add .double (← scalar (floatScalar er))),
   vector .np 0x0F59 [sse [.sse], vexAvx, evex32] do  -- MULPS
     return .simdFloat (.packed .mul .single (← packed (floatSource er))),
   vector .p66 0x0F59 [sse [.sse2], vexAvx, evex64] do  -- MULPD
     return .simdFloat (.packed .mul .double (← packed (floatSource er))),
   vector .pF3 0x0F59 [sse [.sse], vexAvx, evexScalar32] do  -- MULSS
     return .simdFloat (.scalar .mul .single (← scalar (floatScalar er))),
   vector .pF2 0x0F59 [sse [.sse2], vexAvx, evexScalar64] do  -- MULSD
     return .simdFloat (.scalar .mul .double (← scalar (floatScalar er))),
   vector .np 0x0F5A [sse [.sse2], vexAvx, evex [] .w0 (.half 4)] do  -- CVTPS2PD
     return .simdConvert (.packed (.float .single .double) (← unary (floatSource sae))),
   vector .p66 0x0F5A [sse [.sse2], vexAvx, evex64] do  -- CVTPD2PS
     return .simdConvert (.packed (.float .double .single) (← unary (floatSource er))),
   vector .pF3 0x0F5A [sse [.sse2], vexAvx, evexScalar32] do  -- CVTSS2SD
     return .simdConvert (.scalar .single .double (← scalar (floatScalar sae))),
   vector .pF2 0x0F5A [sse [.sse2], vexAvx, evexScalar64] do  -- CVTSD2SS
     return .simdConvert (.scalar .double .single (← scalar (floatScalar er))),
   vector .np 0x0F5B [sse [.sse2], vexAvx, evex32] do  -- CVTDQ2PS
     return .simdConvert (.packed (.fromInt .signed .b32 .single) (← unary (floatSource er))),
   vector .np 0x0F5B [evex [.avx512dq] .w1 (.full 8)] do  -- VCVTQQ2PS
     return .simdConvert (.packed (.fromInt .signed .b64 .single) (← unary (floatSource er))),
   vector .p66 0x0F5B [sse [.sse2], vexAvx, evex32] do  -- CVTPS2DQ
     return .simdConvert
       (.packed (.toInt .rounded .single .signed .b32) (← unary (floatSource er))),
   vector .pF3 0x0F5B [sse [.sse2], vexAvx, evex32] do  -- CVTTPS2DQ
     return .simdConvert
       (.packed (.toInt .truncated .single .signed .b32) (← unary (floatSource sae))),
   vector .np 0x0F5C [sse [.sse], vexAvx, evex32] do  -- SUBPS
     return .simdFloat (.packed .sub .single (← packed (floatSource er))),
   vector .p66 0x0F5C [sse [.sse2], vexAvx, evex64] do  -- SUBPD
     return .simdFloat (.packed .sub .double (← packed (floatSource er))),
   vector .pF3 0x0F5C [sse [.sse], vexAvx, evexScalar32] do  -- SUBSS
     return .simdFloat (.scalar .sub .single (← scalar (floatScalar er))),
   vector .pF2 0x0F5C [sse [.sse2], vexAvx, evexScalar64] do  -- SUBSD
     return .simdFloat (.scalar .sub .double (← scalar (floatScalar er))),
   vector .np 0x0F5D [sse [.sse], vexAvx, evex32] do  -- MINPS
     return .simdFloat (.packed .min .single (← packed (floatSource sae))),
   vector .p66 0x0F5D [sse [.sse2], vexAvx, evex64] do  -- MINPD
     return .simdFloat (.packed .min .double (← packed (floatSource sae))),
   vector .pF3 0x0F5D [sse [.sse], vexAvx, evexScalar32] do  -- MINSS
     return .simdFloat (.scalar .min .single (← scalar (floatScalar sae))),
   vector .pF2 0x0F5D [sse [.sse2], vexAvx, evexScalar64] do  -- MINSD
     return .simdFloat (.scalar .min .double (← scalar (floatScalar sae))),
   vector .np 0x0F5E [sse [.sse], vexAvx, evex32] do  -- DIVPS
     return .simdFloat (.packed .div .single (← packed (floatSource er))),
   vector .p66 0x0F5E [sse [.sse2], vexAvx, evex64] do  -- DIVPD
     return .simdFloat (.packed .div .double (← packed (floatSource er))),
   vector .pF3 0x0F5E [sse [.sse], vexAvx, evexScalar32] do  -- DIVSS
     return .simdFloat (.scalar .div .single (← scalar (floatScalar er))),
   vector .pF2 0x0F5E [sse [.sse2], vexAvx, evexScalar64] do  -- DIVSD
     return .simdFloat (.scalar .div .double (← scalar (floatScalar er))),
   vector .np 0x0F5F [sse [.sse], vexAvx, evex32] do  -- MAXPS
     return .simdFloat (.packed .max .single (← packed (floatSource sae))),
   vector .p66 0x0F5F [sse [.sse2], vexAvx, evex64] do  -- MAXPD
     return .simdFloat (.packed .max .double (← packed (floatSource sae))),
   vector .pF3 0x0F5F [sse [.sse], vexAvx, evexScalar32] do  -- MAXSS
     return .simdFloat (.scalar .max .single (← scalar (floatScalar sae))),
   vector .pF2 0x0F5F [sse [.sse2], vexAvx, evexScalar64] do  -- MAXSD
     return .simdFloat (.scalar .max .double (← scalar (floatScalar sae)))]

def row0F6x : List Line :=
  [vector .p66 0x0F60 [sinceMmx, evexBw] do  -- PUNPCKLBW
     return .simdShuffle (.unpck .low .b8 (← orMmx (packed vecSource))),
   vector .p66 0x0F61 [sinceMmx, evexBw] do  -- PUNPCKLWD
     return .simdShuffle (.unpck .low .b16 (← orMmx (packed vecSource))),
   vector .p66 0x0F62 [sinceMmx, evex32] do  -- PUNPCKLDQ
     return .simdShuffle (.unpck .low .b32 (← orMmx (packed vecSource))),
   vector .p66 0x0F63 [sinceMmx, evexBw] do  -- PACKSSWB
     return .simdShuffle (.pack .signed .wb (← orMmx (packed vecSource))),
   vector .p66 0x0F64 [sinceMmx] do  -- PCMPGTB
     return .simdCompare (.pcmpgt .b8 (← orMmx (packed invalid))),
   vector .p66 0x0F64 [evexBw] do  -- VPCMPGTB
     return .simdCompare (.vpcmp .greater .b8 (← maskOperands vecSource)),
   vector .p66 0x0F65 [sinceMmx] do  -- PCMPGTW
     return .simdCompare (.pcmpgt .b16 (← orMmx (packed invalid))),
   vector .p66 0x0F65 [evexBw] do  -- VPCMPGTW
     return .simdCompare (.vpcmp .greater .b16 (← maskOperands vecSource)),
   vector .p66 0x0F66 [sinceMmx] do  -- PCMPGTD
     return .simdCompare (.pcmpgt .b32 (← orMmx (packed invalid))),
   vector .p66 0x0F66 [evex32] do  -- VPCMPGTD
     return .simdCompare (.vpcmp .greater .b32 (← maskOperands vecSource)),
   vector .p66 0x0F67 [sinceMmx, evexBw] do  -- PACKUSWB
     return .simdShuffle (.pack .unsigned .wb (← orMmx (packed vecSource))),
   vector .p66 0x0F68 [sinceMmx, evexBw] do  -- PUNPCKHBW
     return .simdShuffle (.unpck .high .b8 (← orMmx (packed vecSource))),
   vector .p66 0x0F69 [sinceMmx, evexBw] do  -- PUNPCKHWD
     return .simdShuffle (.unpck .high .b16 (← orMmx (packed vecSource))),
   vector .p66 0x0F6A [sinceMmx, evex32] do  -- PUNPCKHDQ
     return .simdShuffle (.unpck .high .b32 (← orMmx (packed vecSource))),
   vector .p66 0x0F6B [sinceMmx, evex [.avx512bw] .w0 (.full 4)] do  -- PACKSSDW
     return .simdShuffle (.pack .signed .dw (← orMmx (packed vecSource))),
   vector .p66 0x0F6C [sse [.sse2], vexInt .wig, evex64] do  -- PUNPCKLQDQ
     return .simdShuffle (.unpck .low .b64 (← orMmx (packed vecSource))),
   vector .p66 0x0F6D [sse [.sse2], vexInt .wig, evex64] do  -- PUNPCKHQDQ
     return .simdShuffle (.unpck .high .b64 (← orMmx (packed vecSource))),
   vector .np 0x0F6E [mmx [.mmx]] do  -- MOVD MOVQ
     return .mmxMove (.movFromInt (← opSize32or64) (← mmxReg) (← gprMem)),
   given [.w .size32] <| vector .p66 0x0F6E  -- MOVD
       [sse [.sse2], vexAvx128, evex128 [] .wig (.bytes 4)] do
     return .simdMove (.movFromInt (← encoding) .b32 (← vecReg) (← gprMem)),
   given [.w .size64] <| vector .p66 0x0F6E  -- MOVQ
       [sse [.sse2], vexAvx128, evex128 [] .wig (.bytes 8)] do
     return .simdMove (.movFromInt (← encoding) .b64 (← vecReg) (← gprMem)),
   given [.register] <| vector .np 0x0F6F [mmx [.mmx]] do  -- MOVQ
     return .mmxMove (.movq (← mmxReg) (← mmxRm)),
   given [.memory] <| vector .np 0x0F6F [mmx [.mmx]] do  -- MOVQ
     return .mmxMove (.movFromInt .b64 (← mmxReg) (← gprMem)),
   vector .p66 0x0F6F [evex [] .w0 .fullMem] do  -- VMOVDQA32
     return .simdMove (.mov .aligned .b32 (← form masking) (← vecReg) (← vecMem)),
   vector .p66 0x0F6F [sse [.sse2], vexAvx, evex [] .w1 .fullMem] do  -- MOVDQA VMOVDQA64
