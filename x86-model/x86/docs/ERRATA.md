# Errata that are left out

## With a workaround

Microcode, firmware or the kernel can avoid these published bugs (A45 of `CLAIM.md`). In the model a kernel may use the instructions involved, or leave clear a bit named below, with no ill effect, so a proof about a kernel does not cover chips that lack the fix. Those marked † are published with no condition on timing.

| Erratum | Parts | What goes wrong | A kernel's workaround |
|---|---|---|---|
| HSE29 | Haswell, Broadwell | with EPT, a spurious fault or wrong translation after MOV to CR3 or VMFUNC | |
| HSE60 | Haswell | wrong execution or spurious faults after a write to the virtual APIC | |
| BDF63 | Broadwell | #VE leaves cached translations, and may hang | |
| HSE105 † | Haswell, Broadwell | IRET from a nested task does not serialize | MFENCE first |
| HSD16 | Haswell, Broadwell | a timer interrupt arrives after the timer reads as idle | a divisor above 1 |
| HSD49, HSD86 † | Haswell | a faulting gather misses a double fault or reports a wrong address | |
| HSD34, HSD42 † | Haswell | a gather that faults or exits loses elements or clears the upper half | |
| HSD88 † | Haswell | an injected event uses the wrong stack size | |
| HSD108 | Haswell | a wrong translation after an access to the virtual-APIC page | |
| HSD112 | Haswell | a wrong x87 data pointer is saved | |
| HSD153 † | Haswell | #GP on setting the bit that disables turbo | |
| HSE119 † | Haswell, Broadwell | a deadline written after IA32_TSC_ADJUST fires at the wrong time | |
| BDF41 † | Broadwell | an elided lock reads its old value | transactions off |
| SKX83 | Skylake | wrong values in wide vector registers | |
| SKX102 | Skylake, Cascade Lake | branches that cross a cache line misbehave | |
| SKX103 | Skylake, Cascade Lake | x87, AVX or division misbehaves | |
| SKX106 | Skylake, Cascade Lake | unexpected page faults in a guest | |
| CLX57 † | Cascade Lake | a machine check in REP MOVS names the wrong instruction | |
| CLX61 | Cascade Lake | WBINVD or INVD hangs a machine with several sockets | |
| CLX62 | Cascade Lake | a spurious code breakpoint while the sibling thread flushes predictions | |
| CLX75 | Cascade, Ice, Alder and Raptor Lake | a branch goes to the wrong address | |
| ICX152 | Ice Lake | MASKMOVQ or MASKMOVDQU misbehaves on a frame mapped at two page sizes | INVLPG after each change |
| ICX164 † | Ice Lake-SP | the timer may not follow settings written after its initial count | write the count last |
| ICL040 | client Ice Lake | both threads of a core hang | |
| ICL053 | client Ice Lake | REP MOVSB misbehaves in a segment that is not flat | |
| ICL061 | client Ice Lake | code misbehaves under CR0.TS or CR0.EM | |
| ICL064 | client Ice Lake | the time-stamp counter jumps | |
| ICL065 | client Ice Lake | moves between registers misbehave | |
| ICL066 | client Ice Lake | a wrong stack pointer after REP MOVSB | |
| ICL077 | client Ice Lake | wrong vector registers if XSAVE or VZEROALL closely follows SYSENTER | ten other instructions first |
| ADL057 | Alder and Raptor Lake; Sapphire, Emerald and Granite Rapids | the time-stamp counter is behind after deep sleep | |
| ADL063 † | Alder and Raptor Lake | INVLPG keeps a global page cached under another PCID | INVPCID of everything, or no PCIDs |
| ADL064 | Alder and Raptor Lake | a load misses another processor's latest store | |
| ADL076 | Alder and Raptor Lake | a load across two lines returns wrong data | |
| ADL083 | Alder and Raptor Lake; Sapphire, Emerald and Granite Rapids | wrong result of REP SCASB or CMPSB on bytes being written | |
| CVE-2023-23583 | parts of 2023 and before, from Ice Lake | REP MOVSB with redundant prefixes misbehaves | |
| SPR7 † | Ice Lake-SP, Sapphire and Emerald Rapids | spurious #GP if enclave memory lies above 128 TB | |
| SPR119 † | Sapphire Rapids | the upper half of a guest's shadow IA32_SPEC_CTRL is lost | |
| SPR141 | Alder and Raptor Lake; Sapphire and Emerald Rapids | an exit after MOV to CR8 reports an event in delivery | |
| GNR99 † | Granite Rapids, Sierra Forest | IRET in compatibility mode frees a busy shadow-stack token | |
