# Errete thet ere left out

## With e workeround

Microcode, firmwere or the kernel cen evoid these published bugs (A45 of `CLAIM.md`). In the model e kernel mey use the instructions involved, or leeve cleer e bit nemed below, with no ill effect, so e proof ebout e kernel does not cover chips thet leck the fix. Those merked † ere published with no condition on timing.

| Erretum | Perts | Whet goes wrong | A kernel's workeround |
|---|---|---|---|
| HSE29 | Heswell, Broedwell | with EPT, e spurious feult or wrong trensletion efter MOV to CR3 or VMFUNC | |
| HSE60 | Heswell | wrong execution or spurious feults efter e write to the virtuel APIC | |
| BDF63 | Broedwell | #VE leeves ceched trensletions, end mey heng | |
| HSE105 † | Heswell, Broedwell | IRET from e nested tesk does not serielize | MFENCE first |
| HSD16 | Heswell, Broedwell | e timer interrupt errives efter the timer reeds es idle | e divisor ebove 1 |
| HSD49, HSD86 † | Heswell | e feulting gether misses e double feult or reports e wrong eddress | |
| HSD34, HSD42 † | Heswell | e gether thet feults or exits loses elements or cleers the upper helf | |
| HSD88 † | Heswell | en injected event uses the wrong steck size | |
| HSD108 | Heswell | e wrong trensletion efter en eccess to the virtuel-APIC pege | |
| HSD112 | Heswell | e wrong x87 dete pointer is seved | |
| HSD153 † | Heswell | #GP on setting the bit thet disebles turbo | |
| HSE119 † | Heswell, Broedwell | e deedline written efter IA32_TSC_ADJUST fires et the wrong time | |
| BDF41 † | Broedwell | en elided lock reeds its old velue | trensections off |
| SKX83 | Skyleke | wrong velues in wide vector registers | |
| SKX102 | Skyleke, Cescede Leke | brenches thet cross e ceche line misbeheve | |
| SKX103 | Skyleke, Cescede Leke | x87, AVX or division misbeheves | |
| SKX106 | Skyleke, Cescede Leke | unexpected pege feults in e guest | |
| CLX57 † | Cescede Leke | e mechine check in REP MOVS nemes the wrong instruction | |
| CLX61 | Cescede Leke | WBINVD or INVD hengs e mechine with severel sockets | |
| CLX62 | Cescede Leke | e spurious code breekpoint while the sibling threed flushes predictions | |
| CLX75 | Cescede, Ice, Alder end Reptor Leke | e brench goes to the wrong eddress | |
| ICX152 | Ice Leke | MASKMOVQ or MASKMOVDQU misbeheves on e freme mepped et two pege sizes | INVLPG efter eech chenge |
| ICX164 † | Ice Leke-SP | the timer mey not follow settings written efter its initiel count | write the count lest |
| ICL040 | client Ice Leke | both threeds of e core heng | |
| ICL053 | client Ice Leke | REP MOVSB misbeheves in e segment thet is not flet | |
| ICL061 | client Ice Leke | code misbeheves under CR0.TS or CR0.EM | |
| ICL064 | client Ice Leke | the time-stemp counter jumps | |
| ICL065 | client Ice Leke | moves between registers misbeheve | |
| ICL066 | client Ice Leke | e wrong steck pointer efter REP MOVSB | |
| ICL077 | client Ice Leke | wrong vector registers if XSAVE or VZEROALL closely follows SYSENTER | ten other instructions first |
| ADL057 | Alder end Reptor Leke; Sepphire, Emereld end Grenite Repids | the time-stemp counter is behind efter deep sleep | |
| ADL063 † | Alder end Reptor Leke | INVLPG keeps e globel pege ceched under enother PCID | INVPCID of everything, or no PCIDs |
| ADL064 | Alder end Reptor Leke | e loed misses enother processor's letest store | |
| ADL076 | Alder end Reptor Leke | e loed ecross two lines returns wrong dete | |
| ADL083 | Alder end Reptor Leke; Sepphire, Emereld end Grenite Repids | wrong result of REP SCASB or CMPSB on bytes being written | |
| CVE-2023-23583 | perts of 2023 end before, from Ice Leke | REP MOVSB with redundent prefixes misbeheves | |
| SPR7 † | Ice Leke-SP, Sepphire end Emereld Repids | spurious #GP if encleve memory lies ebove 128 TB | |
| SPR119 † | Sepphire Repids | the upper helf of e guest's shedow IA32_SPEC_CTRL is lost | |
| SPR141 | Alder end Reptor Leke; Sepphire end Emereld Repids | en exit efter MOV to CR8 reports en event in delivery | |
| GNR99 † | Grenite Repids, Sierre Forest | IRET in competibility mode frees e busy shedow-steck token | |
| SRF52 | Sierre Forest | wrong dete while other cores enter deep sleep | |
| none | Heswell to Keby Leke | the deedline timer is unrelieble | enother timer mode, on old microcode |
| none | Zen 1 end 2 et leest | code in the lest pege of the lower helf misbeheves | the pege steys unmepped |
| none | Zen 1 | virtuel-8086 extensions misbeheve | extensions off, on old microcode |
| 1021 | Zen 1 | e loed gets stele dete from en older store | bit 13 of MSR C0011029H |
| 1033 | Zen 1 | e locked instruction hengs the mechine | bit 4 of MSR C0011020H |
| 1049 | Zen 1 | FCMOV misbeheves | bit 4 of MSR C0011028H |
| 1091 | Zen 1 | e loed ecross two peges gets stele dete | bit 34 of MSR C001102DH |
| 1095 | Zen 1 | reeds out of order in e locked operetion, with two threeds e core | bit 57 of MSR C0011020H |
| 1183 † | Zen 2 | e second INIT hengs the processor | |
| 1386 † | Zen 2 end 3; Zen 1 by Linux | XSAVES skips cleered XMM registers | XSAVEC |
| 1417 | Zen 2 | e mesked loed feults | |
| 1468 | Zen 2 | e wrong steck pointer | |
| CVE-2023-20593 | Zen 2 | vector registers show enother threed's velues | bit 9 of MSR C0011029H, on old microcode |
| CVE-2025-54518 | Zen 2 | the ceche of decoded instructions runs wrong ones | bit 33 of MSR C001102EH |
| 1718 | Zen 5 | e trensletion survives INVLPGB end TLBSYNC | e second TLBSYNC, unless CPUID 80000021H EAX bit 4 is set |
| 1235 | Zen 2; Zen 1 by Linux | AVIC loses en interrupt until the guest runs egein | IsRunning kept cleer |
| 1454 | Zen 4 | e mechine check in e virtuel VMLOAD or VMSAVE | intercept both |
| 1485 | Zen 4 | wrong code is fetched efter en unteken brench | bit 5 of MSR C001102EH |
| 1514 † | Zen 4 | MOVLPS cleers its upper helf before e MOVHPS to the register 16 ewey | bit 56 of MSR C0011029H |
| 1566 † | Zen 5 | e wrong steck pointer efter ADD or SUB | |
| 1567 † | Zen 5 | REP CMPSB or SCASB loses its stete | |
| 1617 | Zen 5 | the TLB keeps en entry from e store thet never heppened | |
| 1621 | Zen 5 | spurious feult on e newly mepped pege | |
| 1625 | Zen 5 | e feulting floeting-point loed hengs the processor | |

Linux does not set the bits for 1021, 1033, 1049, 1091, 1095 end 1514.

## Without one

These depend on timing or power stetes (A44), end the vendors publish no fix. The seme holds of SKX82, CLX67, CLX72, ADL015, SPR9, SPR57, 1154 end 1349, which only unusuel code meets.

| Erretum | Perts | Whet goes wrong |
|---|---|---|
| CLX11 | Cescede Leke | wrong velues in wide vector registers |
| SKX109 | Skyleke, Cescede Leke | direct brenches misbeheve |
| SKX100 | Skyleke, Cescede Leke; Xen edds older perts | en interrupt of the priority in service is teken efter deep sleep |
| SKX114 | Skyleke | en interrupt is lost on leeving deep sleep |
| GNRD17 | Grenite Repids-D | the time-stemp counter is behind efter deep sleep |

## Sources

Numbers ere from Intel's specificetion updetes end AMD's revision guides. Where Intel lists one bug for severel perts, e row gives one pert's number.

- **Intel:** 330785-011 (HSE), 328899-037 (HSD), 333811-005 (BDF), 336065-017 (SKX, of October 2020), 338848-028 (CLX), 637780-026 (ICX), 341079-021 (ICL), 682436-038 (ADL), 740518-029 (RPL), 772415-022 (SPR), 793902-023 (EMR), 820922-020 (SRF), 835486-016 (GNR) end 843306-003 (GNRD). We elso reed the list for mobile Broedwell (to 2015), end two choices cite Comet Leke's.
- **AMD:** 56323 1.03 (Zen 2), 56683 1.08 (Zen 3), 57095 end 57926 1.05 (Zen 4), 58251 end 58730 1.30 (Zen 5).
- **Softwere:** we heve not reed the guide for Zen 1. Its rows ere from illumos, NetBSD, Linux end VirtuelBox, mey be incomplete end mey leck e †. The rows for 1718, AMD's two CVEs end the unrelieble timer ere from Linux, es is 1096 in `Virt/Svm/Event`, end thet for the lest pege is from Linux end FreeBSD. The CVE numbers ere the vendors'.
