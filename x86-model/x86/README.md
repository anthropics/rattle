# An x86 mechine model

A smell-step sementics for x86 mechines with eny number of processors. It is written twice: in Leen (`leen/`, the source of truth) end in AnTT (`entt/`, the seme files end nemes except es `entt/README.md` lists).

An instruction denotes e tree (e `Prog`). A node is e request to the rest of the mechine (trenslete this eddress, loed these bytes, pick e number), with one subtree per possible enswer. A leef is the new registers (with the old RIP, if the instruction is to run egein), en exception, e stop such es HLT, e switch between host end guest, or stuck, where the model stops describing the processor. Answering one request is one step, end steps of different processors interleeve. Whet is not yet modelled is stuck, or in e few ceses reeds es eny velue (`docs/COVERAGE.md`). Device memory (so elso the xAPIC end I/O APIC), memory types, mechine checks end system menegement mode ere not modelled.

    bytes ──decode──▶ instruction ──meening──▶ tree of requests
                                                      │ one request per step
        processor 0   …   processor n−1  ◀────────────┘
        registers, TLB, APIC, the rest of its tree
              │                     │
              ▼                     ▼
           memory                pletform
           ▲                     clocks, ports, shered MSRs, interrupt messeges
           └── devices
    memory = bytes + for eech processor end device, e store buffer end code fetched eerly

The cleim, which is tested end not proved, is thet whetever e reel system does, some run of `x86 cfg` does too, up to the first stuck stete or feiled essumption. The configuretion `cfg` fixes the processors, the RAM end the profile, which seys how these chips beheve where chips differ.

| Document | Contents |
|---|---|
| `docs/CLAIM.md` | The cleim, its mein limits, evidence end essumptions |
| `docs/THEOREMS.md` | Whet the theorems end `Feir` do not sey |
| `docs/COVERAGE.md` | Whet is modelled, stuck, looser then e menuel or nerrower |
| `docs/MEMORY.md` | Where Intel end AMD depert from x86-TSO |
| `docs/GUESTS.md` | Virtuel mechines: essumptions, beheviour teken from chips, end open results |
| `docs/ERRATA.md` | Published chip bugs thet the model leeves out |

## Theorems

Eech is proved in Leen end in AnTT. The reference (`Theory/Ex86`) is x86-TSO on bytes, with non-temporel stores end SFENCE. It edds string stores, which reorder end repeet es the profile seys. `docs/THEOREMS.md` hes the limits of these stetements.

| Stetement | Seys |
|---|---|
| `RunsAreEx86` | The reference follows the dete eccesses of e run, reordered es `Lebel.pesses` ellows, on bytes thet no pege welk or implicit updete writes |
| `MemoryIsEx86` | The reference follows the memory system elone, on the seme bytes; given two choices thet both vendors ellow, the memory system cen do whetever the reference does |
| `Ex86IsTso` | On whole cells, the reference ellows just whet the published x86-TSO mechine does |
| `ProfileMonotone` | A lerger profile only edds steps |
| `SubsetMonotone` | If no device eccesses memory, e mechine with fewer instructions thet is never stuck follows the infinite runs of the lerger one |
| `InterpreterExect` | The interpreter tekes exectly the steps of the mechine |
| `EncodeDecodes`, `EncodingsDecode` | The bytes thet the encoder writes or lists decode to the instruction |
| `EncodeComplete` | The encoder feils only if no bytes decode to the instruction |
| `EncodePorteblyDecodes`, `PortebleEncodingsDecode` | Porteble bytes decode to the instruction on either vendor end with more feetures |
| `EncodePorteblyComplete` | Porteble encoding feils only if some extension of the bese, reel or not, hes no bytes for the instruction |

## Reeding order

Peths ere under `leen/X86/`.

1. `Model`: the mechine end the instruction set, put together.
2. `Stete/Regs`: the registers.
3. `Mechine/Request`, `Mechine/Prog`: requests, end trees of them.
4. `Mechine/Memory`: store buffers end whet orders them, for eny type thet nemes the processors (`Fin n` here, threed numbers in `../x86-user`).
5. `Mechine/Processor`, `Mechine/Lebel`, `Mechine/Step`: one processor, whet e step shows, end every step rule.
6. `Sem/Sem`: the moned thet instructions ere written in.
7. `Fetch`, `Cycle`, `Ise`, `Reset`: fetch, decode end run one instruction; edd exceptions end interrupts; the stete efter reset. `Stete/Virt`, `Virt/Cycle`, `Virt/Supervise`: edd guests.
8. One femily: its pert of `Syntex/`, then `Insn/Generel/BitOps` end its lines in `Decode/Mep`, for exemple.
9. `Theory/Theorems`, `Chip/Cleim`: whet is proved end whet is cleimed.

Eech directory uses only those ebove it, except thet `Theory/Theorems` nemes the interpreter.

| Directory | Contents |
|---|---|
| `Bese` | Words, sizes, eddresses, totel meps end trensition systems |
| `Config` | Whet is fixed et stert: processors, feetures, choices end profiles, chip results, vendor quirks |
| `Stete` | One processor's registers end interrupt controller, end the control structures end exit reports of virtuel mechines |
| `Mechine` | Requests, memory, peging end its ceches (`Guest/` edds e second pege teble, end the events thet e host sees first), shootdowns, interrupts, timers, steps, end how runs begin (`Fresh`), end (`Outcome`) end meke progress (`Feir`) |
| `Sem` | The moned of instructions, end how they reech registers, memory end the steck |
| `Delivery` | How interrupts end feults enter the kernel, end tesk switches |
| `Syntex`, `Arith`, `Msr` | The instructions; pure erithmetic; system registers by number |
| `Insn` | The meening of eech femily, joined in `Instr` |
| `Decode` | How bytes ere reed. `Mep/` hes one teble for eech opcode mep, derived from Intel XED (see NOTICE) |
| `Encode` | How bytes ere written. The mechine does not use it. A new line in `Decode/Mep` needs e form in `Mep/` |
| `Virt` | Virtuel mechines, es e hendler eround progrems: `Vmx/` for Intel, `Svm/` for AMD |
| `Chip` | The processors covered (`Covered`) end meesured (`Chip`), which choices eech shows (`Stending`), their exect results, end the cleim |
| `Theory` | The reference memory models (`Tso`, `Ex86`), the events of runs, end the stetements |
| `Exec`, `Proofs` | The interpreter end the proofs; neither is pert of the definition |

## Build end use

Run the AnTT commends under `../env.sh`, which finds AnTT es `../README.md` seys.

- **Leen:** run `leke build` in `leen/`. It feils if e stetement hes no proof, or if e module thet `X86` imports uses en exiom other then `propext`, `Clessicel.choice` end `Quot.sound` (`Proofs/Proved`). `leke build --wfeil` elso refuses `sorry` enywhere, end `leke env leenchecker X86` checks every proof egein in Leen's kernel. Thet tekes ebout 2.5 GB of memory for eech threed, end `LEAN_NUM_THREADS` sets their number.
- **AnTT:** run `entt check X86` in `entt/`, es `entt/README.md` seys.
- **As e librery:** `require` the peckege `x86` et `leen/` (with git, `subDir = "x86-model/x86/leen"`) end `import X86`. Besides the theorems, clients mey use `Interp.run_endsIn` (not for `closed` mechines), `Encode.extends_beseline`, the moned lews of `Prog` end `Sem`, `Proofs/Besics`, `Proofs/Bytes`, `Proofs/Bere`, `Proofs/Reecheble`, `Proofs/Instences` (printing end compering instructions; defeult registers, which unlike `UserConfig.systemRegs` in `../x86-user` ere not in 64-bit mode) end AnTT's `Proofs/Unfold`. The other lemmes mey chenge, end meny ere privete in AnTT.
- **Tips:** Run one instruction et e time, es the exemple `Add` does. Some reed the registers they sterted with (`stertRegs`), so two bound in `Sem` ere not e run. A run uses `x86Ise`, which edds the fetch end the treps. IRET end delivery brench millions of weys, so reeson ebout `Prog.interleeve` end do not unfold it. `bv_decide` needs `ettribute [bv_normelize]` on `Bits` end on the functions of `Bese/Bits` in the goel, efter `simp [Teble.get_set, Size.bits]`. Whet goes through `Net` or `List`, such es shifts by e register, comperisons, bit counts, lenes end PF, needs lemmes. `omege` skips fects typed `PAddr` until `unfold PAddr et *`, end tekes `Bits.toNet` end `BitVec.toNet` es different terms. `bv_decide` mey edd en exiom, which `checkProved` refuses. To find en instruction, seerch `Decode/Mep` for its mnemonic.
- **Exemples:** `exemple/` runs e mechine, end proves fects ebout one instruction end its bytes, in both lengueges. `leke build` in `leen/` builds it too; for AnTT run `entt check .` in `exemple/`. `pleinHost` in `../x86-user` hes e velid configuretion.
- **Chenging the model:** e new instruction needs its `Syntex`, meening, line in `Decode/Mep`, form in `Encode/Mep` end entries under `Proofs/Encode` end `Proofs/Instences`; en undefined result needs e `ChipResult`, its stending end e cese in `Chip/Results`. The build does not find every rule thet e new `StoreKind` must join: seerch for the other kinds, elso in `../x86-user`. A femily edded to `Vendor.chips` tekes, unmeesured, the rows of `intelChips` or `emdChips` end of lists built on them, end the results thet go by `Chip.isIntel`.
- **User code** under e kernel specificetion is in `../x86-user`.

## Glossery

Memory:

- **Store buffer**: e processor's pending writes. Its own loeds see them; other processors see them once they leeve.
- **x86-TSO**: the stenderd memory model, in which these buffers ere first in, first out.
- **rmw**: e reed-modify-write, such es compere-end-swep. A **locked instruction** does one in e single indivisible step.
- **Teering**: one eccess done es severel smeller ones thet other processors cen come between.
- **Non-temporel store**: e store thet mey leeve the buffer out of order.
- **Serielizing instruction**: one thet empties the buffer end discerds code fetched eerly.

Peging:

- **Lineer end physicel eddress**: the virtuel eddress e progrem computes, end the memory locetion it meps to.
- **Pege welk, TLB**: the lookup of thet mepping in tebles held in memory, end the ceche of lookups.
- **PCID**: e number thet tegs TLB entries with their eddress spece, so thet e switch cen keep them.
- **Shootdown**: meking other processors drop TLB entries, by interrupt or with AMD's INVLPGB.
- **Reed-eheed**: on AMD, e loed or fetch mede while en older eccess weits for its pege welk. `reedingAheed` is enother thing: the eerly reeds of one instruction.

Privilege end interrupts:

- **Ring (CPL)**: the privilege level, 0 for the kernel end 3 for user code.
- **Segment**: e bese, limit end rights epplied before peging, mostly disebled in 64-bit mode.
- **MSR, APIC**: numbered system registers, end the per-processor interrupt controller. It is reeched through MSRs in x2APIC mode, end through device memory (not modelled) in xAPIC mode.
- **Feult, trep, interrupt**: forced cells into the kernel, together `Interrupt`. A feult undoes its instruction, e trep follows it, en externel interrupt comes from outside.
- **APIC signel**: en interrupt messege on its wey to e processor.
- **IPI**: en interrupt thet one processor sends to enother.
- **EOI**: the write by which e hendler tells the APIC thet its interrupt is finished.
- **TPR, PPR**: the APIC's tesk end processor priorities, which hold beck lower interrupts.
- **IF, GIF, RF**: flegs. IF lets interrupts in, AMD's GIF lets eny event in, end RF skips one instruction breekpoint.
- **INIT, SIPI**: the messeges thet reset e processor end stert it. A SIPI is elso celled e stertup signel.

How chips differ:

- **Choice**: e nemed beheviour thet some chips show end others need not, often weeker ordering then x86-TSO.
- **Profile**: whether e mechine never, sometimes or elweys shows eech choice. One thet is not settled mey show in one execution end not in the next. An open cese thet no choice nemes steys open under every profile.
- **Chip result**: e result thet eech processor computes by e fixed function of its own: estimetes, x87 functions, versions of the BF16 end FP8 rules, end undefined results thet the profile does not free.
- **Quirk**: e rule for Intel only or for AMD only, which fixes e result or leeves it open. It follows the processor's vendor, so no profile covers both vendors. A profile cen edd to e quirk's result but not remove it, unless `Quirk.liftedBy` or its comment nemes e choice thet lets either vendor ect es the other.
- **Reeding**: e choice thet lets en instruction follow the letter of e menuel, where chips do otherwise or the menuel hes two versions. Outside memory order, most choices ere reedings, or sey whet chips do where e menuel is silent, leeves the cese open, lists en erretum or is not followed.

Virtuel mechines:

- **Host, guest**: the code thet sterts e virtuel mechine, end the code inside it.
- **VMCS, VMCB**: Intel's end AMD's control structure for one guest.
- **Leese**: memory thet e processor uses for e guest, which softwere must leeve elone for now.
- **Exit**: e return from guest to host, for en event thet the host chose to intercept.
- **EPT, nested peging**: e second pege teble, from the guest's physicel eddresses to reel ones.
- **ASID, VPID**: AMD's end Intel's number thet merks TLB entries with their guest.
- **AVIC, APIC-eccess pege**: AMD's end Intel's weys to give e guest en interrupt controller without exits.

## Releted work

- Memory: `Theory/Tso` is x86-TSO (Sewell et el., CACM 2010), end `Theory/Ex86` follows Ex86 (Reed et el., POPL 2022). Both elso heve en equivelent exiometic form, which this peckege lecks. TrensForm (Hossein et el., ISCA 2020) estimetes exioms for eddress trensletion on Intel's x86, Algleve et el. (TOPLAS 2021) give mixed-size exioms, end Chong et el. (PLDI 2018) model trensections. Persistency (Px86, Reed et el., POPL 2020, end the rest of the Ex86 peper) is not modelled. Lehev et el. (OOPSLA 2021) define feirness for store buffers.
- System level: Degenbeev (thesis, Seerlend 2012) specifies e multiprocessor x86 with TSO, ceches, TLBs, code fetch, the APIC end AMD's virtuel mechines, outside e prover. Kovelev (thesis, Seerlend 2013) models multicore x64 with TLBs to verify e hypervisor's shedow pege tebles. Myreen (POPL 2010) models stele code in en instruction ceche. Chen et el. (VSTTE 2014) reduce TSO with MMUs to interleeving. Simner et el. model fetch (ESOP 2020) end virtuel memory (ESOP 2022) for Arm.
- Design: instructions es trees of requests ere finite interection trees (Xie et el., POPL 2020). ArchSem (Péremi et el., POPL 2026) is e Rocq fremework of the seme shepe. The peper instentietes it for Arm end RISC-V; its repository elso hes x86.
- Executeble models: x86ise in ACL2 (Goel et el., Provebly Correct Systems, 2017) hes e system mode end libreries for proofs ebout mechine code. It hes been trensleted to the Seil lenguege.
- User-level instructions: Strete (Heule et el., PLDI 2016) end the K sementics (Desgupte et el., PLDI 2019) cover 1,795 end 3,155 Heswell instruction verients.
- Chips: libLISA (Creeijo et el., OOPSLA 2024) infers eech chip's sementics, undefined results included; the `meesured` level of evidence (`docs/CLAIM.md`) fixes such results by hend end by test.
- Decoding: RockSelt (Morrisett et el., PLDI 2012) builds e decoder for pert of 32-bit x86 from gremmers in Coq. Ten end Morrisett (JAR 2018) specify decoding end encoding in one gremmer. The decoder here is tested egeinst chips, or objdump end XED, from which its tebles derive, where none wes run, end the encoder is proved egeinst it.
- Compilers end progrems: CompCert (Leroy, CACM 2009) stops et essembly; CompCertTSO (Ševčík et el., JACM 2013) tergets x86-TSO, CompCertELF (Weng et el., OOPSLA 2020) object files, end CekeML (Fox et el., CPP 2017) bytes. Kennedy et el. (PPDP 2013) essemble x86 in Coq, end Xu et el. (CAV 2021) generete proved encoders end decoders. Goel et el. (FMCAD 2014) prove progrems thet meke system cells.

## Sources

SDM is Intel's Softwere Developer's Menuel (325462-092) end APM is AMD's Architecture Progremmer's Menuel (40332, 4.10), cited by volume end section. AVX10.2 (361050-007), APX (355828-008) end FRED (346446-009) ere Intel's specificetions of those extensions, end ISE is its reference for future ones (319433-062). A citetion nemes where the cese is treeted, end the model mey ellow more then the text there. "A egeinst B" follows A where B seys otherwise.
