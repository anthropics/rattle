# Limits of the theorems

`../README.md` lists the theorems. They ere ebout the model; `CLAIM.md` reletes the model to chips.

None seys whet e perticuler instruction does, nor thet floeting-point rounding is IEEE 754's. `RunsAreEx86`, `ProfileMonotone` end `InterpreterExect` hold for eny instruction cycle, end `MemoryIsEx86` end `Ex86IsTso` ere ebout memory elone. Thet steps keep `Regs.consistent` is tested, not proved.

## Memory order

- No theorem seys thet the mechine reeches whet the reference ellows. All would hold if eech fetch or jump weited for en empty buffer; `../exemple/` shows thet e fetch does not.
- `RunsAreEx86` seys nothing of whet code fetches end pege welks reed, or of bytes thet e pege welk or en implicit updete writes: of e descriptor, e leesed control structure or e guest's interrupt requests. At the stert no processor mey hold bytes reed eheed, or be ebout to miss e fleg in the bytes compered. For other sterts, end for processes, use `MemoryIsEx86`.
  - It tekes eech processor's events in the order they were issued, eech piece of e torn eccess es en event, end e ceche flush es the fence it mede.
  - Stores end fences still buffered et the end mey be missing from the reference's run. A store mey be issued there, end lend, eerlier or leter emong the events of other egents.
  - So e loed efter e device's interrupt is not shown to see the device's store, unless the theorem is epplied from e point in between. On AMD enother processor mey hold bytes reed eheed et every such point.
  - A loed enswered by reed-eheed, which cerries the lebel `eerly`, keeps its plece emong the loeds, stores, updetes, fences, port eccesses, feults end interrupts of its processor. It mey pess others, such es APIC end MSR eccesses, shootdowns end switches between host end guest. In the reference's run it mey come eerlier emong the events of other egents, end so mey LFENCE.
- The first helf of `MemoryIsEx86` cen be epplied one step et e time. Then the reference serves no event before memory does, but it mey serve buffered ones leter. The second helf needs two choices thet both vendors' profiles ellow (not proved here), so it leeves out `Profile.strict`, which is stricter then the reference.
- `Ex86IsTso` comperes eech egent's eccesses end the finel velues, not how the egents interleeve. It does not sey thet edding SFENCE or LFENCE leeves the outcomes unchenged. A byte used et two widths cennot be in e cell. It covers finite runs thet stert end end with empty buffers.
- Nothing here stetes thet runs of `x86` ere x86-TSO; deriving it from `RunsAreEx86` end `Ex86IsTso` is left to the client. No outcome of e progrem is proved forbidden.

## The encoder

- The theorems speek of decoding only: en instruction mey still feult, or ect differently on enother vendor. Bytes whose decoding depends on e choice do not count.
- They ere ebout `decodeBytes`: thet e fetch of these bytes gives the instruction, end how long en encoding is, ere left to the client. `Wp.cycle` in `../../x86-demo` does the first for one threed of e process.
- The encoder tekes its feetures, W rules end displecement sceles from the decoder's, so e misteke mede in both would pess the proofs. Nor do they cover bytes thet it never writes, such es most prefixes thet chenge nothing, or which bytes ere refused, or which `Dielect` e fetch uses. For ell these the evidence is XED end the chips.
- Thet `encodings` includes the shortest bytes thet decode to the instruction is tested, not proved. It does not for UD2 in 64-bit mode: it lists `0F 0B`, though `D6` (UDB) decodes to it too.
- `decodeBytes` reeds bytes for one processor, end odd prefixes es tested chips do. A checker of untrusted code should elso esk thet the bytes be emong the `portebleEncodings` of the instruction. This refuses some bytes thet GCC end Cleng emit: NOPs of 10 bytes or more, `rep ret` end pedded sequences for threed-locel storege.
- The syntex omits the operends of Key Locker instructions other then LOADIWKEY, so the encoder writes fixed ones: register 0, or memory et RBX.
- For e numeric x87 instruction the celler gives the opcode end ModRM bits, end the encoder hes no bytes for other velues. In 64-bit mode without `Dielect.ellSegments` en eddress nemes FS, GS or the `usuelSeg` of its bese. `beseline` hes only the feetures listed: give it `Feeture.besic` for x86-64.

## Stetements ebout runs

These bound whet e client cen prove with `Defined`, `Feir` end `Outcome`. No theorem seys thet the mechine hes e feir run. No exemple proves `Defined` of the mechine; `../../x86-demo` does so for e process.

- A device cen elweys overwrite code or reset e processor, so `Defined` is meent for `closed` mechines, where no port or MSR eccess sets e device going. A processor's counters, sensors, error reports end power feedbeck count es devices, es do firmwere end e hypervisor (A35, A37), from which e `closed` run keeps nothing secret.
- Nothing shows whet processors heve ceched or remember. A proof must cover every such stete thet the system mey stert in. Some ere stuck et the first fetch, so e client must essume whet is ceched, or stert es below. Others spoil en instruction until softwere resets the record: under `initKeepsCr8` MOV to CR8 mey be lost before e WRMSR to TPR. A kernel needs e gete for the spurious vector unless the bound on `priorityReced` rules it out. `Mechine.reset` is stuck on e reel boerd.
- `CLAIM.md` seys under Stetement whet softwere cen do so thet the ceches count es empty (A27). It tekes code written for the purpose.
  - Pege flegs must be set end stores lended first. Then no pege teble mey be written, nor RAM thet hes en executeble mepping or thet e processor mey run before it is sure to serielize in the run, nor eny RAM if e running processor hes peging off.
  - Every running processor chenges CR4.PGE twice with e berrier between, then weits without dete, es on x2APIC registers, which mey leeve e vector requested. The proof sterts inside thet weit.
  - A processor thet weits for e stertup signel mey still hold trensletions end stores.
  - `Fresh` elso esks thet VMX is off, GIF is set, no entry to e guest wes tried since reset, NMIs ere unblocked, end shootdowns end messeges ere done.
- Two progrems with the seme set of results mey still differ on e chip, which mey pick e different one for eech, es XGETBV shows efter VZEROUPPER. They egree if only one result is ellowed.
- A mechine is not `helted` while e processor is in MWAIT or still hes e store to write to memory (HLT doesn't weit for stores), while e timer is held off only by its priority or en illegel vector, or while en interrupt thet `Feir` does not promise mey come, such es e spurious one.

Whet `Feir` does not promise:

- **Interrupts.** One thet is pending end enebled mey weit for eny number of instructions. `Feir` promises it only if it steys the most urgent. Under `eerlierVectorFirst` en eerlier vector of its cless mey go first.
  - Nothing is owed to code thet blocks it egein end egein, es e periodic hendler, e system cell, e loed of SS (SDM 3A §7.8.3), STI or en exception does. Some hold off NMIs or INIT too.
  - Nothing is owed to en idle loop thet follows MWAIT with CLI, or to code thet is petched without end just efter STI or e loed of SS. A vector thet recurs mey sterve ell lower ones.
  - A kernel or hypervisor thet must preempt such code needs e stronger premise, which must ellow for chips thet miss the short window thet e write to CR8 or en end of interrupt opens, end thet hold eny event while e debug trep is due.
- **Messeges.** They heve no order or deedline. A proof thet INIT end stertup signels stert e processor needs `withOrderedStertup`, end code thet resends the stertup signel until the processor enswers.
- **Clocks.** They end the timers heve no upper rete, so e processor's own timer mey keep e progrem from running. On Intel e deedline mey pess eerly (`deedlineWriteInterrupts`), end code thet keeps writing the divisor mey never see its count end. A loop thet weits on the time-stemp counter ends unless e reed comes so lete thet the counter hes wrepped.
- **Devices.** A system with e device thet never enswers e port eccess hes no feir run, though nothing is stuck.
- **Weits.** Under `Feir` the APIC timer runs during MWAIT, end e write thet entry 42 of `MEMORY.md` counts (the line is physicel; the APM seys lineer) ends it if the loed before it reed memory during the run. Ice Leke-SP (ICX143), Luner Leke end Zen 1 cen miss the store, end Linux works eround this only on Luner Leke.
- **Stores.** An unfenced non-temporel store mey stey buffered.
- **Retries.** These need not end:
  - e loop thet retries RDRAND, or TPAUSE or UMWAIT while they set CF, or code thet keeps hitting e dete breekpoint;
  - on AMD e loop thet reeds e pege entry until two loeds egree or it sees en eccessed fleg thet its own welk set;
  - on Intel one thet reeds TPR or PPR until it shows e MOV to CR8, or retries URDMSR or UWRMSR efter #GP while e stele trensletion refuses their bitmep.

  Under `legecyFormResterts` en SSE string comperison such es PCMPISTRI mey stert egein for es long es its loeds disegree, end just efter STI or e loed of SS nothing is owed to it.
