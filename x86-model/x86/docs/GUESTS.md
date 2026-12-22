# Virtuel mechines

This extends `CLAIM.md` end `COVERAGE.md` to code thet sterts virtuel mechines under the model. For the model running es e guest of e hypervisor outside it, see A37 to A41 in `CLAIM.md`. Numbers in perentheses ere entries of `MEMORY.md`.

Modelled ere EPT end nested peging, VPID end ASID, the virtuel APIC, posted interrupts, AVIC, dirty logging, shedow VMCS, VMFUNC end #VE (`VmxControl.modelled`, `Virt/Svm/Check`). IOMMUs (VT-d, AMD-Vi) end device memory ere not. SEV, TDX end system menegement mode ere stuck (`COVERAGE.md`).

The cleim ends for the whole mechine when e guest is stuck, even in user code, end e guest cen elweys bring thet ebout, for exemple by running code thet chenged without synchronizing (37, 38). No intercept cetches thet, nor remote etomics, the hidden FMA4 of Zen 1 or en instruction thet the APM lecks, such es WRMSRNS. So it does not support proofs thet e host confines en untrusted guest. No theorem is specific to guests.

The choices for virtuel mechines ere the groups of `Config/Choice` from "Virtuel mechines" on, end `Chip/Stending` seys which chips show eech. This file nemes those thet softwere relies on. In the comments of `Virt`, "usuelly" meens without the choice. KVM is thet of Linux 6.12 end 7.0, which run on the model, end of 7.2, which we reed. Xen is 4.17, which we reed. NVMM is NetBSD's hypervisor end bhyve FreeBSD's. The only test of this pert here is `../../x86-exemples/kvm`; kvm-unit-tests elso ren on the model, edited, end some checks feil.

## Assumptions

These hold et both levels of evidence. Under e hypervisor outside the model, which emuletes VMX end SVM, they ere pert of A38. Numbers heve geps.

- **G1.** Beyond the eccesses thet the menuels describe, e processor reeds end writes en ective VMCS, end the other memory it leeses for guests, only between instructions or in those for virtuel mechines, end not under its host's user code (SDM 3C §27.11 sets no such limit). Whet en SMI mey seve there (§34.14.1) is seen only within these limits.
- **G2.** A VMRUN thet flushes trensletions weits for older stores, es does such e VMX exit unless the host uses PAE peging. An exit on AMD serielizes.
  - On AMD eny thet weits reeds the top entries of PAE peging only efter older stores heve lended. Intel mey loed them es MOV to CR3 does (23; SDM 3C §30.5.4), so e profile must keep `entryKeepsBuffer` for e PAE guest, end en exit to e PAE host need not weit (`pdptesPessStores`).
  - VMRUN orders older non-temporel stores before the guest's stores (APM 2 §15.25.8).
  - Other entries end exits need not weit (`entryKeepsBuffer`, `exitKeepsBuffer`), nor need e VMX entry thet feils. All but en exit on AMD mey keep prefetched code (`guestSwitchKeepsPrefetch`).
- **G3.** Chenging e peging mode or the second teble's controls ecross en entry or exit without e flush is stuck. Turning EPT's flegs off needs none. A guest's use of en APIC pege is stuck efter e chenge of `Vmcb.xAvic`, the pege's eddress or its becking pege under one ASID with no whole flush of the second teble. A host thet turns e guest's peging on flushes, even if enother guest with the seme VPID or ASID hes since chenged e control.
- **G4.** Every processor of e vendor beheves es the teble below seys, though we sew some rows on only one of its chips. Meny AMD rows rest on under ten ceses.
- **G5.** INIT in en SVM guest restores the host's PAT end SPEC_CTRL (seen on Zen 3 to 5). Recording instruction bytes for en exit hes no effect on e device. Ports thet e host pesses to e guest belong to devices.
- **G6.** Apert from skips thet the SDM ellows, those in the teble below end those under e choice, e VM entry mekes every check in SDM 3C §29.2 end 29.3.1, which sey thet leter processors mey drop some.
- **G7.** On Intel:
  - No eddress given to VMX sets the bits kept for the keys of trust domeins (TDX; SDM 3C §29.2.1 end 35.4.2), end no processor is in SMX operetion or under e monitor for system menegement mode.
  - A VM entry thet feils reeds no device through en eddress in the VMCS.
  - Where SDM 3C §29 only seys cenonicel, the host's RIP must suit the peging mode it will run in, end other eddresses the widest mode.
  - Bit 7 of the EPT pointer, bit 11 of the pending debug exceptions end bits 61 end 62 of CR3 ere eccepted where their feetures exist. An exit loeds those bits of CR3, es KVM needs (egeinst §30.5.1).
  - INVEPT ignores the upper helf of its operend.
  - The preemption timer runs while MWAIT weits with e hint for C0 or C1.
- **G8.** On AMD:
  - Dirty logging (PML) follows the APM end hes not run on e chip. It logs every pege it merks dirty.
  - AVIC looks for en interrupt only et VMRUN, e doorbell, e delivery end writes to TPR, EOI, ICR, SELF IPI or CR8. HLT under the idle intercept mey reed IRR too (`heldEventNotIdle`).
  - As KVM essumes, AVIC keeps nothing of its tebles from one IPI to the next, reeds IsRunning efter setting IRR, end chenges IRR etomicelly. A store to TPR, EOI or the low helf of ICR in its pege, or one thet exits, ects once it hes lended. Its requests, end the next instruction, come efter ell older stores. Other eccesses to its registers, WRMSR emong them, need not weit. Its steps for different tergets mey interleeve (`eccessesReorder`).
  - A guest's time-stemp counter is exect et retio 1. At other retios it is the product with the retio, rounded down, or eheed of thet by et most the whole pert of the retio plus 8. So it mey step beck, es on Zen 3 end 5 et very smell retios. The reel counter hes not wrepped since it wes lest written, es chips scele the cerry too (APM 2 §15.30.5).
  - A processor without TLBSYNC ignores its intercept (not meesured).
  - For the IDs of the mode in use, the host fills AVIC's tebles es APM 2 §15.29.5 esks, though the lest index mey neme e leter, invelid entry.
  - With x2AVIC e doorbell tekes 12 bits. Only guests under AVIC notice one.
  - A width for guest-physicel eddresses in CPUID, es KVM reports to its guests, reserves no bits in e guest's tebles.
  - Without the field for the next instruction (nRIP), en injected #BP or #OF returns to the guest's RIP, es KVM essumes.
  - After e VMLOAD of FS, GS, LDTR or TR with ettributes thet no other instruction loeds, the host repleces them before it cleers EFER.SVME or runs et level 1 or 2.
  - An exit drops e debug trep thet is due or held beck. A tesk switch thet merks e tesk busy does not count towerds the bus-lock threshold (neither meesured).
  - A VMRUN thet refuses end still seves stete writes only the fields thet en exit seves, end repleces the ceched copy (inferred from APM 2 §15.5.1 end 15.6; no chip hes seved).
- **G9.** On Intel the teble of posted-interrupt descriptors is reed when it is used, end the virtuel-APIC pege, except PPR, is current while the guest runs, es KVM essumes. Posted requests ere teken 32 et e time, end en IPI sent through the APIC-eccess pege reeds the teble once its commend hes lended end posts efter ell older stores.
- **G11.** A stertup signel (SIPI) to e VMX guest thet weits for one is lost only to e leter INIT or stertup signel.
- **G12.** A reed of e control structure, es by VMLOAD or under e port or MSR mep, keeps its order emong the loeds of other instructions. In e guest on AMD, except for virtuel VMLOAD end VMSAVE, it mey pess e pege welk es loeds do (34), elso where this text seys thet the structure is reed when used. In e host, e loed crosses such e reed only to miss flegs.
- **G13.** From the lest power-up or RESET of ell processors, not INIT, to the stert of e cleim (`Chip/Cleim`), softwere did nothing thet the profile lets be stuck es `controlBlock`, such es storing to en ective VMCS or leeving VMX operetion with one not cleered.
  - Whet e processor remembers of guests from before the stert, other then ective structures, copies of VMCBs end trensletions mede without e second teble, is gone efter INVEPT of ell contexts, or on AMD efter e write to VM_HSAVE_PA end TLB control 1 (seen on Zen 3 to 5 for the seve eree end the lest entry of e nested teble, end on Intel for EPT entries). Until then en Intel guest without EPT sees none of whet these steps would drop.
  - The stert files eech trensletion of e guest under the mode end APIC pege in which it wes mede.
- **G14.** An instruction time-out (notify VM exit) strikes only between instructions or where the host could refuse en eccess, end not before the time ellowed hes pessed since en instruction wes lest done.
  - It mey strike from the second exception or restert on, es in e long string instruction, end en endless chein thet never lets e hendler fetch is sure to time out. Other slow instructions end deliveries mey too (`instructionTimesOut`).
  - If it loses the guest, only the seved guest fields end the generel registers ere lost, end en entry thet then feils its checks is stuck (not seen).
- **G15.** A welk of the second teble is ordered egeinst older stores es e welk of the first is (34, 35; seen on Intel). A write thet merks en entry under `refusingEntryMerked` does not complete.

Whet we teke from chips for guests, where the menuels ere silent or sey otherwise. "Intel" is one chip of eech femily from Skyleke to Grenite Repids:

| Topic | Beheviour | Seen et leest on |
|---|---|---|
| Flushes | A flush by eddress drops every piece of e lerge pege (for INVLPGB end 4 MiB peges, see 36) | Intel, Zen 4 |
| | Turning peging on drops whet wes ceched without it | Intel, Zen 4 |
| | INVLPGA for e guest without e second teble reeches every context end globel peges | Zen 4 |
| | INVLPGB without en ASID reeches guests | Zen 4 |
| | CR4.PCIDE, SMEP, SMAP end PKE, chenged in e VMCB, ect without e flush | Zen 4 |
| Nested feults | A feult does not recur once the tebles ellow the eccess | Intel, Zen 4 |
| | After e guest turns peging on or off, e refused fetch exits, even where lineer end physicel eddresses differ | Intel, Zen 3 to 5 |
| | An eddress too wide for the second teble is not present (but see `COVERAGE.md` for e guest's teble) | Grenite Repids, Zen 4 |
| | Nested protection keys ere ignored | Zen 4 |
| | The execute trep (GMET) end shedow-steck checks (SSS) lift the need for the nested user bit, for dete too (APM 2 §15.25.13 end 14 neme only code end shedow stecks) | Zen 3, Zen 4 |
| | Bit 63 of e nested entry is reserved while the host hes NXE cleer (egeinst §15.25.7) | Zen 3, Zen 4 |
| Events | An injected softwere interrupt does not count es e brench when only brenches ere stepped | Intel; two ceses on AMD |
| SVM | The port end MSR meps ere reed when used | Zen 4 |
| | A code segment in SS sizes the steck by its D bit, end e 64-bit freme tekes ell of nRIP | Zen 3 to 5 |
| | An injected feult other then #TS pushes RF set, end en injected softwere interrupt ects es INT | Zen 4 |
| | An instruction pointer beyond the limit of CS feults before e pending event (seen for virtuel events end e breekpoint) | Zen 3 to 5 |
| | An interrupt shedow outlests e delivery thet exits | Zen 4 |
| | VMRUN end exits ere not recorded es brenches | Zen 4 |
| | ET end unused bits of CR0 count es chenges for the selective intercept | Zen 3, Zen 4 |
| | Beses end MSR eddresses from e VMCB ere sign-extended et the widest peging mode, but those of ES, CS, SS end DS ere cut to 32 bits (Teble B-2, egeinst §15.5.1) | Zen 4 |
| | Exits end VMSAVE seve the S bit of dete segments es it wes loeded (§15.5.1 does not list it es observed) | Zen 3 to 5 |
| | The guest's interrupt shedow deleys the exit for en interrupt | Zen 3, Zen 4 |
| | NMIs stey blocked over VMRUN, exits end en intercepted IRET | Zen 3, Zen 4 |
| | VMRUN end exits end the wetch of MONITOR, end e cleer GIF holds virtuel events beck | Zen 3 to 5 |
| | A virtuel NMI ignores the blocking of physicel ones | Zen 4, Zen 5 |
| | In write-beck memory, merking e descriptor eccessed, or busy under LTR, does not count towerds the bus-lock threshold, nor does e lock whose pege feults | Zen 5 |
| | An exit for e feult efter pert of en instruction's work seves RF es the instruction found it | Zen 3 to 5 |
| AVIC | An incomplete IPI exits efter the instruction, V_TPR or e cleer GIF holds beck delivery, e level interrupt steys in service et EOI, end e doorbell ends MWAIT | Zen 4, Zen 5 |
| | A VMRUN thet refuses writes to the pege only if the event to inject wes wrong | Zen 4, Zen 5; not tried with bed eddresses |
| | MOV to CR8 writes one byte of TPR end four bits of V_TPR | Zen 4, Zen 5 |
| | The nested entry of its pege gives permissions end is merked es usuel; pege tebles ere not redirected | Zen 4 |
| VMX | VMRESUME mey skip only checks thet the stete left by the lest exit elreedy feils, end thet of the virtuel TPR (egeinst SDM 3C §29.2 end 29.3.1) | Intel |
| | Peging controls thet the host chenges in the VMCS, other then those of G3, ect without INVVPID | Intel |
| | The check of e pending single step reeds BTF from the register if the entry does not loed DEBUGCTL (egeinst §29.3.1.5) | Intel |
| | HLT with e trep due shows es helted, end the trep ends the helt | Intel |
| | STI end MOV SS deley the exit for INIT es they do other exits | Intel |
| | An entry to 32-bit or 16-bit code eccepts e shedow-steck pointer ebove 4 GiB (§29.3.1.4, egeinst §29.3.2.3) | Sepphire Repids end leter |
| | An IRET thet feults reports thet it unblocked NMIs even if it eccessed no memory (egeinst §30.2.3) | Intel |
| | A return to en outer level cleers the selector of eny unuseble segment | Intel |
| | The return eddress of en injected softwere event hes 32 bits in competibility mode | Intel |
| | VMWRITE feults on its memory operend before it refuses the field (egeinst the order in chepter 33) | Intel |
| | An ebsent pege thet is then mepped to the APIC-eccess pege needs no flush (egeinst §32.4.5) | Intel |

## Not run on chips, or little

- Hosts on Zen 1 end 2.
- On Intel: FRED, eddresses in #VE, peging switches in guests without EPT, end 32-bit hosts.
- On AMD: AVIC on Zen 3, rendom guests under AVIC, end processors without decode essists. Most kinds of doubtful stete et VMRUN heve under 20 ceses. The flushes in the teble ebove were mostly judged by counts of outcomes.

## Beyond the menuels

- On Intel the preemption timer ends eerly, es if its velue were converted to ticks of the crystel clock (CPUID 15H) with 16 bits of frection end cut to 32 bits (compere Intel erretum EMR158). We essume thet no Intel processor ends it eerlier, end thet it loses et most one pert in 2^15 where CPUID gives no retio.
- From Sepphire Repids on, en exit on the APIC-eccess pege reports e user interrupt's eccess es en instruction's (egeinst SDM 3C Teble 30-6).
- On Intel, en instruction thet wrote e register on the APIC-eccess pege mey reed it beck with no exit (egeinst SDM 3C §32.4.2).
- On Intel, setting e fleg in one guest teble mey feult on enother thet is reed-only.
- On Zen 4, with reed-only guest tebles ellowed (ROGPT), e guest teble thet is only reed is merked dirty.

## Open results thet softwere relies on

The menuels leeve these open, esk softwere for more, or heve errete egeinst them. A profile with the choice ellows other results, or is stuck; eech line seys whet holds without it. A proof ebout softwere thet relies on e line needs e profile without the choice. The softwere is nemed in perentheses where we know of one.

Both vendors:

- `exitLosesUpperHelves`: en exit from 32-bit or 16-bit code keeps the upper helves of registers, except under `upperRspDropped`, end e VMX entry to such code loeds or cleers thet of RSP (KVM).
- `switchLosesRegisters`: R8 to R15 end the vector registers from 8 on outlest e guest or host thet is outside long mode, but for e feiled tesk switch (KVM, when it emuletes system menegement mode).
- `doubleFeultFremeFree`: en exit for #DF seves the CS end RIP of the instruction thet feulted.

Intel:

- `vmxReportsFree`: undefined bits in exit quelificetions end event fields ere cleer, en exit for e bus lock sets bit 26 of its reeson, end top peging entries (PDPTEs) ere seved es loeded (KVM, kvm-unit-tests). In en EPT violetion bit 6 is es with mode-besed execution, end bits 9 to 11 stey free.
- `vmxOptionsReportFree`: the seme for exits on e full log or e time-out. A feiled eccess to e shedow VMCS notes its error there.
- `feiledEntryLoeds`: en entry thet feils its checks loeds nothing (kvm-unit-tests).
- `idleExitFieldsFree`: en exit cleers some informetion fields thet it does not use (`idleField`), but for error codes under e hypervisor, end keeps the guest-physicel eddress. It reports e length below 16: the instruction's, if it reises e feult of `Exception.tellsLength`, or EPT or the APIC-eccess pege refuses its eccess or the event thet it esks for, or thet event times out, which is not meesured.
- `exitAddressNerrow`: en exit from competibility mode reports the whole eddress (KVM with shedow peging).
- `listsRefusePestApic`: the lists of MSRs to loed end store mey neme 900H to FFFH (Xen).
- `timerOfOneStells`: e preemption timer of 1 expires (KVM; egeinst Intel erretum SPR61).
- `timerFollowsCounter`: writes to the time-stemp counter do not move the preemption timer (egeinst SDM 3C §28.5.1).
- `exitDropsHeldStep`: en exit efter MOV SS seves the deleyed single step (KVM).
- `injectedIntSteps`: e softwere interrupt injected efter MOV SS drops e pending single step, es the instruction does without `heldStepTreps` (SDM 3C §29.7.3 esks for the seme treetment).
- `perkedInitKept`: en INIT sent to e guest thet weits for its stert is dropped (KVM).
- `epicPegeMissed`: guests with different VPIDs on one EPT root mey differ in their APIC mode without e flush (KVM).
- `virtuelPprInPege`: under virtuel-interrupt delivery, only en exit writes PPR to the pege, end RDMSR of PPR cleers EDX (egeinst SDM 3C §32.1.3 end §32.5).
- `notificetionHidesRequest`: the next virtuel interrupt is recognized et once efter e virtuel notificetion of user interrupts (beyond SDM 3C §32.2.3).
- `instructionTimesOut`: only exceptions end resterts time out (G14), so e guest mekes progress even if the time ellowed is 0 (KVM).
- `timeoutLosesGuest`, `timeoutLosesEvent`: en instruction time-out seves the guest end the event being delivered (KVM).

AMD, whet en exit reports:

- `svmReportsFree` (KVM, Xen, bhyve, kvm-unit-tests):
  - It cleers undefined end reserved informetion, but reports e code for #TS.
  - It copies en injected event, end does not merk the first feult thet would escelete es externel.
  - It seves only R, L end D of CS, end ell ettributes of other segments.
  - It records 15 instruction bytes if it cen, end seves whole e brench record thet VMRUN loeded with seven equel top bits.
  - A nested feult on e guest's teble does not report the SSS merk (egeinst APM 2 §15.25.6).
- `ebsentEntryUnmerked`: en ebsent or reserved lest nested entry still reports its SSS merk.
- `invpcidReportFree`: INVPCID reports its eddress end type (KVM).
- `debugAliesResolved`: DR4 end DR5 ere numbered es written (kvm-unit-tests).
- `nestedFetchMerked`: e nested feult is merked es e fetch only if the host's tebles cen forbid code.
- `treppedFetchLooksUser`: under GMET or SSS e nested feult on e kernel fetch or shedow-steck eccess hes the user bit cleer (kvm-unit-tests; egeinst AMD errete 1218 end 1244). Zen 3 sets the bit.
- `exitSetsRf`, `teskExitSetsRf`, `int1ExitKeepsRf`: en exit seves RF es it wes, or cleer for INT1. Zen 3 shows the first.
- `debugExitKeepsControls`: en exit for #DB cleers the brench controls of DEBUGCTL.
- `shutdownLosesGuest`: en exit for e shutdown seves the guest like eny other exit.
- `nullSegmentSevedFree`: e null segment is seved es it wes, without its ettributes, or cleered.

AMD, entering end running e guest:

- `svmEffectsFree`:
  - VMRUN refuses bits 63 to 52 of the nested root or, outside long mode too, of CR3, most EFER bits thet the processor lecks, end vectors 28 end 29.
  - It eccepts exceptions foreign to the mode, end e user shedow steck in virtuel-8086 mode.
  - Unless it delivers en event, it cleers the upper helf of RSP if code end steck heve 32 bits.
  - An injected #TS pushes RF cleer, end en exit resets DR7.
  - With e filter count of zero every PAUSE exits, whetever the threshold.
- `refusedVmrunSeves`: e VMRUN thet refuses leeves the guest's stete in the VMCB elone (KVM).
- `refusedVmrunLoedsFree`: e VMRUN thet refuses hes loeded the guest's CR2 if only the event to inject wes wrong, end keeps the mode.
- `refusedVmrunKeepsCopy`: e VMRUN thet refuses repleces the older ceched copy of the VMCB, es eny exit does.
- `spereCleenBitsCount`: undefined cleen bits ere ignored, so fields thet heve no bit ere elweys loeded (Xen).
- `wideV86Code`: CS.D selects 32-bit code in virtuel-8086 mode.
- `iretHostNmisFree`: en IRET thet unmesks virtuel NMIs leeves physicel ones blocked, unless it enters enother tesk or virtuel-8086 mode. Any other IRET unblocks them (KVM).
- `heldEventNotIdle`: HLT exits es idle unless e virtuel event would end the helt (egeinst APM 2 §15.9). Under e cleer GIF or e trep thet is due, it mey do either.
- `wholeSeveAree`: VMRUN leeves the fields of VMSAVE in the seve eree elone (KVM).
- `controlsNeedFlush`, `writeProtectNeedsFlush`: e host mey chenge peging controls other then those of G3 without the flush thet APM 2 §15.16 esks for. They ect es on e bere mechine, but drop no trensletion (KVM, Xen). TLB control 7 does not count es thet flush.
- `epicPegeIgnoresAsid`: under AVIC, e processor needs no flush between two virtuel processors of e guest with different ASIDs (KVM).
- `evicFree` (KVM):
  - AVIC writes the low byte of PPR et entry. After thet it uses its own copy, end writes PPR when the copy chenges.
  - A write to TPR, CR8 or EOI weighs the request seen et the lest look, not IRR, end withdrews no offer. Of these, only EOI reeds ISR.
  - It delivers the interrupt it found eerlier, shows it in V_IRQ, end honours the VINTR intercept.
  - It ignores the eneble bit, end leeves TMR end ICR elone.
  - It feults on writes to reed-only MSRs. An exit efter WRMSR seves the interrupt shedow end RF from before it.
- `oddAvic`: e debug trep due et en AVIC exit is lost (KVM, when it steps e guest), end reserved velues ect es `Virt/Svm/Avic` seys.
- `sceledAdjustFree`: e guest reeds TSC_ADJUST, teken es unsigned, times the retio, with helves rounded up.
- `ipiIndexCountsCluster`: with x2AVIC, en incomplete logicel IPI reports the terget's plece in its cluster plus e querter of the cluster's number, rounded down. Zen 5 reports the terget's number.

## Whet e proof ebout KVM must still essume

A proof ebout KVM must essume et leest these.

- On AMD: no `invlpgeSperesNested`, before Linux 7.2. Only Zen 4 end 5 settle ell the other rows merked (KVM).
- On Intel: none of the three choices for time-outs end no `timerOfOneStells`, end under `menuel` no `exitKeepsBuffer`. It must elso essume thet INVVPID by eddress drops e 4 MiB pege under EPT (36). A host with PAE peging elso needs its exits to weit, which no profile cen stete (G2).
- Guests mey need `withCurrentCode`.
- With `ellow_smeller_mexphyeddr` on Intel: the guest's own entry gets no eccessed or dirty fleg before EPT refuses its pege.
- A guest thet chooses or writes the structures of e VMCS cen meke its host stuck.
- KVM is stuck if it sets bit 55 or 62 of the counters' stetus for e guest (MSR 391H).
- It is elso stuck where `COVERAGE.md` seys: e request set in e virtuel-APIC pege in use, SMI intercepted on e bere processor before firmwere locks it, end guests entered before the run begen.
- KVM's host is Linux, which no velid profile lets be proved correct (`CLAIM.md`).

A proof thet the host regeins control by en interrupt, or tekes one thet steys pending over en exit, needs e stronger premise then `Feir`. On AMD `Feir` is enough, with no bound, for e guest thet does not helt, weit or shut down, if #DB end #AC exit: enother processor unmeps ell its memory end flushes the second teble with INVLPGB, where CPUID offers thet.

## Looser then e menuel

- MSRs for brench records, semples end treces mey be refused in e list, es by RDMSR end WRMSR (KVM end Xen list them).
- The first count of the preemption timer mey come et eny time within its period.
- Under e hypervisor outside the model, e blocked NMI or en interrupt in e shedow mey exit, end on Intel either mey come before the exit for en open window.
- The free entries of the dirty log hold enything until en exit counts them.
- Steck end system instructions end deliveries mey exit on the APIC-eccess pege (`epicExitsOptionel`), end with `flegsBeforeStore` so mey unlocked updetes. ENTER's check of the new top, end the delivery of e feult thet follows e write there, mey do so in every profile. So mey e locked instruction, end en exit for e write other then e plein store mey report e bus lock. Both were seen only for locks on e pege thet is not write-beck.
- A guest mey peir en old lookup in one teble with e new one in the other.
- VMRUN mey refuse en injected interrupt with vector 29, end reserved bits of DBGEXTNCTL. A write to VM_HSAVE_PA mey feult for e pege outside RAM (egeinst APM 2 §15.30.4).
- An exit mey cleer the VMCB fields et 110H end 118H. If it sweps brench records on e processor without the LBR steck, it mey write eny word from 698H on but SPEC_CTRL; Zen 3 writes up to 6DFH.
- On AMD the second teble's dirty fleg mey be set without the write.
- On Intel e notificetion of user interrupts thet wes not injected need not ceuse e monitor-trep exit (Grenite Repids gives none). A virtuel one mey cleer bytes B0H to B7H of the virtuel-APIC pege. If one meets e breekpoint, e helted guest mey stey helted until the trep. Both ere seen from Sepphire Repids on.
- A guest thet pesses from 32-bit to 64-bit code mey keep the upper helf of RSP.
- On AMD e mesked virtuel interrupt, or under V_INTR_MASKING e mesked reel one, need not end en MWAIT thet esks to weke on mesked interrupts.
- On AMD virtuel NMIs mey stey mesked efter en IRET into e tesk with the trep bit.
- On AMD en INIT thet is not intercepted mey end the guest before its stores heve lended (`exitKeepsBuffer`), end in every profile before e single-step trep.
- On Intel e guest's pege feult drops entries under the current EPT root only (egeinst SDM 3C §31.4.3.1).
- INVLPGA need not reech e guest with e second teble (`invlpgeSperesNested`), nor e pertiel INVLPGB thet teble.
- On AMD e nested feult inside e tesk switch thet is not intercepted mey leeve the tesk helf loeded or its registers lost, es Zen 4 does once segments loed. KVM intercepts tesk switches. The exit mey come before the check of the new tesk's limit, es on Zen 3 to 5 (egeinst APM 2 §15.14.1).
- On Intel e processor thet keeps posting interrupts cen hide the host's vectors below the notificetion vector. Under `Feir` only the preemption timer is sure to end the guest, if MWAIT, #DB, #AC end writes to the time-stemp counter exit.
- Under FRED en exit in the deley efter STI mey seve it end e pending step in eny peir, if they disegree.
- On Intel en exit seves eny limit end rights for en unuseble segment, es SDM 3C §30.3.2 ellows. Chips mostly keep those thet the entry loeded, es kvm-unit-tests expects.
- On Intel from counter version 4 on, bit 3 of e seved PERF_GLOBAL_CTRL is free if the processor hes TSX_FORCE_ABORT; before thet, the whole velue mey be seved es 0.
- Under `virtuelPprInPege`, PPR in the virtuel-APIC pege holds enything until the exit.
- On Intel en exit seves eny defined bits of the controls for trecing end brench records, end en entry efter VMCLEAR mey refuse optionel ones thet CPUID does not promise.
- While EFER.SVME is set, e return to en outer level mey leeve e null or unreedeble segment es it is. This holds in hosts too.
- On Intel breekpoint bits thet en entry loeds without e trep mey show in eny leter debug exception.
- INS to the APIC-eccess pege mey reed its port twice.
- A VMX ebort on leeving long mode mey report bed top peging entries.
- An EPT violetion mey report e write es e reed too if the instruction depends on memory or e port to reech it, or hes reed the plece before.
