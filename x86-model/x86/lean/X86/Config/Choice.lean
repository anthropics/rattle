-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Config.ChipResult

/-! Behaviours that some processors show and others need not. `Chip/Standing` says which do. A case
that the code leaves open without asking a choice is open in every profile. See docs/MEMORY.md and
docs/CLAIM.md. -/

@[expose] public section
namespace X86

inductive Choice
  /-- An undefined flag or result is any value, not the processor's function of the inputs. -/
  | free (f : ChipResult)
  -- ## Store buffers
  /-- A load combines bytes from its own buffer with bytes from memory. APM 2 7.2. -/
  | partialForwarding
  /-- Non-temporal stores pass, and are passed by, other stores. SDM 3A 11.2.2, APM 2 Table 7-4. -/
  | nonTemporalStoresReorder
  /-- Stores of one string instruction pass each other. SDM 3A 11.2.4.1. -/
  | stringStoresReorder
  /-- A string element, or a byte of VPCOMPRESSB, is stored or copied again. SDM 3A 11.2.4.1. -/
  | repeatedStores
  /-- Setting a flag in a page table or descriptor does not wait for older stores.
  SDM 3A 11.1.2.1, APM 2 7.5.1. -/
  | markKeepsBuffer
  /-- An update of posted interrupts, a virtual APIC or leased memory does not wait for older
  stores. Marking a segment's descriptor this way also needs `markKeepsBuffer`. -/
  | postingKeepsBuffer
  -- ## Page walks and cached translations
  /-- A page walk misses its own processor's buffered stores. SDM 3A 11.1.2.2, APM 2 7.3.1. -/
  | walkSkipsBuffer
  /-- A data access faults on an entry that its own buffered store replaces. APM 2 5.5.3. -/
  | faultSkipsBuffer
  /-- A walk sets a flag in an entry while the processor's store to that entry is buffered. -/
  | markPassesStore
  /-- The dirty flag is set in a step of its own, before the write. SDM 3A 5.8. -/
  | dirtyMarkedApart
  /-- The step of `dirtyMarkedApart` marks an entry that no longer permits the write. SDM 3A 5.8. -/
  | refusingEntryMarked
  /-- A stale translation denies an access the tables now allow. SDM 3A 5.10.4.3. -/
  | spuriousPageFault
  /-- A fetch faults on a walk made any time since serializing. SDM 3A 5.10.4.3. -/
  | earlyWalkFault
  /-- A load runs before the page walk of an older access. APM 2 5.4.2. -/
  | loadPassesWalk
  -- ## Code fetched early
  /-- Code is copied early and run later, but not after newer code has run. SDM 3A 11.1.3, APM 2
  7.6.1. -/
  | staleCode
  /-- Code that another agent changed runs out of order, or is stuck. SDM 3A 11.1.3. -/
  | patchUndefined
  /-- Code fetched early under `staleCode` is kept when its own processor changes it; running it
  may be stuck until it jumps or serializes. SDM 3A 11.1.3, 14.6. -/
  | staleOwnCode
  /-- Running code that its own non-temporal stores wrote may be stuck until it serializes.
  SDM 1 10.4.6.2, 3A 14.3.1, APM 2 7.5.2. -/
  | streamedCodeMissed
  -- ## Shootdowns and startup signals
  /-- Translations are dropped for INVLPGB before the issuer's stores land. APM 3 INVLPGB. -/
  | invlpgbPassesIssuer
  /-- Translations are dropped for INVLPGB while accesses still use them. APM 3 TLBSYNC. -/
  | invlpgbSplits
  /-- A processor ends its part of another's INVLPGB before its own stores reach memory.
  APM 3 TLBSYNC. -/
  | invlpgbPassesTarget
  /-- A processor keeps prefetched code when it ends its part of an INVLPGB. APM 3 INVLPGB. -/
  | invlpgbKeepsCode
  /-- INVLPGB for one context does not wait for a processor in another. APM 3 TLBSYNC. -/
  | invlpgbSkipsBystander
  /-- INVLPGB does not wait for a processor under another ASID than the one named, or for a guest in
  another context. -/
  | invlpgbSkipsOtherAsid
  /-- INVLPGB of a 32-bit or 16-bit address drops nothing if RAX sets any of bits 56 to 52,
  against APM 3 INVLPGB. -/
  | invlpgbSeesHighBits
  /-- INIT and startup signals pass older signals, and a startup signal may never arrive.
  SDM 3A 13.6.1 and 13.7. -/
  | startupUnordered
  /-- A startup signal that arrives before INIT is taken is lost. SDM 3A 13.6.1. -/
  | startupLost
  -- ## Tearing
  /-- A misaligned access of up to 8 bytes tears inside a cache line. APM 2 7.3.2. -/
  | tearInLine
  /-- With AVX, an aligned 16-byte access tears unless it is an aligned move. SDM 3A 11.1.1. -/
  | tearAligned16
  /-- An access neither manual calls atomic is made in pieces. SDM 3A 11.2.3.1. -/
  | tearUnpromised
  /-- An element of a repeated string instruction is not atomic. APM 1 3.9.1.3. -/
  | stringElementTears
  /-- An element of a gather or scatter is not atomic. SDM 3A 11.2.3.1, APM 1 3.9.1.3. -/
  | gatherElementTears
  /-- A torn access is cut inside a cache line too, not only where lines end. Without this,
  `tearAligned16` has no effect, nor has `tearInLine` on loads. SDM 3A 11.1.1. -/
  | tearInsideLine
  /-- A torn store is cut in the middle of a cache line. -/
  | storeTearsMidLine
  /-- A torn move that starts at a multiple of 8 is cut into bytes, not 8 at a time.
  SDM 3A 11.1.1. -/
  | tearInsideWord
  /-- A torn lane, or a torn access that `tearInsideWord` does not cover, is cut into bytes, not at
  multiples of 8. SDM 3A 11.2.3.1. -/
  | tearIntoBytes
  -- ## Order and repeats of the accesses of one instruction
  /-- Independent accesses of one instruction happen in any order, apart from those under
  `loadsReorder` and `storesReorder`, and a scatter skips a lane that later lanes overwrite.
  SDM 3A 11.2.3.1, 2 VPSCATTERDD. -/
  | accessesReorder
  /-- The pieces, lanes, rows or parts of one operand, the frames that ENTER, POPA, IRET and a far
  RET read, and the operands of CMPS other than a repeated CMPSB are loaded in any order. A far
  offset, a gate's second half or a task's stack pointer may be loaded after its turn, and the
  reserved words of a save area's header out of turn. See also `readingAhead`. -/
  | loadsReorder
  /-- The pieces, lanes or rows of one operand, and the fields of FSAVE and FSTENV, are stored in
  any order. -/
  | storesReorder
  /-- Of two reordered accesses, the later one faults before the earlier one is done. SDM 3A 7.9. -/
  | laterFaultFirst
  /-- BOUND, POPA and operands accessed in two steps check and access their parts in any order. -/
  | partOrderFree
  /-- Overlapping lanes of a scatter are stored in any order. APM 4 1.3.3. -/
  | scatterOverlapReorders
  /-- Loads of one string instruction pass each other. SDM 3A 11.2.3.1, APM 2 7.2. -/
  | stringLoadsReorder
  /-- A non-temporal load passes older loads. Memory keeps no old values, so it returns any value.
  APM 4 MOVNTDQA. -/
  | nonTemporalLoadsReorder
  /-- A broadcast element is loaded once per lane. SDM 1 15.6.3, APM 2 7.4.3. -/
  | repeatedLoads
  /-- Vector arithmetic loads its operand again after checking it. APM 2 7.4.3. -/
  | floatOperandReloaded
  /-- A store wider than 8 bytes, or to a save area, that is made in pieces is made twice. APM 2
  7.4.3. -/
  | wideStoresRepeat
  /-- A 128-bit VEX masked store writes lane 0 and starts over. APM 2 7.4.3. -/
  | maskedStoreRestarts
  -- ## Late and repeated translations
  /-- Some stores of an instruction are made before it faults. SDM 3A 11.1.1. -/
  | partialStoreOnFault
  /-- A torn wide move stores some pieces before it translates others. SDM 3A 11.1.1. -/
  | tornMoveTranslatesLate
  /-- The pieces of a torn wide load use separate translations. SDM 3A 11.1.1, APM 2 5.5.3. -/
  | tornLoadTranslatesLate
  /-- The store of an unlocked read-modify-write is translated again. SDM 3A 5.10.2.2. -/
  | rmwTranslatesTwice
  /-- The second cache line of an access is translated on its own. Neither manual says. -/
  | linesTranslatedApart
  /-- An access across pages translates each of them a second time. -/
  | pagesTranslatedTwice
  -- ## What drains the buffer or serializes
  /-- Fetch, clock reads and APIC writes pass MFENCE. SDM 2 MFENCE and RDTSC, 3A 13.12.3. -/
  | mfenceOrdersDataOnly
  /-- CLFLUSH does not order stores to other lines. APM 3 CLFLUSH. -/
  | clflushOrdersNothing
  /-- MOV to CR8 does not serialize. SDM 3A 11.3. -/
  | cr8WriteKeepsBuffer
  /-- LMSW does not serialize. APM 2 7.6.4. -/
  | lmswKeepsBuffer
  /-- MOV to CR3 loads the top PAE entries before older stores land, against SDM 3A 11.3. A VMX
  exit that loads them does not wait for those stores. -/
  | pdptesPassStores
  /-- WRPKRU does not wait for older stores. SDM 2 WRPKRU. -/
  | wrpkruKeepsBuffer
  /-- A write to an APIC register does not wait for older stores. SDM 3A 13.12.3, APM 2 7.6.4. -/
  | apicWriteKeepsBuffer
  /-- WRMSR to a segment base does not serialize. APM 3 Appendix E. -/
  | segmentBaseWriteKeepsBuffer
  /-- Entering a handler, except for a page fault, does not wait for buffered stores, as SDM 2A says
  of INT n, against 3A 14.10. -/
  | deliveryKeepsBuffer
  /-- Entering the handler of a page fault does not wait for buffered stores, against
  SDM 3A 14.10. -/
  | pageFaultKeepsBuffer
  /-- Delivering an interrupt does not discard prefetched code or wait for the stores of its frame.
  SDM 3A 11.3 does not list it. -/
  | interruptKeepsPrefetch
  -- ## Addresses and segments
  /-- An offset must be canonical before the FS or GS base is added. APM 2 1.1.3 against 4.5.3. -/
  | offsetCheckedBeforeBase
  /-- The base of FS, GS or a system table must be canonical for a 64-bit address. -/
  | baseChecked64
  /-- The base of FS, GS or a system table must be canonical for a 32-bit address too.
  AMD erratum 1372. -/
  | baseChecked32
  /-- An access past the last address raises #GP if its FS or GS base and offset are negative. -/
  | basedWrapFaults
  /-- The address of the last byte is checked on its own. Intel erratum SRF41. -/
  | lastByteChecked
  /-- An operand whose end is out of range faults before its start is checked. SDM 3A 7.9. -/
  | endFaultsFirst
  /-- An access through a null SS raises #GP. APM 2 4.5.1. -/
  | nullSsRaisesGp
  /-- A tagged address in SS raises #GP. AMD erratum 1453. -/
  | taggedSsRaisesGp
  /-- With AMD's address tags on, every segment prefix counts in 64-bit code. APM 2 2.5.2. -/
  | taggedPrefixesCount
  /-- The address of a page fault has any value in place of AMD's tag. APM 2 5.10.3. -/
  | faultTagFree
  /-- An access may pass the end of a 4 GB segment. SDM 3A 6.3. -/
  | largestLimitWraps
  /-- A data access past 4 GB wraps in a segment whose base is not zero. -/
  | basedLimitWraps
  /-- Any tail of an operand past the end of the address range wraps or not, and lanes or halves get
  their own address or not. -/
  | wrapFree
  /-- The upper half of a 256-bit operand or a 512-bit load has its own address and checks. -/
  | upperHalfApart
  /-- The upper half of a 512-bit store has its own address and checks. AMD erratum 1469. -/
  | wideStoreHalvesApart
  /-- An XSAVE area or an aligned 512-bit store without a mask faults first if the upper half of
  its first 64 bytes wraps at 4 GB. -/
  | alignedWrapFaults
  /-- Some EVEX instructions misread RSP. AMD erratum 1513. -/
  | evexMisreadsRsp
  -- ## Alignment
  /-- An operand that must be aligned reports a segment fault first. -/
  | segmentBeforeAlignment
  /-- In 64-bit mode a bad end of a small operand faults before its alignment. -/
  | endBeforeAlignment
  /-- The segment of the first active lane is checked before alignment. -/
  | firstLaneBeforeAlignment
  /-- Alignment checking covers vectors. SDM 3A 7.15. -/
  | vectorAlignmentChecked
  /-- Alignment checking wants a vector aligned to more than 16 bytes. -/
  | wideAlignmentChecked
  /-- Alignment checking covers masked operands. APM 4 3.2.2. -/
  | maskedAlignmentChecked
  /-- Alignment checking wants a masked operand aligned to more than its lane. -/
  | maskedWholeAligned
  /-- Alignment checking covers MASKMOVQ and MASKMOVDQU. SDM 2 MASKMOVQ. -/
  | maskmovAlignmentChecked
  /-- An aligned move with no active lane checks alignment. SDM 2A 2.8.1, APM 4 MOVAPS. -/
  | idleMoveAligned
  /-- Alignment checking refuses FNSAVE and FRSTOR. SDM 3A 7.15. -/
  | x87AreaAlignmentChecked
  /-- A misaligned save area raises #AC if checking is on. SDM 2 FXSAVE. -/
  | areaAlignmentChecked
  /-- CMPccXADD needs alignment. APX 4.2.9 against SDM 2A 2.6.2. -/
  | cmpccxaddAligned
  /-- MOVDIR64B needs an aligned offset. SDM 2 MOVDIR64B. -/
  | movdir64bOffsetAligned
  /-- MOVDIR64B checks the alignment of its destination before it loads. -/
  | movdir64bAlignmentFirst
  /-- A misaligned lock inside a line counts as a bus lock. APM 2 7.3.3. -/
  | misalignedBusLock
  -- ## Invalid and overlong instructions
  /-- Invalid bytes are fetched up to any length that an instruction could have. APM 2 Table 8-9. -/
  | invalidLengthFree
  /-- Without AVX-512, bytes that start like EVEX are fetched to the length of BOUND. -/
  | evexReadAsBound
  /-- UD0 (SDM 2 UD) and UD1 (APM 3 UD0) may raise #UD before their operand is fetched. -/
  | udSkipsOperand
  /-- An instruction that is too long fetches more bytes before it faults. Intel erratum SPR60. -/
  | overlongFetchesOn
  /-- An instruction that is too long fetches its sixteenth byte before it faults. -/
  | overlongFetchesNext
  -- ## Reserved bits of an encoding
  /-- VEX.L set on a scalar instruction is unpredictable, here #UD. SDM 2 ADDSS. -/
  | scalarVexLength
  /-- F3 90 with REX.B, where vendors differ, raises #UD. SDM 2A 2.1.1, APM 3 1.2.6. -/
  | pauseWithRexInvalid
  /-- A reserved immediate bit of CMPPS raises #UD. SDM 2 CMPPS. -/
  | cmppsImmediate
  /-- A reserved immediate bit of ROUNDPS raises #UD. SDM 2 and APM 4 ROUNDPS. -/
  | roundImmediate
  /-- A reserved immediate bit of VPCMP raises #UD. SDM 2C and APM 4 VPCMPD. -/
  | vpcmpImmediate
  /-- A reserved immediate bit of VGETMANT raises #UD. SDM 2C VGETMANTPD. -/
  | vgetmantImmediate
  /-- A reserved immediate bit of VRANGE raises #UD. SDM 2C VRANGEPD. -/
  | rangeImmediate
  /-- A reserved immediate bit of VMINMAX raises #UD. AVX10.2 11.2. -/
  | minmaxImmediate
  /-- EVEX zeroing without a mask is ignored. AMD erratum 1339. -/
  | zeroingIgnored
  /-- The EVEX broadcast bit on a register is ignored. AMD erratum 1339. -/
  | broadcastIgnored
  /-- Instructions on masks, non-temporal stores and stores of one lane ignore EVEX zeroing.
  VPMOVM2D, VPMOVM2Q, VPMOVD2M and VPMOVQ2M ignore the broadcast bit. AMD erratum 1339 has
  all but the instructions on masks and non-temporal stores. -/
  | storeEvexBitIgnored
  /-- Outside 64-bit mode the fifth bit of a vector number is ignored. AMD erratum 1339. -/
  | highVectorIgnored
  /-- The fourth bit of a mask number is ignored. AMD erratum 1332. -/
  | highMaskIgnored
  /-- The fifth bit of a mask or tile number is ignored. APX 3.1.2.3.3. -/
  | apxMaskIgnored
  /-- Outside 64-bit mode VZEROUPPER ignores the top bit of `vvvv`. -/
  | vzeroupperField
  /-- A move from a tile row ignores X. -/
  | tileRowField
  /-- VCOMX ignores the length bits. AVX10.2 8.1. -/
  | comxLength
  /-- An MSR instruction with an immediate ignores EVEX.W. APX 6.49. -/
  | msrImmediateW
  /-- HRESET ignores its ModRM byte. SDM 2A HRESET. -/
  | hresetOperand
  -- ## Doubtful encodings that run
  /-- A stray 66, F2 or F3 prefix on `0F 01` is ignored unless another choice names the form. -/
  | systemPrefixIgnored
  /-- A stray prefix on CLAC, STAC or an SVM instruction other than STGI and SKINIT is ignored. -/
  | kernelPrefixIgnored
  /-- A stray prefix on MONITOR, MWAIT, MONITORX or MWAITX is ignored. -/
  | waitPrefixIgnored
  /-- A stray prefix on XGETBV or XSETBV is ignored. -/
  | xcrPrefixIgnored
  /-- A stray prefix on RDPKRU or WRPKRU is ignored. -/
  | pkruPrefixIgnored
  /-- A stray prefix on CLZERO is ignored. -/
  | clzeroPrefixIgnored
  /-- A stray prefix on RDPRU is ignored. -/
  | rdpruPrefixIgnored
  /-- MOVBE runs with both 66 and REX.W. SDM 2A 2.2.1.2. -/
  | movbeTwoSizes
  /-- VERW runs with LOCK. -/
  | lockedVerw
  /-- LOCK is ignored on RMPUPDATE outside 64-bit mode. -/
  | lockedRmpupdate
  /-- A move of CR8 runs with both LOCK and REX.R. APM 3 MOV CRn. -/
  | lockedCr8WithRex
  /-- CLWB runs under VEX or EVEX. -/
  | clwbUnderVex
  /-- VPERMQ and VPERMPD run with W clear. -/
  | vpermqWithoutW
  /-- Outside 64-bit mode VPEXTRD and VPINSRD run with W set. APM 4 VPEXTRD. -/
  | laneMoveWithW
  /-- A register above 15 names a tile row. APX 3.1.2.3.3 against ISE 3.6. -/
  | tileRowHighRegister
  /-- Truncation of BF16 accepts an embedded mode. AVX10.2 12.1 lists none. -/
  | bf16TruncationQuiet
  /-- SKINIT runs if only the SVM lock is listed. The fault list of APM 3 SKINIT against its
  pseudocode. -/
  | skinitWithSvmLock
  /-- TDCALL is decoded in a virtual machine. -/
  | tdcallInGuest
  -- ## Integer instructions
  /-- OF after SAR by more than one need not be clear. -/
  | sarFreesOverflow
  /-- A shift of memory by zero does not store. Neither manual says. -/
  | shiftByZeroSkipsStore
  /-- ZF is undefined after a bit test. APM 3 BT. -/
  | bitTestFreesZero
  /-- A bit test accesses only the byte that holds the bit. SDM 2 BT. -/
  | bitTestByteAccess
  /-- BSF and BSR of zero clear the upper half of their destination. SDM 2A BSF, note 1. -/
  | zeroScanClearsUpperHalf
  /-- BSF and BSR change only ZF. SDM 2A BSF, note 2. -/
  | scanKeepsFlags
  /-- AAS tests all of AL. APM 3 AAS. -/
  | aasTestsByte
  /-- AAA and AAS carry nothing from AL into AH. APM 3 AAA, AAS. -/
  | digitsApart
  /-- CMOV skips its load when the condition is false. APM 3 CMOVcc. -/
  | cmovSkipsLoad
  /-- A CMPXCHG that fails writes its register back. SDM 2 CMPXCHG. -/
  | failedCmpxchgWrites
  /-- An unlocked update that reads no flag sets its flags before its store faults. -/
  | flagsBeforeStore
  /-- PREFETCHW marks its page dirty. -/
  | prefetchwMarks
  -- ## Stack and near calls
  /-- POP to memory from a 16-bit stack addresses its operand with a stack pointer that carries past
  16 bits. SDM 3B 25.31.1. -/
  | narrowPopCarries
  /-- ENTER on a 16-bit stack carries into the upper bits of the frame pointer. -/
  | narrowStackCarries
  /-- POPA does not read the saved stack pointer. SDM 2 POPA. -/
  | popaSkipsSlot
  /-- ENTER, PUSHA and a far CALL check and store one slot after another. -/
  | wordsPushedInOrder
  /-- A CALL to a bad target checks its stack slot first. -/
  | badCallChecksStack
  /-- A near CALL to a bad target pushes before it faults. -/
  | badCallPushes
  /-- A taken conditional branch that ends its code segment raises #GP. AMD erratum 1499. -/
  | lastBranchFaults
  -- ## Strings and ports
  /-- REP MOVS that overwrites its source through another mapping stores any value. -/
  | aliasedCopyUndefined
  /-- A repeated string instruction goes on after it is overwritten. -/
  | repOutlivesCode
  /-- REP with 32-bit addresses first clears upper halves: RCX, and pointers of MOVS and STOS. -/
  | repClearsUpper
  /-- REP with 32-bit addresses clears the upper halves of pointers of LODS, CMPS and SCAS. -/
  | repLoadClearsUpper
  /-- REP with 32-bit addresses clears upper halves for INS and OUTS. -/
  | repPortClearsUpper
  /-- REP MOVS raises #GP in place of #SS. -/
  | repMovsRaisesGp
  /-- The target of REP MOVS faults before its source. -/
  | repTargetFaultsFirst
  /-- REP MOVS and STOS check the next target as for a load, or the last element again. -/
  | repProbesTarget
  /-- CMPS, other than REPE CMPSB, checks the operand at RDI first. -/
  | cmpsChecksRdiFirst
  /-- REPE CMPSB checks the operand at RDI first. -/
  | repeCmpsbChecksRdiFirst
  /-- An interrupted comparison of strings shows the flags it began with. SDM 2B REPE. -/
  | suspendShowsOldFlags
  /-- A comparison of strings stopped by a single step shows the flags it began with. -/
  | stepShowsOldFlags
  /-- The operand of INS or OUTS faults before permission is checked. APM 2 8.5. -/
  | portOperandFirst
  /-- With a count of zero, REP INS or OUTS does nothing. SDM 2 REP, APM 3 1.2.6. -/
  | emptyPortRepIdle
  /-- A port map that starts at E000H or above is refused. SDM 1 20.5.2. -/
  | highPortMapRefused
  -- ## Vector arithmetic
  /-- One half of a 256-bit dot product faults before the other adds. AMD erratum 1288. -/
  | vdppsHalvesApart
  /-- An SSE instruction of several steps sets its status flags, and then starts again. -/
  | legacyFormRestarts
  /-- VREDUCE flushes only a masked underflow. SDM 1 10.2.3.3. -/
  | reduceKeepsDenormal
  /-- VFIXUPIMM treats exceptions as masked. SDM 2C VFIXUPIMMPD. -/
  | fixupNeverFaults
  /-- With denormals read as zero, VSCALEF misses one range of underflows. -/
  | scaleLosesUnderflow
  /-- A fine estimate of a power of two need not be exact. APM 4 VRCP14PD. -/
  | estimateOnlyBounded
  /-- Half-precision estimates flush denormal operands and results. APM 4 VRCPPH. -/
  | halfEstimateFlushes
  /-- VCVTPS2PH checks its store before it records exceptions. SDM 3A 7.9. -/
  | halfStoreFaultsFirst
  /-- A 16-bit overflow or underflow that faults raises, or not, what it would if masked. SDM 2
  VCVTPS2PH. -/
  | halfFaultFlagsFree
  /-- VCVT2PS2PHX treats exceptions as masked. AVX10.2 9.2. -/
  | vcvt2ps2phxNeverFaults
  /-- VPCMPESTRI and VPCMPESTRM ignore VEX.W. APM 4 VPCMPESTRI. -/
  | pcmpstrLengthNarrow
  /-- A text comparison sets its flags, and then faults on the operand it has read. -/
  | pcmpstrFlagsBeforeFault
  -- ## Partial and masked operands
  /-- A 256-bit VMOVDDUP reads only the lanes it uses. -/
  | vmovddupReadsLess
  /-- An SSE instruction reads only the half of its operand that it uses. SDM 2 UNPCKLPS. -/
  | unpackReadsHalf
  /-- Outside 64-bit mode the unused half of an SSE operand must be in the segment. -/
  | halfReadChecksWhole
  /-- A masked shift of words reads its inactive lanes. SDM 2 PSLLW. -/
  | wordShiftReadsAll
  /-- VCVT2PS2PHX reads its inactive lanes. AVX10.2 9.2. -/
  | vcvt2ps2phxReadsAll
  /-- An unselected lane of a masked access is translated. SDM 2 VMASKMOV, APM 2 5.4.2. -/
  | unselectedLaneTranslated
  /-- An unselected lane of a VEX masked move faults. APM 4 VMASKMOVPS. -/
  | maskedLaneFault
  /-- A masked access is first tried without its mask. -/
  | maskedTriedWhole
  /-- A compress or VEX masked store is first tried without its mask too, and a masked operand has
  one address and matches breakpoints as a whole. -/
  | maskedMadeWhole
  /-- A masked access reports any of its bytes that faults. -/
  | maskedFaultAnywhere
  /-- A masked access checks both ends against the segment before any page. -/
  | maskedRangeFirst
  /-- A masked store first checks its first and last active byte. -/
  | maskedStoreProbesEnds
  /-- A compress with no mask stores as if under a full mask. -/
  | compressStoresLanes
  /-- MASKMOVQ and MASKMOVDQU check unselected bytes. SDM 2 MASKMOVQ. -/
  | maskmovChecksAll
  /-- MASKMOVQ and MASKMOVDQU check their operand as 8-byte accesses. -/
  | maskmovHalvesChecked
  /-- MASKMOVDQU checks its upper half first. -/
  | maskmovUpperFirst
  -- ## Gathers, scatters and tile moves
  /-- After some progress the fault of a gather, scatter or tile move waits for the next attempt. -/
  | gatherDefersFault
  /-- A gather, scatter or tile move tries lanes or rows above a fault. -/
  | laterLanesTried
  /-- A tile load or store stops between rows for an interrupt. -/
  | tileStopsForInterrupt
  /-- A gather or scatter that faults clears the mask below the fault. -/
  | gatherClearsLowerMask
  /-- A gather that faults rewrites every lane of the mask as all ones or zero. -/
  | gatherTidiesMask
  /-- A gather that faults rewrites the selected lanes of the mask and clears the rest. -/
  | gatherTidiesUsedMask
  /-- A gather or scatter that faults clears the unused bits of its mask register. -/
  | opmaskTidied
  /-- A gather that faults clears the unused part of its destination or mask. -/
  | gatherClearsUnused
  /-- A gather that faults clears its vector mask above the vector length. -/
  | gatherCutsMask
  /-- A VEX gather that faults after progress clears its destination above the vector length. -/
  | vexGatherCutsResult
  /-- An EVEX gather that faults after progress clears its destination above the vector length. -/
  | evexGatherCutsResult
  /-- A gather that faults at once clears its destination above the vector length. -/
  | idleGatherCutsResult
  -- ## Disabled state
  /-- Under `avxMayNeedSse`, VEX forms need SSE enabled. APM 4 VPERMD, VTESTPS. -/
  | vexNeedsSse
  /-- Under `avxMayNeedSse`, AVX-512 forms need SSE enabled. APM 4 3.2.1. -/
  | evexNeedsSse
  /-- Under `avxMayNeedSse`, VLDMXCSR and VSTMXCSR ignore CR0.EM. -/
  | vexMxcsrIgnoresEm
  /-- VLDMXCSR and VSTMXCSR are invalid while XCR0 disables AVX. APM 4 LDMXCSR. -/
  | vexMxcsrNeedsAvx
  /-- MASKMOVQ needs CR4.OSFXSR. APM 5 MASKMOVQ. -/
  | maskmovqNeedsSse
  /-- With CR4.OSFXSR clear, FXSAVE and FXRSTOR move the SSE registers, or leave out MXCSR. SDM 2A
  FXSAVE. -/
  | fxsaveWithoutSseFree
  /-- An instruction that names a register twice first faults for disabled state. -/
  | repeatCheckedLast
  -- ## x87
  /-- An x87 function gives any result outside its domain. -/
  | outsideDomainFree
  /-- FSCALE by zero and a remainder by infinity can underflow. SDM 2 FSCALE, FPREM, FPREM1. -/
  | identityUnderflows
  /-- A partial remainder need not clear the quotient bits. SDM 2 FPREM, FPREM1. -/
  | partialQuotientFree
  /-- Precision control 1 is reserved, so any is used. SDM 1 8.1.5.2, APM 1 6.2.3.2. -/
  | reservedPrecision
  /-- Condition codes that an x87 instruction does not set are undefined. SDM 2 and APM 5 FADD. -/
  | unsetCodesFree
  /-- FCOMI keeps OF, SF and AF. APM 1 6.5. -/
  | fcomiKeepsFlags
  /-- FCOMI clears C1. SDM 2 FCOMI, APM 5 FUCOMI. -/
  | fcomiClearsC1
  /-- A stopped x87 comparison reports no outcome. SDM 2 FCOM, APM 1 6.8.6.2. -/
  | stoppedCompareSilent
  /-- FLD does not push a denormal whose exception is unmasked. APM 1 6.8.6.2. -/
  | denormalLoadStops
  /-- An x87 store that an exception stops still checks its address. -/
  | stoppedStoreChecked
  /-- An x87 instruction on registers loses the data pointer. SDM 1 8.1.8, APM 2 11.5.10. -/
  | dataPointerLost
  /-- With CR0.NE clear, MMX raises #MF instead of waiting, and a single-step trap that a load of SS
  held back comes first. -/
  | errorSignalFree
  /-- An interrupt that STI or a load of SS delays is taken before #MF. -/
  | x87ErrorEndsDelay
  -- ## MMX
  /-- CVTPI2PS from memory uses the MMX unit. SDM 2 and APM 5 CVTPI2PS. -/
  | cvtpi2psEntersMmx
  /-- CVTPI2PD from memory uses the MMX unit. APM 5 CVTPI2PD. -/
  | cvtpi2pdEntersMmx
  /-- An MMX load resets the x87 stack top, and then faults on an operand it has found. -/
  | mmxResetsTopFirst
  /-- An MMX store that faults keeps the x87 stack top. SDM 3A 7.5. -/
  | mmxFaultKeepsTop
  /-- A MASKMOVQ that faults keeps the x87 state. SDM 3A 7.5, APM 2 8.1.2. -/
  | maskmovqFaultKeepsX87
  -- ## Save areas
  /-- A save area and its header are checked in any order, except by XSAVES and XRSTORS. -/
  | areaChecksFree
  /-- XSAVES and XRSTORS check their area in any order. -/
  | supervisorAreaChecksFree
  /-- An x87 or FXSAVE area faults at its two ends first. -/
