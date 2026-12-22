




















      alwaysOn := [.graniteRapids] }
      alwaysOn := [.sapphireRapids, .emeraldRapids] }
      neverOn := [.cascadeLake, .iceLake, .sapphireRapids, .emeraldRapids, .graniteRapids] }
      neverOn := [.iceLake, .sapphireRapids, .emeraldRapids, .graniteRapids, .zen4, .zen5] }
      neverOn := [.skylake, .cascadeLake, .iceLake, .graniteRapids]
      neverOn := [.skylake, .cascadeLake, .iceLake, .sapphireRapids, .emeraldRapids]
    { onAmd with neverOn := [.zen5], alwaysOn := [.zen1, .zen2, .zen3, .zen4] }
    { onBoth with
    { onBoth with alwaysOn := intelChips ++ [.zen2, .zen3, .zen4, .zen5] }
    { onBoth with neverOn := [.skylake, .cascadeLake, .iceLake] ++ kernelAmdChips }
    { onBoth with neverOn := [.skylake, .cascadeLake, .iceLake], alwaysOn := fromSapphireRapids }
    { onBoth with neverOn := [.skylake, .cascadeLake], alwaysOn := fromIceLake }
    { onBoth with neverOn := [.zen1, .zen2, .zen4, .zen5], alwaysOn := intelChips }
    { onBoth with neverOn := [.zen2, .zen3, .zen4, .zen5], alwaysOn := intelChips }
    { onBoth with neverOn := [.zen2, .zen3, .zen4, .zen5], alwaysOn := intelChips }
    { onBoth with neverOn := [.zen5], alwaysOn := intelChips ++ [.zen2, .zen3, .zen4] }
    { onBoth with neverOn := [.zen5], alwaysOn := intelChips ++ [.zen2] }
    { onBoth with neverOn := intelChips ++ [.zen2, .zen3, .zen4, .zen5] }
    { onBoth with neverOn := intelChips, alwaysOn := [.zen2, .zen3, .zen4, .zen5] }
    { onBoth with neverOn := intelChips, alwaysOn := [.zen2, .zen3, .zen4, .zen5] }
    { onBoth with neverOn := intelChips, alwaysOn := [.zen2, .zen3, .zen4, .zen5] }
    { onBoth with neverOn := intelChips, alwaysOn := [.zen4, .zen5] }
    { onBoth with neverOn := intelChips, alwaysOn := kernelAmdChips ++ [.zen2] }
    { onBoth with neverOn := kernelAmdChips ++ fromSapphireRapids ++ [.zen2] }
    { onIntel with
    { onIntel with
    { onIntel with
    { onIntel with neverOn := fromIceLake, alwaysOn := [.skylake, .cascadeLake] }
  (intel amd : Policy)
  (neverOn alwaysOn : List Chip)
  -- ## Addresses and segments
  -- ## Alignment
  -- ## Branch tracking and transactions
  -- ## Breakpoints
  -- ## Changes of width
  -- ## Code fetched early
  -- ## Control registers and paging modes
  -- ## Delivery
  -- ## Descriptors and segment loads
  -- ## Disabled state
  -- ## Doubtful encodings that run
  -- ## EPT and the virtual APIC
  -- ## Far transfers
  -- ## Gathers, scatters and tile moves
  -- ## INIT and the APIC
  -- ## Integer instructions
  -- ## Invalid and overlong instructions
  -- ## Late and repeated translations
  -- ## MMX
  -- ## Nested paging and AVIC
  -- ## Order and repeats of the accesses of one instruction
  -- ## Other system instructions and registers
  -- ## Page walks and cached translations
  -- ## Partial and masked operands
  -- ## Reserved bits of an encoding
  -- ## Save areas
  -- ## Shadow stacks
  -- ## Shootdowns and startup signals
  -- ## Single steps, held traps and the resume flag
  -- ## Stack and near calls
  -- ## Store buffers
  -- ## Strings and ports
  -- ## SVM entries
  -- ## SVM intercepts and exits
  -- ## Tasks
  -- ## Tearing
  -- ## Timers in guests
  -- ## Vector arithmetic
  -- ## Virtual machines
  -- ## Virtual-8086 mode and virtual interrupts
  -- ## VMX entries
  -- ## VMX exits
  -- ## What drains the buffer or serializes
  -- ## x87
  | .aasTestsByte => { onAmd with neverOn := amdChips }
  | .absentEntryUnmarked => { onAmd with neverOn := kernelAmdChips }
  | .accessesReorder => onBoth
  | .aliasedCopyUndefined => { onBoth with neverOn := [.zen1, .zen2, .zen4] }
  | .alignedWrapFaults => { onAmd with neverOn := [.zen5], alwaysOn := [.zen3, .zen4] }
  | .amd => fun d => d.standing.amd
  | .apicCornersFree => { onBoth with neverOn := kernelAmdChips }
  | .apicErrorsFree => onAmd
  | .apicExitsOptional => { onIntel with neverOn := intelChips }
  | .apicPageIgnoresAsid => { onAmd with neverOn := [.zen4, .zen5] }
  | .apicPageMissed => { onIntel with neverOn := intelChips }
  | .apicWriteKeepsBuffer => onBoth
  | .apxMaskIgnored => onBoth
  | .areaAlignmentChecked => { onBoth with neverOn := intelChips ++ [.zen2, .zen3, .zen4, .zen5] }
  | .areaChecksFree => { onBoth with neverOn := kernelChips }
  | .areaEndsChecked => { onBoth with alwaysOn := everyChip }
  | .areaFieldsJoined => onBoth
  | .areaStartChecked =>
  | .arplNeedsWritable => { onBoth with neverOn := everyChip }
  | .avicFree => { onAmd with neverOn := [.zen4, .zen5] }
  | .badCallChecksStack => { onBoth with alwaysOn := kernelChips }
  | .badCallPushes => { onBoth with neverOn := kernelAmdChips, alwaysOn := intelChips }
  | .badDecimal => { onBoth with neverOn := everyChip }
  | .badStackInternal => { onBoth with neverOn := intelChips ++ [.zen3] }
  | .bareTokenBlockChecked => { onBoth with neverOn := fromSapphireRapids ++ kernelAmdChips }
  | .baseChecked32 => onAmd
  | .baseChecked64 => { onAmd with alwaysOn := [.zen4, .zen5] }
  | .basedLimitWraps => { onIntel with neverOn := intelChips }
  | .basedWrapFaults => { onAmd with neverOn := [.zen5] }
  | .bf16ScaleKeepsNan | .bf8SparesInfinity | .hf8SparesInfinity | .biasesAdjacent
  | .bf16TruncationQuiet => onBoth
  | .biasSkipsDenormal => onNeither
  | .bitTestByteAccess => { onBoth with neverOn := everyChip }
  | .bitTestFreesZero => { onAmd with neverOn := amdChips }
  | .boundsBaseUnchecked => { onIntel with neverOn := intelChips }
  | .breakpointAfterMovSs => { onAmd with alwaysOn := kernelAmdChips }
  | .broadcastIgnored => { onAmd with neverOn := [.zen5], alwaysOn := [.zen4] }
  | .bsf | .bsr | .tzcnt | .lzcnt | .blsi | .blsmsk | .blsr | .andn | .bextr | .bzhi | .aaa | .aas
  | .clflushOrdersNothing => onAmd
  | .clrssbsyAlignedFirst => { onBoth with neverOn := fromSapphireRapids }
  | .clrssbsyKeepsStack => { onAmd with neverOn := [.zen5] }
  | .clwbUnderVex => { onIntel with neverOn := fromIceLake }
  | .clzeroFaultsInLine => { onAmd with neverOn := amdChips }
  | .clzeroPrefixIgnored =>
  | .cmovSkipsLoad => { onAmd with neverOn := amdChips }
  | .cmpccxaddAligned => onBoth
  | .cmppsImmediate => { onIntel with neverOn := intelChips }
  | .cmpsChecksRdiFirst =>
  | .commandBitsUnchecked => { onIntel with neverOn := [.iceLake, .sapphireRapids] }
  | .compressStoresLanes => { onAmd with neverOn := [.zen5], alwaysOn := [.zen4] }
  | .comxLength => onBoth
  | .controlMove => { onIntel with neverOn := intelChips }
  | .controlsKeepTlb => { onBoth with neverOn := kernelChips }
  | .controlsNeedFlush => { onAmd with neverOn := [.zen4, .zen5] }
  | .cr0DropsUnused => { onAmd with neverOn := kernelAmdChips }
  | .cr3DropsUnused => { onBoth with neverOn := kernelChips }
  | .cr8WriteKeepsBuffer => onBoth
  | .cvtpi2pdEntersMmx => { onAmd with neverOn := amdChips }
  | .cvtpi2psEntersMmx => { onBoth with neverOn := everyChip }
  | .daa | .das | .aam | .aad | .rolImm | .rorImm | .shld | .shrd | .longShld | .longShrd | .bswap16
  | .dataPointerCut => { onIntel with neverOn := fromIceLake }
  | .dataPointerLost => { onBoth with neverOn := everyChip }
  | .deadlineWriteInterrupts => onIntel
  | .debugAliasResolved => { onAmd with neverOn := kernelAmdChips }
  | .debugBitsFree => { onBoth with neverOn := kernelAmdChips ++ [.iceLake] }
  | .debugExitKeepsControls => { onAmd with neverOn := kernelAmdChips }
  | .debugSetsBusLockBit => { onBoth with neverOn := [.zen5], alwaysOn := fromSapphireRapids }
  | .debugTrapsInexact => onBoth
  | .deliveryKeepsBuffer => onBoth
  | .denormalLoadStops => { onAmd with neverOn := amdChips }
  | .descriptorCheckedWhole => { onBoth with neverOn := kernelAmdChips, alwaysOn := intelChips }
  | .digitsApart => { onAmd with neverOn := amdChips }
  | .directFarUntracked => { onBoth with neverOn := fromSapphireRapids }
  | .dirtyMarkedApart => onBoth
  | .disabledPortBreakpoint => onBoth
  | .disabledSlotsReported =>
  | .doubleFaultFrameFree => { onBoth with neverOn := kernelChips }
  | .droppedSegmentKeepsBase => onAmd
  | .earlierVectorFirst => { onAmd with neverOn := [.zen3] }
  | .earlyWalkFault => onIntel
  | .emptyPortRepIdle => { onBoth with neverOn := everyChip }
  | .endBeforeAlignment => { onBoth with neverOn := intelChips, alwaysOn := kernelAmdChips }
  | .endbranchBeforeLength => { onBoth with neverOn := fromSapphireRapids }
  | .endFaultsFirst => { onBoth with alwaysOn := intelChips ++ [.zen2, .zen3, .zen4] }
  | .enqcmdTargetFirst => { onIntel with neverOn := fromSapphireRapids }
  | .entryKeepsBuffer => { onBoth with neverOn := kernelAmdChips }
  | .entryTrimsTpr => onIntel
  | .errorCodeFree => { onBoth with neverOn := kernelChips }
  | .errorSignalFree => { onBoth with neverOn := kernelAmdChips }
  | .estimateOnlyBounded => { onAmd with neverOn := [.zen4, .zen5] }
  | .evexGatherCutsResult => { onBoth with alwaysOn := intelChips ++ [.zen4, .zen5] }
  | .evexMisreadsRsp => onAmd
  | .evexNeedsSse => { onAmd with neverOn := [.zen4, .zen5] }
  | .evexReadAsBound => { onBoth with alwaysOn := [.zen2, .zen3] }
  | .exitAddressNarrow => { onIntel with neverOn := intelChips }
  | .exitBeforeDeviceFault => { onIntel with neverOn := intelChips }
  | .exitControlsNarrow =>
  | .exitDropsHeldStep => { onIntel with neverOn := intelChips }
  | .exitFetchesCode => { onAmd with neverOn := [.zen3, .zen4] }
  | .exitKeepsBuffer => { onBoth with neverOn := intelChips }
  | .exitLosesUpperHalves => { onBoth with neverOn := kernelChips }
  | .exitReadsDescriptors => onAmd
  | .exitSetsRf => { onAmd with neverOn := [.zen4, .zen5] }
  | .exitsIgnoreInterruptShadow => { onIntel with neverOn := intelChips }
  | .extrq | .insertq => { onAmd with neverOn := amdChips }
  | .failedCmpxchgWrites => { onIntel with neverOn := intelChips }
  | .failedEntryLoads => { onIntel with neverOn := intelChips }
  | .failedRandom => onAmd
  | .farCallPushesFirst => { onIntel with neverOn := intelChips }
  | .farShadowWhole => { onIntel with alwaysOn := fromSapphireRapids }
  | .farTargetWhole => { onIntel with neverOn := intelChips }
  | .faultClearsRf => { onBoth with neverOn := intelChips }
  | .faultResetsFields =>
  | .faultSkipsBuffer => { onAmd with neverOn := [.zen3, .zen4, .zen5] }
  | .faultTagFree => { onAmd with neverOn := [.zen4, .zen5] }
  | .fcomiClearsC1 => { onBoth with neverOn := everyChip }
  | .fcomiKeepsFlags => { onAmd with neverOn := amdChips }
  | .fetchBitNeedsNxe => { onAmd with neverOn := kernelAmdChips }
  | .firstLaneBeforeAlignment =>
  | .fixupNeverFaults => { onIntel with neverOn := intelChips }
  | .flagsBeforeStore => onIntel
  | .floatOperandReloaded => { onBoth with neverOn := [.zen3, .zen4, .zen5] }
  | .frameFaultsReorder => onBoth
  | .framePaddingFree => { onBoth with neverOn := kernelChips }
  | .framePushedInOrder => { onBoth with alwaysOn := kernelChips }
  | .fredDropsStiDelay => onIntel
  | .free f => f.standing
  | .fxsaveWithoutSseFree => { onBoth with neverOn := kernelChips }
  | .gateLoadsWideStack => { onBoth with neverOn := kernelChips }
  | .gateRightsFree => { onBoth with neverOn := intelChips }
  | .gateTargetCheckedFirst => { onBoth with neverOn := kernelChips }
  | .gatherClearsLowerMask => { onBoth with alwaysOn := [.zen2, .zen3, .zen4, .zen5] }
  | .gatherClearsUnused => { onBoth with neverOn := intelChips ++ [.zen2, .zen3, .zen4, .zen5] }
  | .gatherCutsMask => { onBoth with neverOn := [.zen2, .zen3, .zen4, .zen5] }
  | .gatherDefersFault => onBoth
  | .gatherElementTears => { onBoth with neverOn := everyChip }
  | .gatherTidiesMask => { onBoth with neverOn := amdChips, alwaysOn := intelChips }
  | .gatherTidiesUsedMask => { onBoth with neverOn := everyChip }
  | .gdFaultClearsRf => { onBoth with neverOn := kernelAmdChips, alwaysOn := intelChips }
  | .guestInterruptShadowHoldsTraps => onAmd
  | .guestRipWide => { onIntel with neverOn := fromIceLake }
  | .guestSwitchKeepsPrefetch => onBoth
  | .halfEstimateFlushes => onAmd
  | .halfFaultFlagsFree => { onBoth with neverOn := kernelChips }
  | .halfReadChecksWhole => { onBoth with alwaysOn := kernelAmdChips }
  | .halfStoreFaultsFirst =>
  | .headerTailChecked => { onBoth with neverOn := kernelChips }
  | .heldEventNotIdle => { onAmd with neverOn := [.zen5] }
  | .heldStepTraps => { onBoth with neverOn := kernelChips }
  | .heldTrapFree => onBoth
  | .highMaskIgnored => { onAmd with neverOn := [.zen5], alwaysOn := [.zen4] }
  | .highPortMapRefused => { onBoth with neverOn := kernelChips }
  | .highShadowOnJump => { onAmd with neverOn := kernelAmdChips }
  | .highShadowOnReturn => onAmd
  | .highVectorIgnored => { onAmd with neverOn := [.zen5], alwaysOn := [.zen4] }
  | .hostShadowEnds => { onAmd with neverOn := kernelAmdChips }
  | .hresetOperand => onBoth
  | .identityUnderflows => { onIntel with neverOn := intelChips }
  | .idleExitFieldsFree => { onIntel with neverOn := intelChips }
  | .idleGatherCutsResult => { onBoth with neverOn := intelChips ++ [.zen2, .zen3, .zen4, .zen5] }
  | .idleMoveAligned => { onBoth with neverOn := intelChips ++ [.zen4, .zen5] }
  | .inactiveControlsAct => { onIntel with neverOn := intelChips }
  | .initBeforeStep => { onBoth with neverOn := kernelAmdChips }
  | .initKeepsControls => { onAmd with neverOn := kernelAmdChips }
  | .initKeepsCr8 => { onAmd with neverOn := [.zen4, .zen5] }
  | .initLowered => { onBoth with neverOn := kernelAmdChips ++ [.sapphireRapids] }
  | .initUpperHalvesFree => { onBoth with neverOn := kernelChips }
  | .injectedControlFaultCounts => { onIntel with neverOn := intelChips }
  | .injectedIntSteps => { onIntel with neverOn := intelChips }
  | .injectedNmiBlocks => { onIntel with neverOn := intelChips }
  | .instructionTimesOut => onIntel
  | .int1ExitKeepsRf => { onAmd with neverOn := kernelAmdChips }
  | .int1KeepsControls => { onBoth with neverOn := intelChips }
  | .int1KeepsHits => { onBoth with neverOn := intelChips, alwaysOn := kernelAmdChips }
  | .intel => fun d => d.standing.intel
  | .interceptOrder => { onAmd with neverOn := kernelAmdChips }
  | .interruptKeepsPrefetch => onIntel
  | .invalidLengthFree => { onBoth with neverOn := kernelChips }
  | .invlpgaSparesNested => onAmd
  | .invlpgbKeepsCode => onAmd
  | .invlpgbPassesIssuer => onAmd
  | .invlpgbPassesTarget => { onAmd with neverOn := kernelAmdChips }
  | .invlpgbSeesHighBits => { onAmd with neverOn := [.zen5], alwaysOn := [.zen3, .zen4] }
  | .invlpgbSkipsBystander => { onAmd with neverOn := [.zen5] }
  | .invlpgbSkipsOtherAsid => onAmd
  | .invlpgbSplits => onAmd
  | .invpcidReportFree => { onAmd with neverOn := kernelAmdChips }
  | .ipiIndexCountsCluster => { onAmd with neverOn := [.zen4], alwaysOn := [.zen5] }
  | .iretHostNmisFree => { onAmd with neverOn := [.zen4, .zen5] }
  | .kernelBranchStepFree => { onBoth with neverOn := kernelChips }
  | .kernelPrefixIgnored => { onAmd with alwaysOn := kernelAmdChips }
  | .kernelSelectorFillsSlot => { onIntel with neverOn := intelChips }
  | .keysKeepTlb => { onBoth with neverOn := kernelAmdChips }
  | .la57Changes => { onAmd with neverOn := [.zen4, .zen5] }
  | .laneMoveWithW => { onAmd with neverOn := amdChips }
  | .larFreesLimit => { onIntel with neverOn := intelChips }
  | .largestLimitWraps => { onIntel with alwaysOn := intelChips }
  | .larLslSecondEntryInLimit => { onAmd with alwaysOn := kernelAmdChips }
  | .larSkipsSecondEntry => { onIntel with neverOn := intelChips }
  | .lastBranchFaults => { onAmd with neverOn := [.zen3, .zen4] }
  | .lastByteChecked => onBoth
  | .lastCountFree => onIntel
  | .laterFaultFirst => { onBoth with neverOn := everyChip }
  | .laterLanesTried => { onBoth with neverOn := intelChips }
  | .leafBeyond => { onBoth with neverOn := kernelChips }
  | .leavingV86DropsBase => { onIntel with neverOn := intelChips }
  | .legacyAreaStartChecked =>
  | .legacyFormRestarts => { onAmd with neverOn := [.zen4, .zen5] }
  | .legacyMapIgnoresAc => { onBoth with neverOn := fromSapphireRapids }
  | .legacyUpperHalvesLost => { onBoth with neverOn := kernelChips }
  | .linesTranslatedApart => { onBoth with neverOn := [.zen3, .zen4, .zen5] }
  | .listsRefusePastApic => { onIntel with neverOn := intelChips }
  | .lldtLtrReadTwoEntries => { onIntel with neverOn := intelChips }
  | .lmswKeepsBuffer => onAmd
  | .loadPassesWalk => onAmd
  | .loadsReorder => { onBoth with neverOn := intelChips }
  | .lockedCr8WithRex => { onBoth with neverOn := amdChips }
  | .lockedRmpupdate => onAmd
  | .lockedVerw => onAmd
  | .lockElided => { onIntel with neverOn := fromIceLake }
  | .log2 | .log2p1 | .pairedSin | .pairedCos | .looseFunctions
  | .logic | .mul | .imul | .div | .idiv | .shl | .shr | .sar | .rol | .ror | .rcl | .rcr | .bitTest
  | .longBreakpointFree => { onBoth with neverOn := kernelChips }
  | .longCodeBreakpoint => { onBoth with neverOn := kernelChips }
  | .markKeepsBuffer => { onBoth with neverOn := intelChips }
  | .markLocksBus => { onBoth with neverOn := [.zen5] }
  | .markPassesStore => { onBoth with neverOn := intelChips }
  | .maskedAlignmentChecked => { onBoth with alwaysOn := intelChips ++ [.zen4, .zen5] }
  | .maskedFaultAnywhere => { onBoth with neverOn := intelChips ++ [.zen2, .zen3, .zen4, .zen5] }
  | .maskedLaneFault => { onAmd with neverOn := amdChips }
  | .maskedMadeWhole => { onBoth with neverOn := intelChips ++ [.zen3, .zen4] }
  | .maskedRangeFirst => { onBoth with neverOn := kernelAmdChips, alwaysOn := intelChips }
  | .maskedStoreProbesEnds => { onBoth with neverOn := kernelAmdChips, alwaysOn := intelChips }
  | .maskedStoreRestarts => { onAmd with neverOn := [.zen3, .zen5] }
  | .maskedTriedWhole => { onBoth with neverOn := intelChips }
  | .maskedWholeAligned => { onBoth with neverOn := [.zen4, .zen5], alwaysOn := intelChips }
  | .maskmovAlignmentChecked => { onBoth with neverOn := kernelChips }
  | .maskmovChecksAll => { onBoth with neverOn := [.zen3, .zen4] }
  | .maskmovHalvesChecked => { onBoth with alwaysOn := intelChips ++ [.zen2, .zen3, .zen4, .zen5] }
  | .maskmovqFaultKeepsX87 => { onBoth with neverOn := everyChip }
  | .maskmovqNeedsSse => { onAmd with neverOn := kernelAmdChips }
  | .maskmovUpperFirst =>
  | .may => if s.neverOn.contains c then .never else if s.alwaysOn.contains c then .always else .may
  | .mfenceOrdersDataOnly => onIntel
  | .minmaxImmediate => onBoth
  | .misalignedBusLock => { onAmd with neverOn := [.zen5] }
  | .missingListedMsrFatal => { onIntel with neverOn := fromIceLake }
  | .mmxFaultKeepsTop => { onIntel with neverOn := intelChips }
  | .mmxResetsTopFirst => onIntel
  | .modeChange => { onIntel with neverOn := intelChips }
  | .monitorWatchesCode => onIntel
  | .movbeTwoSizes => { onIntel with neverOn := [.skylake, .cascadeLake], alwaysOn := fromIceLake }
  | .movdir64bAlignmentFirst => { onBoth with neverOn := fromSapphireRapids ++ [.zen5] }
  | .movdir64bOffsetAligned => { onBoth with neverOn := fromSapphireRapids ++ [.zen5] }
  | .movSsShadowAfterMovSs => onBoth
  | .movSsShadowAfterSti => { onBoth with alwaysOn := kernelChips }
  | .msrImmediateW => onBoth
  | .mwaitIgnoresUpperRcx => { onAmd with neverOn := kernelAmdChips }
  | .mxcsrCheckFree => { onBoth with neverOn := kernelAmdChips ++ fromIceLake }
  | .narrowPopCarries => { onBoth with neverOn := kernelChips }
  | .narrowStackCarries => { onBoth with neverOn := kernelAmdChips, alwaysOn := intelChips }
  | .narrowTargetCanonical => { onBoth with neverOn := intelChips }
  | .narrowTaskMapFree => { onBoth with neverOn := kernelChips }
  | .narrowTaskRefused => onBoth
  | .nestedFaultKeepsPage => { onBoth with neverOn := intelChips }
  | .nestedFetchMarked => { onAmd with neverOn := kernelAmdChips }
  | .nextBreakpointReported => { onBoth with neverOn := kernelAmdChips, alwaysOn := intelChips }
  | .nmiAfterSti => { onBoth with neverOn := kernelChips }
  | .nonTemporalLoadsReorder => { onAmd with neverOn := amdChips }
  | .nonTemporalStoresReorder => onBoth
  | .notificationHidesRequest => { onIntel with neverOn := fromSapphireRapids }
  | .nullLdtrRefused => { onBoth with neverOn := kernelChips }
  | .nullSegmentSavedFree => { onAmd with neverOn := kernelAmdChips }
  | .nullSelectorKeepsBase => { onAmd with neverOn := [.zen2] }
  | .nullSsRaisesGp => { onAmd with neverOn := kernelAmdChips }
  | .oddAvic => { onAmd with neverOn := [.zen4, .zen5] }
  | .oddVmcb => { onAmd with neverOn := kernelAmdChips }
  | .offsetCheckedBeforeBase => { onAmd with alwaysOn := kernelAmdChips }
  | .oldHitsKept => { onBoth with neverOn := kernelChips }
  | .opmaskTidied => { onBoth with neverOn := intelChips ++ [.zen4, .zen5] }
  | .outerStackReadFirst =>
  | .outerTargetCanonical =>
  | .outsideDomainFree => { onBoth with neverOn := everyChip }
  | .overlongFetchesNext =>
  | .overlongFetchesOn =>
  | .pageFaultKeepsBuffer => { onBoth with neverOn := fromSapphireRapids }
  | .pagesTranslatedTwice => onBoth
  | .pagingOffLosesRegisters => { onBoth with neverOn := kernelChips }
  | .pagingSwitchNeedsIdentity => { onBoth with neverOn := kernelChips }
  | .parkedInitKept => { onIntel with neverOn := intelChips }
  | .partialForwarding => onBoth
  | .partialQuotientFree => { onIntel with neverOn := intelChips }
  | .partialStoreOnFault => onBoth
  | .partOrderFree => { onBoth with neverOn := kernelChips }
  | .patchUndefined => onIntel
  | .pauseCountLoose => onAmd
  | .pauseWithRexInvalid => { onBoth with neverOn := kernelChips }
  | .pcmpstrFlagsBeforeFault => onAmd
  | .pcmpstrLengthNarrow => { onAmd with neverOn := amdChips }
  | .pdptesPassStores => onIntel
  | .pdptesRefused => { onBoth with neverOn := intelChips }
  | .pinsLoseMask => { onAmd with neverOn := [.zen4, .zen5] }
  | .pkruPrefixIgnored => { onAmd with alwaysOn := kernelAmdChips }
  | .plainTrapsInexact => { onBoth with neverOn := [.skylake, .cascadeLake, .iceLake] }
  | .pointersWide => { onBoth with neverOn := [.skylake, .cascadeLake, .zen3] }
  | .popaSkipsSlot => { onIntel with neverOn := intelChips }
  | .portOperandFirst => { onAmd with neverOn := amdChips }
  | .portSuspendSetsRf => onAmd
  | .postingKeepsBuffer => onBoth
  | .prefetchwMarks => onAmd
  | .pvalidateChecksPage => onAmd
  | .pviCoversV86 => { onBoth with neverOn := kernelAmdChips, alwaysOn := intelChips }
  | .rangeImmediate => { onIntel with neverOn := intelChips }
  | .rcp | .rsqrt | .rcp14 | .rsqrt14 | .rcpBf16 | .rsqrtBf16 | .sin | .cos | .tan | .atan | .exp2m1
  | .rdpruPrefixIgnored => { onAmd with neverOn := [.zen4, .zen5], alwaysOn := [.zen2, .zen3] }
  | .rdpruSetsFlags => { onAmd with neverOn := kernelAmdChips }
  | .rdsspIn8086Mode => { onBoth with neverOn := fromSapphireRapids }
  | .realVerw => { onAmd with neverOn := kernelAmdChips }
  | .reduceKeepsDenormal => { onIntel with neverOn := intelChips }
  | .refusedProbeFaults => { onBoth with neverOn := kernelChips }
  | .refusedVmrunKeepsCopy => { onAmd with neverOn := kernelAmdChips }
  | .refusedVmrunLoadsFree => { onAmd with neverOn := kernelAmdChips }
  | .refusedVmrunSaves => { onAmd with neverOn := kernelAmdChips }
  | .refusingEntryMarked => onIntel
  | .releasedLengthCut => { onIntel with alwaysOn := intelChips }
  | .remainderStep | .dotNan => { onIntel with neverOn := intelChips }
  | .repClearsUpper => { onBoth with neverOn := [.zen2, .zen4, .zen5], alwaysOn := intelChips }
  | .repeatCheckedLast => { onBoth with neverOn := fromSapphireRapids ++ kernelAmdChips }
  | .repeatedLoads => { onBoth with neverOn := intelChips ++ [.zen1, .zen2, .zen3, .zen4] }
  | .repeatedStores => { onBoth with neverOn := [.zen4, .zen5] }
  | .repeCmpsbChecksRdiFirst =>
  | .repLoadClearsUpper => { onBoth with neverOn := intelChips ++ [.zen2, .zen4, .zen5] }
  | .repMovsRaisesGp => onAmd
  | .repOutlivesCode => { onBoth with neverOn := fromIceLake }
  | .repPortClearsUpper => { onBoth with neverOn := [.zen5] }
  | .repProbesTarget => onIntel
  | .repTargetFaultsFirst => { onBoth with neverOn := intelChips }
  | .reservedPrecision => { onBoth with neverOn := everyChip }
  | .restoreClearsSelectors => { onAmd with neverOn := kernelAmdChips }
  | .restoreKeepsPointers => { onAmd with neverOn := amdChips }
  | .returnDisablesNull => onIntel
  | .returnDropsNull => { onBoth with neverOn := kernelChips }
  | .returnLoadsWideStack => { onIntel with neverOn := intelChips }
  | .returnTargetCheckedFirst => { onBoth with neverOn := kernelAmdChips }
  | .rmwTranslatesTwice => { onBoth with neverOn := [.zen3, .zen4, .zen5] }
  | .roundImmediate => { onBoth with neverOn := everyChip }
  | .rsmChecksLevel => { onBoth with neverOn := kernelChips }
  | .rstorsspAlignedFirst => { onBoth with neverOn := fromSapphireRapids, alwaysOn := [.zen3] }
  | .sarFreesOverflow => { onBoth with neverOn := everyChip }
  | .savePaddingFree => { onBoth with neverOn := kernelChips }
  | .saveprevsspChecksMode => { onBoth with neverOn := kernelAmdChips ++ fromSapphireRapids }
  | .scalarVexLength => { onIntel with neverOn := intelChips }
  | .scaledAdjustFree => { onAmd with neverOn := [.zen5] }
  | .scaleLosesUnderflow =>
  | .scanKeepsFlags => { onIntel with neverOn := intelChips }
  | .scatterOverlapReorders => { onAmd with neverOn := [.zen4, .zen5] }
  | .segmentBaseWriteKeepsBuffer => { onAmd with neverOn := [.zen3] }
  | .segmentBeforeAlignment => { onBoth with neverOn := intelChips ++ [.zen2, .zen3, .zen4, .zen5] }
  | .selectorFillsSlot => { onIntel with neverOn := intelChips }
  | .shadowAlignmentChecked => { onBoth with alwaysOn := fromSapphireRapids ++ [.zen3, .zen4] }
  | .shadowFrameFirst => { onAmd with neverOn := kernelAmdChips }
  | .shadowFramePushedInOrder => { onBoth with alwaysOn := fromSapphireRapids ++ kernelAmdChips }
  | .shadowOrderFree => { onBoth with neverOn := kernelChips }
  | .shadowPaddedAlways => { onBoth with alwaysOn := fromSapphireRapids ++ kernelAmdChips }
  | .shadowReturnCut => { onBoth with neverOn := fromSapphireRapids }
  | .shadowSavesWholeIp => { onIntel with alwaysOn := fromSapphireRapids }
  | .shadowSlotCheckedFirst => { onBoth with neverOn := fromSapphireRapids }
  | .shiftByZeroSkipsStore => { onBoth with neverOn := everyChip }
  | .shutdownLosesGuest => { onAmd with neverOn := kernelAmdChips }
  | .sizesAreHostState => { onIntel with neverOn := intelChips }
  | .skinitWithSvmLock => onBoth
  | .smswFreesUpperHalf => { onIntel with neverOn := intelChips }
  | .spareCleanBitsCount => onAmd
  | .spuriousPageFault => onIntel
  | .stackTopChecked => { onBoth with neverOn := kernelChips }
  | .staleCode => onBoth
  | .staleOwnCode => { onIntel with neverOn := intelChips }
  | .startupLost => onBoth
  | .startupUnordered => onBoth
  | .steppedHaltStops => { onBoth with neverOn := intelChips }
  | .steppedWaitStops => { onBoth with neverOn := intelChips ++ [.zen5] }
  | .stepShowsOldFlags =>
  | .stoppedCompareSilent => { onBoth with neverOn := everyChip }
  | .stoppedStoreChecked =>
  | .storeEvexBitIgnored => { onAmd with neverOn := [.zen4, .zen5] }
  | .storesReorder => { onBoth with neverOn := kernelChips }
  | .storeTearsMidLine => { onBoth with neverOn := intelChips }
  | .streamedCodeMissed => onBoth
  | .stringElementTears => { onAmd with neverOn := [.zen1, .zen2, .zen4, .zen5] }
  | .stringLoadsReorder => { onBoth with neverOn := intelChips }
  | .stringStoresReorder => onBoth
  | .supervisorAreaChecksFree => onBoth
  | .suppressIgnored => { onIntel with neverOn := fromSapphireRapids }
  | .suspendKeepsRf => { onAmd with alwaysOn := [.zen4, .zen5] }
  | .suspendShowsOldFlags => { onBoth with alwaysOn := intelChips }
  | .svmEffectsFree => { onAmd with neverOn := [.zen3, .zen4] }
  | .svmReportsFree => { onAmd with neverOn := kernelAmdChips }
  | .switchLosesRegisters => { onBoth with neverOn := kernelChips }
  | .syscallMsrHalfCounts => { onIntel with neverOn := intelChips }
  | .syscallUnchecked => onAmd
  | .sysenterCopiesTracker => onIntel
  | .sysenterCsNarrow => { onAmd with neverOn := kernelAmdChips }
  | .systemChecksReorder => onBoth
  | .systemPrefixIgnored => onAmd
  | .systemTrapsInexact => { onBoth with neverOn := [.skylake, .cascadeLake, .iceLake] }
  | .tableIndexWraps => { onAmd with alwaysOn := kernelAmdChips }
  | .taggedPrefixesCount => { onAmd with neverOn := [.zen4], alwaysOn := [.zen5] }
  | .taggedSsRaisesGp => { onAmd with neverOn := [.zen4, .zen5] }
  | .taskCheckedWhole => { onBoth with neverOn := kernelAmdChips }
  | .taskEffectsFree => { onBoth with neverOn := kernelChips }
  | .taskExitSetsRf => { onAmd with neverOn := [.zen4, .zen5] }
  | .taskFaultsBeforeExit => { onIntel with neverOn := intelChips }
  | .taskIretRaisesGp => { onIntel with neverOn := intelChips }
  | .taskSelectorFillsSlot => { onAmd with neverOn := kernelAmdChips }
  | .taskTokenBlockChecked => { onBoth with neverOn := fromSapphireRapids }
  | .tdcallInGuest => onIntel
  | .tearAligned16 => { onBoth with neverOn := intelChips ++ [.zen2] ++ kernelAmdChips }
  | .tearInLine => onAmd
  | .tearInsideLine => { onBoth with neverOn := intelChips ++ [.zen3, .zen4] }
  | .tearInsideWord => { onBoth with neverOn := everyChip }
  | .tearIntoBytes => { onBoth with neverOn := kernelChips }
  | .tearUnpromised => onBoth
  | .tileRowField => onIntel
  | .tileRowHighRegister => onIntel
  | .tileStopsForInterrupt => { onIntel with neverOn := fromSapphireRapids }
  | .tileSumKeepsDenormal | .bf16FlushesEarly | .bf16DenormalScaled | .bf16InfinityInvalid
  | .timeoutLosesEvent => onIntel
  | .timeoutLosesGuest => onIntel
  | .timerFollowsCounter => onIntel
  | .timerLossFree => onIntel
  | .timerOfOneStalls => onIntel
  | .tokenBlockChecked => { onBoth with neverOn := kernelAmdChips, alwaysOn := fromSapphireRapids }
  | .tornLoadTranslatesLate => { onBoth with neverOn := kernelChips }
  | .tornMoveTranslatesLate => { onBoth with neverOn := [.iceLake, .sapphireRapids, .zen3] }
  | .tprReadPassesCr8 => onIntel
  | .trappedFetchLooksUser => { onAmd with neverOn := [.zen4] }
  | .trapReportFree => { onBoth with neverOn := fromIceLake ++ kernelAmdChips }
  | .trapResumeFlagFree => { onBoth with neverOn := intelChips ++ [.zen3, .zen4] }
  | .tscMsrUnscaled => { onIntel with neverOn := intelChips }
  | .udSkipsOperand => { onBoth with neverOn := intelChips, alwaysOn := amdChips }
  | .unclearedVmcsLingers => onIntel
  | .unpackReadsHalf => { onBoth with neverOn := intelChips, alwaysOn := kernelAmdChips }
  | .unselectedLaneTranslated => { onBoth with neverOn := fromIceLake }
  | .unsetCodesFree => { onBoth with neverOn := everyChip }
  | .untakenBranchTraps => { onAmd with neverOn := kernelAmdChips }
  | .untakenBranchTrapsIfHeld => onAmd
  | .unusableHidesAddress => { onIntel with neverOn := intelChips }
  | .upperHalfApart => { onAmd with neverOn := [.zen2, .zen3] }
  | .upperHalvesLost => { onBoth with neverOn := everyChip }
  | .upperRspDropped => onBoth
  | .upperRspFree => { onBoth with neverOn := kernelChips }
  | .userMonitor => onAmd
  | .v86IretClearsRf => { onBoth with neverOn := kernelChips }
  | .v86RefusalsReorder => { onBoth with neverOn := kernelChips }
  | .v86SlotsFree => { onBoth with neverOn := kernelChips }
  | .v86VectorReadFree => { onBoth with neverOn := kernelChips }
  | .vcvt2ps2phxNeverFaults => onBoth
  | .vcvt2ps2phxReadsAll => onBoth
  | .vdppsHalvesApart => { onAmd with neverOn := [.zen1, .zen4, .zen5] }
  | .vectorAlignmentChecked =>
  | .vexGatherCutsResult => { onBoth with neverOn := kernelAmdChips, alwaysOn := intelChips }
  | .vexMxcsrIgnoresEm => { onAmd with neverOn := kernelAmdChips }
  | .vexMxcsrNeedsAvx => { onAmd with neverOn := kernelAmdChips }
  | .vexNeedsSse => { onAmd with neverOn := kernelAmdChips }
  | .vgetmantImmediate => { onIntel with neverOn := intelChips }
  | .vifIretKeepsTf => { onIntel with alwaysOn := intelChips }
  | .vifPopfKeepsTf => { onAmd with alwaysOn := kernelAmdChips }
  | .vipFaults => { onBoth with alwaysOn := kernelChips }
  | .virtualPprInPage => { onIntel with neverOn := intelChips }
  | .virtualTprNarrow => { onIntel with neverOn := intelChips }
  | .vmeCoversProtectedMode => { onBoth with neverOn := kernelChips }
  | .vmovddupReadsLess => { onAmd with neverOn := [.zen2, .zen3, .zen4, .zen5] }
  | .vmrunChecksPdptes => onAmd
  | .vmxOptionsReportFree => { onIntel with neverOn := intelChips }
  | .vmxReportsFree => { onIntel with neverOn := intelChips }
  | .vpcmpImmediate => { onBoth with neverOn := intelChips ++ [.zen4, .zen5] }
  | .vpermqWithoutW => { onAmd with alwaysOn := amdChips }
  | .vzeroupperField => { onAmd with neverOn := kernelAmdChips }
  | .waitPrefixIgnored => { onAmd with neverOn := kernelAmdChips }
  | .waitSkipsDebug => { onAmd with neverOn := [.zen4, .zen5], alwaysOn := [.zen3] }
  | .walkSkipsBuffer => onBoth
  | .wbinvdHeedsRepne =>
  | .wholeSaveArea => { onAmd with neverOn := kernelAmdChips }
  | .wideAlignmentChecked => { onBoth with neverOn := intelChips ++ [.zen2, .zen3, .zen4, .zen5] }
  | .wideStoreHalvesApart => { onAmd with alwaysOn := [.zen4] }
  | .wideStoresRepeat => { onAmd with neverOn := amdChips }
  | .wideV86Code => { onAmd with neverOn := kernelAmdChips }
  | .wideV86TargetRefused => { onBoth with neverOn := kernelChips }
  | .wordShiftReadsAll => { onIntel with neverOn := intelChips }
  | .wordsPushedInOrder => { onBoth with alwaysOn := intelChips ++ [.zen2, .zen3, .zen4, .zen5] }
  | .wrapFree => { onBoth with neverOn := intelChips ++ [.zen3, .zen4] }
  | .writeProtectLoadsPdptes =>
  | .writeProtectNeedsFlush => { onAmd with neverOn := [.zen4, .zen5] }
  | .wrpkruKeepsBuffer => onBoth
  | .wrssAlignedFirst => { onBoth with alwaysOn := fromSapphireRapids ++ [.zen3] }
  | .wrussAlignedFirst => { onBoth with alwaysOn := fromSapphireRapids }
  | .x87AreaAlignmentChecked =>
  | .x87ErrorEndsDelay => onIntel
  | .xbeginResetsTracker => { onIntel with alwaysOn := fromSapphireRapids }
  | .xbeginSkipsStep => { onIntel with alwaysOn := intelChips }
  | .xcrPrefixIgnored => { onAmd with neverOn := kernelAmdChips }
  | .xfdCheckedFirst => onBoth
  | .zeroingIgnored => { onAmd with neverOn := [.zen5], alwaysOn := [.zen4] }
  | .zeroScanClearsUpperHalf => { onIntel with neverOn := intelChips }
  | x => x
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Which processors show each choice. -/
/-- A bounded result or a choice between two readings of a manual is never free, nor is a result
/-- The AMD chips that were also tested in kernel mode. -/
/-- The Intel chips from Sapphire Rapids on, which have shadow stacks and branch tracking. -/
/-- The profile, settled for each choice that the chip never or always shows. -/
/-- Which vendors may show a choice, and the chips on which it never or always occurs. -/
@[expose] public section
def amdChips : List Chip := Vendor.amd.chips
def ChipResult.standing : ChipResult → Standing
def Choice.standing : Choice → Standing
def everyChip : List Chip := intelChips ++ amdChips
def fromIceLake : List Chip := .iceLake :: fromSapphireRapids
def fromSapphireRapids : List Chip := [.sapphireRapids, .emeraldRapids, .graniteRapids]
def intelChips : List Chip := Vendor.intel.chips
def kernelAmdChips : List Chip := [.zen3, .zen4, .zen5]
def kernelChips : List Chip := intelChips ++ kernelAmdChips
def onAmd : Standing := ⟨.never, .may, [], []⟩
def onBoth : Standing := ⟨.may, .may, [], []⟩
def onIntel : Standing := ⟨.may, .never, [], []⟩
def onNeither : Standing := ⟨.never, .never, [], []⟩
def Profile.seenOn (p : Profile) (c : Chip) : Profile := fun d => d.standing.settle c (p d)
def Standing.settle (s : Standing) (c : Chip) : Policy → Policy
def Vendor.profile : Vendor → Profile
end X86
module
namespace X86
on a chip that follows `Chip/Results`. -/
public import X86.Chip.Chip
structure Standing where
