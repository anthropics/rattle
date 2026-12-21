-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Chip.Chip

/-! Which processors show each choice. -/

@[expose] public section
namespace X86

/-- Which vendors may show a choice, and the chips on which it never or always occurs. -/
structure Standing where
  (intel amd : Policy)
  (neverOn alwaysOn : List Chip)

def onBoth : Standing := ⟨.may, .may, [], []⟩

def onIntel : Standing := ⟨.may, .never, [], []⟩

def onAmd : Standing := ⟨.never, .may, [], []⟩

def onNeither : Standing := ⟨.never, .never, [], []⟩

def intelChips : List Chip := Vendor.intel.chips

def amdChips : List Chip := Vendor.amd.chips

def everyChip : List Chip := intelChips ++ amdChips

/-- The Intel chips from Sapphire Rapids on, which have shadow stacks and branch tracking. -/
def fromSapphireRapids : List Chip := [.sapphireRapids, .emeraldRapids, .graniteRapids]

def fromIceLake : List Chip := .iceLake :: fromSapphireRapids

/-- The AMD chips that were also tested in kernel mode. -/
def kernelAmdChips : List Chip := [.zen3, .zen4, .zen5]

def kernelChips : List Chip := intelChips ++ kernelAmdChips

/-- A bounded result or a choice between two readings of a manual is never free, nor is a result
on a chip that follows `Chip/Results`. -/
def ChipResult.standing : ChipResult → Standing
  | .rcp | .rsqrt | .rcp14 | .rsqrt14 | .rcpBf16 | .rsqrtBf16 | .sin | .cos | .tan | .atan | .exp2m1
  | .log2 | .log2p1 | .pairedSin | .pairedCos | .looseFunctions
  | .tileSumKeepsDenormal | .bf16FlushesEarly | .bf16DenormalScaled | .bf16InfinityInvalid
  | .bf16ScaleKeepsNan | .bf8SparesInfinity | .hf8SparesInfinity | .biasesAdjacent
  | .biasSkipsDenormal => onNeither
  | .logic | .mul | .imul | .div | .idiv | .shl | .shr | .sar | .rol | .ror | .rcl | .rcr | .bitTest
  | .bsf | .bsr | .tzcnt | .lzcnt | .blsi | .blsmsk | .blsr | .andn | .bextr | .bzhi | .aaa | .aas
  | .daa | .das | .aam | .aad | .rolImm | .rorImm | .shld | .shrd | .longShld | .longShrd | .bswap16
  | .badDecimal => { onBoth with neverOn := everyChip }
  | .remainderStep | .dotNan => { onIntel with neverOn := intelChips }
  | .extrq | .insertq => { onAmd with neverOn := amdChips }
  | .controlMove => { onIntel with neverOn := intelChips }
  | .modeChange => { onIntel with neverOn := intelChips }
  | .leafBeyond => { onBoth with neverOn := kernelChips }
  | .realVerw => { onAmd with neverOn := kernelAmdChips }
  | .failedRandom => onAmd

def Choice.standing : Choice → Standing
  | .free f => f.standing
  -- ## Store buffers
  | .partialForwarding => onBoth
  | .nonTemporalStoresReorder => onBoth
  | .stringStoresReorder => onBoth
  | .repeatedStores => { onBoth with neverOn := [.zen4, .zen5] }
  | .markKeepsBuffer => { onBoth with neverOn := intelChips }
  | .postingKeepsBuffer => onBoth
  -- ## Page walks and cached translations
  | .walkSkipsBuffer => onBoth
  | .faultSkipsBuffer => { onAmd with neverOn := [.zen3, .zen4, .zen5] }
  | .markPassesStore => { onBoth with neverOn := intelChips }
  | .dirtyMarkedApart => onBoth
  | .refusingEntryMarked => onIntel
  | .spuriousPageFault => onIntel
  | .earlyWalkFault => onIntel
  | .loadPassesWalk => onAmd
  -- ## Code fetched early
  | .staleCode => onBoth
  | .patchUndefined => onIntel
  | .staleOwnCode => { onIntel with neverOn := intelChips }
  | .streamedCodeMissed => onBoth
  -- ## Shootdowns and startup signals
  | .invlpgbPassesIssuer => onAmd
  | .invlpgbSplits => onAmd
  | .invlpgbPassesTarget => { onAmd with neverOn := kernelAmdChips }
  | .invlpgbKeepsCode => onAmd
  | .invlpgbSkipsBystander => { onAmd with neverOn := [.zen5] }
  | .invlpgbSkipsOtherAsid => onAmd
  | .invlpgbSeesHighBits => { onAmd with neverOn := [.zen5], alwaysOn := [.zen3, .zen4] }
  | .startupUnordered => onBoth
  | .startupLost => onBoth
  -- ## Tearing
  | .tearInLine => onAmd
  | .tearAligned16 => { onBoth with neverOn := intelChips ++ [.zen2] ++ kernelAmdChips }
  | .tearUnpromised => onBoth
  | .stringElementTears => { onAmd with neverOn := [.zen1, .zen2, .zen4, .zen5] }
  | .gatherElementTears => { onBoth with neverOn := everyChip }
  | .tearInsideLine => { onBoth with neverOn := intelChips ++ [.zen3, .zen4] }
  | .storeTearsMidLine => { onBoth with neverOn := intelChips }
  | .tearInsideWord => { onBoth with neverOn := everyChip }
  | .tearIntoBytes => { onBoth with neverOn := kernelChips }
  -- ## Order and repeats of the accesses of one instruction
  | .accessesReorder => onBoth
  | .loadsReorder => { onBoth with neverOn := intelChips }
  | .storesReorder => { onBoth with neverOn := kernelChips }
  | .laterFaultFirst => { onBoth with neverOn := everyChip }
  | .partOrderFree => { onBoth with neverOn := kernelChips }
  | .scatterOverlapReorders => { onAmd with neverOn := [.zen4, .zen5] }
  | .stringLoadsReorder => { onBoth with neverOn := intelChips }
  | .nonTemporalLoadsReorder => { onAmd with neverOn := amdChips }
  | .repeatedLoads => { onBoth with neverOn := intelChips ++ [.zen1, .zen2, .zen3, .zen4] }
  | .floatOperandReloaded => { onBoth with neverOn := [.zen3, .zen4, .zen5] }
  | .wideStoresRepeat => { onAmd with neverOn := amdChips }
  | .maskedStoreRestarts => { onAmd with neverOn := [.zen3, .zen5] }
  -- ## Late and repeated translations
  | .partialStoreOnFault => onBoth
  | .tornMoveTranslatesLate => { onBoth with neverOn := [.iceLake, .sapphireRapids, .zen3] }
  | .tornLoadTranslatesLate => { onBoth with neverOn := kernelChips }
  | .rmwTranslatesTwice => { onBoth with neverOn := [.zen3, .zen4, .zen5] }
  | .linesTranslatedApart => { onBoth with neverOn := [.zen3, .zen4, .zen5] }
  | .pagesTranslatedTwice => onBoth
  -- ## What drains the buffer or serializes
  | .mfenceOrdersDataOnly => onIntel
  | .clflushOrdersNothing => onAmd
  | .cr8WriteKeepsBuffer => onBoth
  | .lmswKeepsBuffer => onAmd
  | .pdptesPassStores => onIntel
  | .wrpkruKeepsBuffer => onBoth
  | .apicWriteKeepsBuffer => onBoth
  | .segmentBaseWriteKeepsBuffer => { onAmd with neverOn := [.zen3] }
  | .deliveryKeepsBuffer => onBoth
  | .pageFaultKeepsBuffer => { onBoth with neverOn := fromSapphireRapids }
  | .interruptKeepsPrefetch => onIntel
  -- ## Addresses and segments
  | .offsetCheckedBeforeBase => { onAmd with alwaysOn := kernelAmdChips }
  | .baseChecked64 => { onAmd with alwaysOn := [.zen4, .zen5] }
  | .baseChecked32 => onAmd
  | .basedWrapFaults => { onAmd with neverOn := [.zen5] }
  | .lastByteChecked => onBoth
  | .endFaultsFirst => { onBoth with alwaysOn := intelChips ++ [.zen2, .zen3, .zen4] }
  | .nullSsRaisesGp => { onAmd with neverOn := kernelAmdChips }
  | .taggedSsRaisesGp => { onAmd with neverOn := [.zen4, .zen5] }
  | .taggedPrefixesCount => { onAmd with neverOn := [.zen4], alwaysOn := [.zen5] }
  | .faultTagFree => { onAmd with neverOn := [.zen4, .zen5] }
  | .largestLimitWraps => { onIntel with alwaysOn := intelChips }
  | .basedLimitWraps => { onIntel with neverOn := intelChips }
  | .wrapFree => { onBoth with neverOn := intelChips ++ [.zen3, .zen4] }
  | .upperHalfApart => { onAmd with neverOn := [.zen2, .zen3] }
  | .wideStoreHalvesApart => { onAmd with alwaysOn := [.zen4] }
  | .alignedWrapFaults => { onAmd with neverOn := [.zen5], alwaysOn := [.zen3, .zen4] }
  | .evexMisreadsRsp => onAmd
  -- ## Alignment
  | .segmentBeforeAlignment => { onBoth with neverOn := intelChips ++ [.zen2, .zen3, .zen4, .zen5] }
  | .endBeforeAlignment => { onBoth with neverOn := intelChips, alwaysOn := kernelAmdChips }
  | .firstLaneBeforeAlignment =>
    { onBoth with neverOn := intelChips, alwaysOn := [.zen4, .zen5] }
  | .vectorAlignmentChecked =>
    { onBoth with neverOn := intelChips, alwaysOn := [.zen2, .zen3, .zen4, .zen5] }
  | .wideAlignmentChecked => { onBoth with neverOn := intelChips ++ [.zen2, .zen3, .zen4, .zen5] }
  | .maskedAlignmentChecked => { onBoth with alwaysOn := intelChips ++ [.zen4, .zen5] }
  | .maskedWholeAligned => { onBoth with neverOn := [.zen4, .zen5], alwaysOn := intelChips }
  | .maskmovAlignmentChecked => { onBoth with neverOn := kernelChips }
  | .idleMoveAligned => { onBoth with neverOn := intelChips ++ [.zen4, .zen5] }
  | .x87AreaAlignmentChecked =>
    { onBoth with neverOn := intelChips ++ [.zen2, .zen3, .zen4, .zen5] }
  | .areaAlignmentChecked => { onBoth with neverOn := intelChips ++ [.zen2, .zen3, .zen4, .zen5] }
  | .cmpccxaddAligned => onBoth
  | .movdir64bOffsetAligned => { onBoth with neverOn := fromSapphireRapids ++ [.zen5] }
  | .movdir64bAlignmentFirst => { onBoth with neverOn := fromSapphireRapids ++ [.zen5] }
  | .misalignedBusLock => { onAmd with neverOn := [.zen5] }
  -- ## Invalid and overlong instructions
  | .invalidLengthFree => { onBoth with neverOn := kernelChips }
  | .evexReadAsBound => { onBoth with alwaysOn := [.zen2, .zen3] }
  | .udSkipsOperand => { onBoth with neverOn := intelChips, alwaysOn := amdChips }
  | .overlongFetchesOn =>
    { onBoth with neverOn := [.skylake, .cascadeLake, .iceLake] ++ kernelAmdChips }
  | .overlongFetchesNext =>
    { onBoth with neverOn := kernelAmdChips ++ fromSapphireRapids ++ [.zen2] }
  -- ## Reserved bits of an encoding
  | .scalarVexLength => { onIntel with neverOn := intelChips }
  | .pauseWithRexInvalid => { onBoth with neverOn := kernelChips }
  | .cmppsImmediate => { onIntel with neverOn := intelChips }
  | .roundImmediate => { onBoth with neverOn := everyChip }
  | .vpcmpImmediate => { onBoth with neverOn := intelChips ++ [.zen4, .zen5] }
  | .vgetmantImmediate => { onIntel with neverOn := intelChips }
  | .rangeImmediate => { onIntel with neverOn := intelChips }
  | .minmaxImmediate => onBoth
  | .zeroingIgnored => { onAmd with neverOn := [.zen5], alwaysOn := [.zen4] }
  | .broadcastIgnored => { onAmd with neverOn := [.zen5], alwaysOn := [.zen4] }
  | .storeEvexBitIgnored => { onAmd with neverOn := [.zen4, .zen5] }
  | .highVectorIgnored => { onAmd with neverOn := [.zen5], alwaysOn := [.zen4] }
  | .highMaskIgnored => { onAmd with neverOn := [.zen5], alwaysOn := [.zen4] }
  | .apxMaskIgnored => onBoth
  | .vzeroupperField => { onAmd with neverOn := kernelAmdChips }
  | .tileRowField => onIntel
  | .comxLength => onBoth
  | .msrImmediateW => onBoth
  | .hresetOperand => onBoth
  -- ## Doubtful encodings that run
  | .systemPrefixIgnored => onAmd
  | .kernelPrefixIgnored => { onAmd with alwaysOn := kernelAmdChips }
  | .waitPrefixIgnored => { onAmd with neverOn := kernelAmdChips }
  | .xcrPrefixIgnored => { onAmd with neverOn := kernelAmdChips }
  | .pkruPrefixIgnored => { onAmd with alwaysOn := kernelAmdChips }
  | .clzeroPrefixIgnored =>
    { onAmd with neverOn := [.zen5], alwaysOn := [.zen1, .zen2, .zen3, .zen4] }
  | .rdpruPrefixIgnored => { onAmd with neverOn := [.zen4, .zen5], alwaysOn := [.zen2, .zen3] }
  | .movbeTwoSizes => { onIntel with neverOn := [.skylake, .cascadeLake], alwaysOn := fromIceLake }
  | .lockedVerw => onAmd
  | .lockedRmpupdate => onAmd
  | .lockedCr8WithRex => { onBoth with neverOn := amdChips }
  | .clwbUnderVex => { onIntel with neverOn := fromIceLake }
  | .vpermqWithoutW => { onAmd with alwaysOn := amdChips }
  | .laneMoveWithW => { onAmd with neverOn := amdChips }
  | .tileRowHighRegister => onIntel
  | .bf16TruncationQuiet => onBoth
  | .skinitWithSvmLock => onBoth
  | .tdcallInGuest => onIntel
  -- ## Integer instructions
  | .sarFreesOverflow => { onBoth with neverOn := everyChip }
  | .shiftByZeroSkipsStore => { onBoth with neverOn := everyChip }
  | .bitTestFreesZero => { onAmd with neverOn := amdChips }
  | .bitTestByteAccess => { onBoth with neverOn := everyChip }
  | .zeroScanClearsUpperHalf => { onIntel with neverOn := intelChips }
  | .scanKeepsFlags => { onIntel with neverOn := intelChips }
  | .aasTestsByte => { onAmd with neverOn := amdChips }
  | .digitsApart => { onAmd with neverOn := amdChips }
  | .cmovSkipsLoad => { onAmd with neverOn := amdChips }
  | .failedCmpxchgWrites => { onIntel with neverOn := intelChips }
  | .flagsBeforeStore => onIntel
  | .prefetchwMarks => onAmd
  -- ## Stack and near calls
  | .narrowPopCarries => { onBoth with neverOn := kernelChips }
  | .narrowStackCarries => { onBoth with neverOn := kernelAmdChips, alwaysOn := intelChips }
  | .popaSkipsSlot => { onIntel with neverOn := intelChips }
  | .wordsPushedInOrder => { onBoth with alwaysOn := intelChips ++ [.zen2, .zen3, .zen4, .zen5] }
  | .badCallChecksStack => { onBoth with alwaysOn := kernelChips }
  | .badCallPushes => { onBoth with neverOn := kernelAmdChips, alwaysOn := intelChips }
  | .lastBranchFaults => { onAmd with neverOn := [.zen3, .zen4] }
  -- ## Strings and ports
  | .aliasedCopyUndefined => { onBoth with neverOn := [.zen1, .zen2, .zen4] }
  | .repOutlivesCode => { onBoth with neverOn := fromIceLake }
  | .repClearsUpper => { onBoth with neverOn := [.zen2, .zen4, .zen5], alwaysOn := intelChips }
  | .repLoadClearsUpper => { onBoth with neverOn := intelChips ++ [.zen2, .zen4, .zen5] }
  | .repPortClearsUpper => { onBoth with neverOn := [.zen5] }
  | .repMovsRaisesGp => onAmd
  | .repTargetFaultsFirst => { onBoth with neverOn := intelChips }
  | .repProbesTarget => onIntel
  | .cmpsChecksRdiFirst =>
    { onBoth with neverOn := [.zen5], alwaysOn := intelChips ++ [.zen2, .zen3, .zen4] }
  | .repeCmpsbChecksRdiFirst =>
    { onBoth with neverOn := [.zen5], alwaysOn := intelChips ++ [.zen2] }
  | .suspendShowsOldFlags => { onBoth with alwaysOn := intelChips }
  | .stepShowsOldFlags =>
    { onBoth with neverOn := [.zen1, .zen2, .zen4, .zen5], alwaysOn := intelChips }
  | .portOperandFirst => { onAmd with neverOn := amdChips }
  | .emptyPortRepIdle => { onBoth with neverOn := everyChip }
  | .highPortMapRefused => { onBoth with neverOn := kernelChips }
  -- ## Vector arithmetic
  | .vdppsHalvesApart => { onAmd with neverOn := [.zen1, .zen4, .zen5] }
  | .legacyFormRestarts => { onAmd with neverOn := [.zen4, .zen5] }
  | .reduceKeepsDenormal => { onIntel with neverOn := intelChips }
  | .fixupNeverFaults => { onIntel with neverOn := intelChips }
  | .scaleLosesUnderflow =>
    { onIntel with
      neverOn := [.cascadeLake, .iceLake, .sapphireRapids, .emeraldRapids, .graniteRapids] }
  | .estimateOnlyBounded => { onAmd with neverOn := [.zen4, .zen5] }
  | .halfEstimateFlushes => onAmd
  | .halfStoreFaultsFirst =>
    { onBoth with neverOn := intelChips, alwaysOn := [.zen2, .zen3, .zen4, .zen5] }
  | .halfFaultFlagsFree => { onBoth with neverOn := kernelChips }
  | .vcvt2ps2phxNeverFaults => onBoth
  | .pcmpstrLengthNarrow => { onAmd with neverOn := amdChips }
  | .pcmpstrFlagsBeforeFault => onAmd
  -- ## Partial and masked operands
  | .vmovddupReadsLess => { onAmd with neverOn := [.zen2, .zen3, .zen4, .zen5] }
  | .unpackReadsHalf => { onBoth with neverOn := intelChips, alwaysOn := kernelAmdChips }
  | .halfReadChecksWhole => { onBoth with alwaysOn := kernelAmdChips }
  | .wordShiftReadsAll => { onIntel with neverOn := intelChips }
  | .vcvt2ps2phxReadsAll => onBoth
  | .unselectedLaneTranslated => { onBoth with neverOn := fromIceLake }
  | .maskedLaneFault => { onAmd with neverOn := amdChips }
  | .maskedTriedWhole => { onBoth with neverOn := intelChips }
  | .maskedMadeWhole => { onBoth with neverOn := intelChips ++ [.zen3, .zen4] }
  | .maskedFaultAnywhere => { onBoth with neverOn := intelChips ++ [.zen2, .zen3, .zen4, .zen5] }
  | .maskedRangeFirst => { onBoth with neverOn := kernelAmdChips, alwaysOn := intelChips }
  | .maskedStoreProbesEnds => { onBoth with neverOn := kernelAmdChips, alwaysOn := intelChips }
  | .compressStoresLanes => { onAmd with neverOn := [.zen5], alwaysOn := [.zen4] }
  | .maskmovChecksAll => { onBoth with neverOn := [.zen3, .zen4] }
  | .maskmovHalvesChecked => { onBoth with alwaysOn := intelChips ++ [.zen2, .zen3, .zen4, .zen5] }
  | .maskmovUpperFirst =>
    { onBoth with neverOn := [.zen2, .zen3, .zen4, .zen5], alwaysOn := intelChips }
  -- ## Gathers, scatters and tile moves
  | .gatherDefersFault => onBoth
  | .laterLanesTried => { onBoth with neverOn := intelChips }
  | .tileStopsForInterrupt => { onIntel with neverOn := fromSapphireRapids }
  | .gatherClearsLowerMask => { onBoth with alwaysOn := [.zen2, .zen3, .zen4, .zen5] }
  | .gatherTidiesMask => { onBoth with neverOn := amdChips, alwaysOn := intelChips }
  | .gatherTidiesUsedMask => { onBoth with neverOn := everyChip }
  | .opmaskTidied => { onBoth with neverOn := intelChips ++ [.zen4, .zen5] }
  | .gatherClearsUnused => { onBoth with neverOn := intelChips ++ [.zen2, .zen3, .zen4, .zen5] }
  | .gatherCutsMask => { onBoth with neverOn := [.zen2, .zen3, .zen4, .zen5] }
  | .vexGatherCutsResult => { onBoth with neverOn := kernelAmdChips, alwaysOn := intelChips }
  | .evexGatherCutsResult => { onBoth with alwaysOn := intelChips ++ [.zen4, .zen5] }
  | .idleGatherCutsResult => { onBoth with neverOn := intelChips ++ [.zen2, .zen3, .zen4, .zen5] }
  -- ## Disabled state
  | .vexNeedsSse => { onAmd with neverOn := kernelAmdChips }
  | .evexNeedsSse => { onAmd with neverOn := [.zen4, .zen5] }
  | .vexMxcsrIgnoresEm => { onAmd with neverOn := kernelAmdChips }
  | .vexMxcsrNeedsAvx => { onAmd with neverOn := kernelAmdChips }
  | .maskmovqNeedsSse => { onAmd with neverOn := kernelAmdChips }
  | .fxsaveWithoutSseFree => { onBoth with neverOn := kernelChips }
  | .repeatCheckedLast => { onBoth with neverOn := fromSapphireRapids ++ kernelAmdChips }
  -- ## x87
