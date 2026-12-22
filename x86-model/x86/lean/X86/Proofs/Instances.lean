













  Arithmetic, ShiftOp, PlainShift, Shift, BtOp, BlsOp, BitOps, LoopOp, Branch, FarPointer, FarInstr,
  BitSum, Shifted, SimdInt, IntPredicate, StrLength, Aggregation, Polarity, StrOutput, StrCompare,
  CacheInstr
  ControlReg, Cond, VexLength, Writemask, Masking, VecForm, VecMem, VecSource, Rounding,
  Conversion, Format8, TooLarge, Elements, SimdConvert, AesRound, ScheduleStep, Sha1Stage, ShaOp,
  FloatOp, Precision, IeeePrecision, Format16, CompareKind, FloatPredicate, FmaOp, AlternatingOp,
  FloatSource, FloatScalar, Unary, Packed, Unmasked, Scalar, ScalarSource, VecDest, MaskOperands,
  FloatUnaryOp, RangeOp, RangeSign, NanRule, FloatBinaryOp, EstimateOp, SimdMath, Fraction,
  FmaOrder, ComplexOp, HorizontalOp, SimdFloat, Inexact, RoundGrid, Interval, SignKept, Negatives,
  FpremOp, X87Cond, Trigonometric, X87Numeric, X87Layout, X87Instr
  Lock, Rep, Encoding, Length, Alignment, Tracking, SaveOp, RestoreOp
  RaoOp, Exchange, StackInstr, AluOp, CarryOp, AdxOp, UnaryOp, SourceCond, Guard, Adjusted,
  RegMem, RegImm, RegMemImm, TwoOperands, RmwDest, RmwOperands, Ndd, ShiftCount, LoadableSeg,
  ScalarForm, Merged, GprMem, MmxMem, OrMmx, Half
  SimdCompare, ShuffleOp, VpermOp, PackSize, SignBlend, SimdShuffle, MaskMove, MaskOp, Opmask,
  SimdMove, MmxMove, PackedOp, LogicOp, PackedUnaryOp, PairwiseOp, PmaddOp, SlidingSumOp, Overflow,
  Sm3Op, Sm4Op, AffineInput, Crypto, TileAddress, TileProduct, RowConversion, TileHint, Amx
  Sysenter, SystemRegs, Regs
  Times, StringOp, StringInstr, PortInstr, FlagInstr, BaseSeg, RegMem16, SegmentInstr, PrefetchHint,
  TsxInstr, CetInstr, UintrInstr, VmxOp, SvmOp, SnpOp, KeyLockerOp, Confidential
  UserRegs, SystemTable, SystemSegment, Size16To32, Tss, TableRegister, Cr0, Cr3, Cr4, Xcr0, Star,
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Instances for users of the library: instructions can be printed and compared, and there is a
@[expose] public section
default register state. The model uses none of them. -/
deriving instance Inhabited for Flags, SystemFlags, Selector, CodeSize, SegmentKind, Segment,
deriving instance Repr for Size, Size16Up, Size32Up, Size16To32, RoundMode, TReg, Gpr, KReg, Seg,
deriving instance Repr, DecidableEq for Direction, Sign, FlagEffect, CfcmovOperands, EnqcmdOp, Move,
deriving instance Repr, DecidableEq for Instr
deriving instance Repr, DecidableEq for Lane, Lane32Up, Domain, SsePrecision, Widths, Narrowing,
deriving instance Repr, DecidableEq for Scale, Index, AddrOrigin, Address, Vsib, HighByte, Reg,
deriving instance Repr, DecidableEq for ShortFormat, X87Format, StMem, Pop, X87Op, X87Constant,
deriving instance Repr, DecidableEq for Size32Down, Size16Down, StackPos, MReg
deriving instance Repr, DecidableEq for StateInstr, RandomOp, SystemInstr, Privileged, WaitInstr,
end X86
instance : Inhabited Cet := ⟨.initial⟩
instance : Inhabited Debug := ⟨.initial⟩
instance : Inhabited Efer := ⟨.initial⟩
instance : Inhabited Fred := ⟨.initial⟩
instance : Inhabited HiddenRegs := ⟨.initial⟩
instance : Inhabited Mxcsr := ⟨.initial⟩
instance : Inhabited Tiles := ⟨.initial⟩
instance : Inhabited Uintr := ⟨.initial⟩
instance : Inhabited Virt := ⟨.initial⟩
instance : Inhabited X87 := ⟨.initial⟩
instance {κ α : Type} [Inhabited α] : Inhabited (Table κ α) := ⟨.const default⟩
module
namespace X86
open Insn
public import X86.Syntax.Instr
