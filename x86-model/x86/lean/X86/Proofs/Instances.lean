-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Syntax.Instr

/-! Instances for users of the library: instructions can be printed and compared, and there is a
default register state. The model uses none of them. -/

@[expose] public section
namespace X86
open Insn

deriving instance Repr for Size, Size16Up, Size32Up, Size16To32, RoundMode, TReg, Gpr, KReg, Seg,
  Lock, Rep, Encoding, Length, Alignment, Tracking, SaveOp, RestoreOp

deriving instance Repr, DecidableEq for Size32Down, Size16Down, StackPos, MReg

deriving instance Repr, DecidableEq for Scale, Index, AddrOrigin, Address, Vsib, HighByte, Reg,
  RegMem, RegImm, RegMemImm, TwoOperands, RmwDest, RmwOperands, Ndd, ShiftCount, LoadableSeg,
  ControlReg, Cond, VexLength, Writemask, Masking, VecForm, VecMem, VecSource, Rounding,
  FloatSource, FloatScalar, Unary, Packed, Unmasked, Scalar, ScalarSource, VecDest, MaskOperands,
  ScalarForm, Merged, GprMem, MmxMem, OrMmx, Half

deriving instance Repr, DecidableEq for Direction, Sign, FlagEffect, CfcmovOperands, EnqcmdOp, Move,
  RaoOp, Exchange, StackInstr, AluOp, CarryOp, AdxOp, UnaryOp, SourceCond, Guard, Adjusted,
  Arithmetic, ShiftOp, PlainShift, Shift, BtOp, BlsOp, BitOps, LoopOp, Branch, FarPointer, FarInstr,
  Times, StringOp, StringInstr, PortInstr, FlagInstr, BaseSeg, RegMem16, SegmentInstr, PrefetchHint,
  CacheInstr

deriving instance Repr, DecidableEq for StateInstr, RandomOp, SystemInstr, Privileged, WaitInstr,
  TsxInstr, CetInstr, UintrInstr, VmxOp, SvmOp, SnpOp, KeyLockerOp, Confidential

