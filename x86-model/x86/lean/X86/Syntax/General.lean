-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Syntax.Operand

/-! General-purpose instructions, grouped as in SDM 1 5.1 and APM 1 3.3. -/

@[expose] public section
namespace X86.Insn

inductive Direction | left | right
inductive Sign | unsigned | signed

/-- APX can tell some instructions to leave the flags alone (NF). -/
inductive FlagEffect | set | keep

/-! ## Data transfer -/

/-- If the condition fails, memory is not accessed. A register destination is written in full. -/
inductive CfcmovOperands (sz : Size)
  /-- Zero on failure. -/
  | toReg (dst : Gpr) (src : RegMem sz)
  | toMem (dst : Address) (src : Gpr)
  /-- `other` on failure. -/
  | select (dst other : Gpr) (src : RegMem sz)

inductive EnqcmdOp | enqcmd | enqcmds

inductive Move
  | mov (size : Size) (operands : TwoOperands size)
  /-- MOVZX, MOVSX and MOVSXD; on RAX also CBW, CWDE and CDQE. Some encodings have a source as
  wide as the destination, or wider. -/
  | extend (sign : Sign) (size : Size16Up) (dst : Gpr) (srcSize : Size32Down)
      (src : RegMem srcSize.size)
  /-- CWD, CDQ and CQO fill RDX with the sign of RAX. -/
  | cwd (size : Size16Up)
  /-- A load with a hint that other processors will read the line too. It only steers caches. -/
  | movrs (size : Size) (dst : Reg size) (src : Address)
  /-- MOVBE reverses the bytes. -/
  | movbeLoad (size : Size16Up) (dst : Gpr) (src : RegMem size.size)
  | movbeStore (size : Size16Up) (dst : Address) (src : Gpr)
  | bswap (size : Size16Up) (dst : Gpr)
  /-- Load AL from the table at RBX, indexed by AL. -/
  | xlat (seg : Seg) (addressSize : Size16Up)
  | lea (size : Size16Up) (dst : Gpr) (src : Address)
  | cmovcc (cond : Cond) (size : Size16Up) (dst : Ndd Gpr Gpr) (src : RegMem size.size)
  | cfcmovcc (cond : Cond) (size : Size16Up) (operands : CfcmovOperands size.size)
  /-- A non-temporal store. -/
  | movnti (size : Size32Up) (dst : Address) (src : Gpr)
  /-- A non-temporal store that is atomic when aligned. -/
  | movdiri (size : Size32Up) (dst : Address) (src : Gpr)
  /-- Copy 64 bytes with one atomic non-temporal store. -/
  | movdir64b (dst : Gpr) (src : Address)
  /-- Send 64 bytes to a device. Sent to memory, they are dropped and ZF asks for a retry. -/
  | enqcmd (op : EnqcmdOp) (dst : Gpr) (src : Address)
  | nop
  /-- UD2 and other opcodes that are read in full and then invalid. -/
  | ud2

/-! ## Exchange -/

inductive RaoOp | aadd | aand | aor | axor

inductive Exchange
  | xchg (size : Size) (left : RegMem size) (right : Reg size)
  | xadd (size : Size) (dst : RmwDest size) (src : Reg size)
  | cmpxchg (size : Size) (dst : RmwDest size) (src : Reg size)
  /-- CMPXCHG8B and CMPXCHG16B, on two words of `size`. -/
  | cmpxchg8b16b (size : Size32Up) (lock : Lock) (dst : Address)
  /-- Add to memory if it compares as `cond` says; always locked. -/
  | cmpccxadd (cond : Cond) (size : Size32Up) (dst : Address) (compared addend : Gpr)
  /-- An atomic update ordered like a non-temporal store. Only its faults are modelled. -/
  | rao (op : RaoOp) (size : Size32Up) (dst : Address) (src : Gpr)

/-! ## The stack -/

/-- `size` is the width of a slot. -/
inductive StackInstr
  | push (size : Size16Up) (src : RegMemImm size.size)
  | pop (size : Size16Up) (dst : RegMem size.size)
  | push2 (first second : Gpr)
  | pop2 (first second : Gpr)
  | pusha (size : Size16To32)
  | popa (size : Size16To32)
  /-- Make a stack frame, copying `level - 1` outer frame pointers. -/
  | enter (size : Size16Up) (frameSize : Bits 16) (level : Bits 8)
  | leave (size : Size16Up)

/-! ## Arithmetic, logic and comparison -/

inductive AluOp | add | sub | and | or | xor
inductive CarryOp | adc | sbb
inductive AdxOp | adcx | adox
inductive UnaryOp | inc | dec | neg

inductive SourceCond
  | always | never
  | cond (c : Cond)

/-- If the condition fails, a comparison sets these flags instead, with PF as CF and AF clear. -/
structure Guard where
  cond : SourceCond
  (of sf zf cf : Bool)

/-- The binary result that is corrected to decimal. -/
inductive Adjusted | sum | difference

inductive Arithmetic
  | alu (op : AluOp) (size : Size) (operands : Ndd (RmwOperands size) (TwoOperands size))
      (effect : FlagEffect)
  | withCarry (op : CarryOp) (size : Size) (operands : Ndd (RmwOperands size) (TwoOperands size))
  /-- Add with a carry in CF or OF, and change no other flag. -/
  | adx (op : AdxOp) (size : Size32Up) (dst : Ndd Gpr Gpr) (src : RegMem size.size)
  | unary (op : UnaryOp) (size : Size) (dst : Ndd (RmwDest size) (RegMem size))
      (effect : FlagEffect)
  | not (size : Size) (dst : Ndd (RmwDest size) (RegMem size))
  | cmp (size : Size) (operands : TwoOperands size)
  | test (size : Size) (left : RegMem size) (right : RegImm size)
  | ccmp (guard : Guard) (size : Size) (operands : TwoOperands size)
  | ctest (guard : Guard) (size : Size) (left : RegMem size) (right : RegImm size)
  /-- One-operand MUL and IMUL. -/
  | mul (sign : Sign) (size : Size) (src : RegMem size) (effect : FlagEffect)
  | imul (size : Size16Up) (dst : Ndd Gpr Gpr) (src : RegMem size.size) (effect : FlagEffect)
  | imulImm (size : Size16Up) (dst : Gpr) (src : RegMem size.size) (factor : Bits size.bits)
      (effect : FlagEffect)
  /-- The 16-bit form that clears the rest of the register. -/
  | imulzu (dst : Gpr) (src : RegMem .b16) (factor : Bits 16) (effect : FlagEffect)
  | mulx (size : Size32Up) (high low : Gpr) (src : RegMem size.size)
  | div (sign : Sign) (size : Size) (src : RegMem size) (effect : FlagEffect)
  /-- AAA and AAS correct one decimal digit in AL and carry into AH. -/
  | asciiAdjust (result : Adjusted)
  /-- DAA and DAS correct two decimal digits in AL. -/
  | decimalAdjust (result : Adjusted)
  | aam (base : Bits 8)
  | aad (base : Bits 8)

/-! ## Shifts and rotates -/

inductive ShiftOp | shl | shr | sar | rol | ror
inductive PlainShift | shl | shr | sar

inductive Shift
  | shift (op : ShiftOp) (size : Size) (dst : Ndd (RegMem size) (RegMem size)) (count : ShiftCount)
      (effect : FlagEffect)
  /-- SHLD and SHRD. -/
  | doubleShift (direction : Direction) (size : Size16Up)
      (dst : Ndd (RegMem size.size) (RegMem size.size)) (fill : Gpr) (count : ShiftCount)
      (effect : FlagEffect)
  /-- RCL and RCR. -/
