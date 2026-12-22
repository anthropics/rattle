
















































      (count : ShiftCount)
      (dst : Ndd (RegMem size.size) (RegMem size.size)) (fill : Gpr) (count : ShiftCount)
      (effect : FlagEffect)
      (effect : FlagEffect)
      (effect : FlagEffect)
      (effect : FlagEffect)
      (effect : FlagEffect)
      (effect : FlagEffect)
      (effect : FlagEffect)
      (src : RegMem srcSize.size)
  (of sf zf cf : Bool)
  /-- `other` on failure. -/
  /-- A load with a hint that other processors will read the line too. It only steers caches. -/
  /-- A non-temporal store that is atomic when aligned. -/
  /-- A non-temporal store. -/
  /-- AAA and AAS correct one decimal digit in AL and carry into AH. -/
  /-- Add to memory if it compares as `cond` says; always locked. -/
  /-- Add with a carry in CF or OF, and change no other flag. -/
  /-- An atomic update ordered like a non-temporal store. Only its faults are modelled. -/
  /-- BSF and BSR. -/
  /-- CMPXCHG8B and CMPXCHG16B, on two words of `size`. -/
  /-- Copy 64 bytes with one atomic non-temporal store. -/
  /-- CWD, CDQ and CQO fill RDX with the sign of RAX. -/
  /-- DAA and DAS correct two decimal digits in AL. -/
  /-- Fill AL with CF. SDM 3B 25.15. -/
  /-- IN and OUT; the port is in DX if not given. -/
  /-- JCXZ, JECXZ and JRCXZ; `counter` is the width of RCX. -/
  /-- LDS, LES, LFS, LGS and LSS. -/
  /-- Load AL from the table at RBX, indexed by AL. -/
  /-- Make a stack frame, copying `level - 1` outer frame pointers. -/
  /-- MOVBE reverses the bytes. -/
  /-- MOVZX, MOVSX and MOVSXD; on RAX also CBW, CWDE and CDQE. Some encodings have a source as
  /-- One-operand MUL and IMUL. -/
  /-- RCL and RCR. -/
  /-- RDFSBASE, RDGSBASE, WRFSBASE and WRGSBASE. -/
  /-- Send 64 bytes to a device. Sent to memory, they are dropped and ZF asks for a retry. -/
  /-- SETcc on the whole register. -/
  /-- SHLD and SHRD. -/
  /-- SHLX, SHRX and SARX, which like RORX keep the flags. -/
  /-- Strings from and to the port in DX. -/
  /-- The 16-bit form that clears the rest of the register. -/
  /-- The width of RSI, RDI and RCX. -/
  /-- TZCNT and LZCNT. -/
  /-- UD2 and other opcodes that are read in full and then invalid. -/
  /-- Zero on failure. -/
  addressSize : Size16Up
  cond : SourceCond
  deriving DecidableEq
  op : StringOp
  size : Size
  wide as the destination, or wider. -/
  | aad (base : Bits 8)
  | aam (base : Bits 8)
  | adx (op : AdxOp) (size : Size32Up) (dst : Ndd Gpr Gpr) (src : RegMem size.size)
  | alu (op : AluOp) (size : Size) (operands : Ndd (RmwOperands size) (TwoOperands size))
  | always | never
  | andn (size : Size32Up) (dst left : Gpr) (right : RegMem size.size) (effect : FlagEffect)
  | arpl (dst : RegMem .b16) (src : Gpr)
  | asciiAdjust (result : Adjusted)
  | bextr (size : Size32Up) (dst : Gpr) (src : RegMem size.size) (control : Gpr)
  | bitModify (op : BtOp) (size : Size16Up) (base : RmwDest size.size) (offset : RegImm size.size)
  | bls (op : BlsOp) (size : Size32Up) (dst : Gpr) (src : RegMem size.size) (effect : FlagEffect)
  | bound (size : Size16To32) (index : Gpr) (bounds : Address)
  | bswap (size : Size16Up) (dst : Gpr)
  | bt (size : Size16Up) (base : RegMem size.size) (offset : RegImm size.size)
  | bzhi (size : Size32Up) (dst : Gpr) (src : RegMem size.size) (index : Gpr) (effect : FlagEffect)
  | call (size : Size16Up) (offset : Bits 64)
  | callFar (size : Size16Up) (target : FarPointer size.size)
  | callIndirect (tracking : Tracking) (size : Size16Up) (target : RegMem size.size)
  | carryRotate (direction : Direction) (size : Size) (dst : Ndd (RegMem size) (RegMem size))
  | ccmp (guard : Guard) (size : Size) (operands : TwoOperands size)
  | cfcmovcc (cond : Cond) (size : Size16Up) (operands : CfcmovOperands size.size)
  | clc | stc | cmc | cld | std | cli | sti | lahf | sahf
  | cldemote (target : Address)
  | clflush (target : Address)
  | clflushopt (target : Address)
  | clwb (target : Address)
  | clzero (seg : Seg) (addressSize : Size16Up)
  | cmovcc (cond : Cond) (size : Size16Up) (dst : Ndd Gpr Gpr) (src : RegMem size.size)
  | cmp (size : Size) (operands : TwoOperands size)
  | cmpccxadd (cond : Cond) (size : Size32Up) (dst : Address) (compared addend : Gpr)
  | cmps (seg : Seg) (loop : Rep)
  | cmpxchg (size : Size) (dst : RmwDest size) (src : Reg size)
  | cmpxchg8b16b (size : Size32Up) (lock : Lock) (dst : Address)
  | cond (c : Cond)
  | countZeros (start : Half) (size : Size16Up) (dst : Gpr) (src : RegMem size.size)
  | crc32 (size : Size) (dst : Gpr) (src : RegMem size)
  | ctest (guard : Guard) (size : Size) (left : RegMem size) (right : RegImm size)
  | cwd (size : Size16Up)
  | decimalAdjust (result : Adjusted)
  | div (sign : Sign) (size : Size) (src : RegMem size) (effect : FlagEffect)
  | doubleShift (direction : Direction) (size : Size16Up)
  | enqcmd (op : EnqcmdOp) (dst : Gpr) (src : Address)
  | enter (size : Size16Up) (frameSize : Bits 16) (level : Bits 8)
  | extend (sign : Sign) (size : Size16Up) (dst : Gpr) (srcSize : Size32Down)
  | imm (selector : Bits 16) (offset : Bits sz.bits)
  | imul (size : Size16Up) (dst : Ndd Gpr Gpr) (src : RegMem size.size) (effect : FlagEffect)
  | imulImm (size : Size16Up) (dst : Gpr) (src : RegMem size.size) (factor : Bits size.bits)
  | imulzu (dst : Gpr) (src : RegMem .b16) (factor : Bits 16) (effect : FlagEffect)
  | inPort (size : Size32Down) (port : Option (Bits 8))
  | ins (size : Size32Down) (addressSize : Size16Up) (times : Times)
  | int (vector : Bits 8)
  | int3 | int1 | into
  | iret (size : Size16Up)
  | jcc (cond : Cond) (size : Size16Up) (offset : Bits 64)
  | jmp (size : Size16Up) (offset : Bits 64)
  | jmpabs (target : Bits 64)
  | jmpFar (size : Size16Up) (target : FarPointer size.size)
  | jmpIndirect (tracking : Tracking) (size : Size16Up) (target : RegMem size.size)
  | jrcxz (counter size : Size16Up) (offset : Bits 64)
  | lar (size : Size16Up) (dst : Gpr) (selector : RegMem .b16)
  | lea (size : Size16Up) (dst : Gpr) (src : Address)
  | leave (size : Size16Up)
  | loadFar (size : Size16Up) (seg : LoadableSeg) (dst : Gpr) (src : Address)
  | lods (seg : Seg) (times : Times)
  | loop (op : LoopOp) (counter size : Size16Up) (offset : Bits 64)
  | lsl (size : Size16Up) (dst : Gpr) (selector : RegMem .b16)
  | mem (a : Address)
  | mem (a : Address)
  | mov (size : Size) (operands : TwoOperands size)
  | movbeLoad (size : Size16Up) (dst : Gpr) (src : RegMem size.size)
  | movbeStore (size : Size16Up) (dst : Address) (src : Gpr)
  | movdir64b (dst : Gpr) (src : Address)
  | movdiri (size : Size32Up) (dst : Address) (src : Gpr)
  | movFromSeg (dst : RegMem16) (src : Seg)
  | movnti (size : Size32Up) (dst : Address) (src : Gpr)
  | movrs (size : Size) (dst : Reg size) (src : Address)
  | movs (seg : Seg) (times : Times)
  | movToSeg (dst : LoadableSeg) (src : RegMem .b16)
  | mul (sign : Sign) (size : Size) (src : RegMem size) (effect : FlagEffect)
  | mulx (size : Size32Up) (high low : Gpr) (src : RegMem size.size)
  | nop
  | not (size : Size) (dst : Ndd (RmwDest size) (RegMem size))
  | outPort (size : Size32Down) (port : Option (Bits 8))
  | outs (size : Size32Down) (seg : Seg) (addressSize : Size16Up) (times : Times)
  | pdep (size : Size32Up) (dst src : Gpr) (mask : RegMem size.size)
  | pext (size : Size32Up) (dst src : Gpr) (mask : RegMem size.size)
  | pop (size : Size16Up) (dst : RegMem size.size)
  | pop2 (first second : Gpr)
  | popa (size : Size16To32)
  | popcnt (size : Size16Up) (dst : Gpr) (src : RegMem size.size) (effect : FlagEffect)
  | popf (size : Size16Up)
  | popSeg (size : Size16Up) (dst : LoadableSeg)
  | prefetch (hint : PrefetchHint) (target : Address)
  | push (size : Size16Up) (src : RegMemImm size.size)
  | push2 (first second : Gpr)
  | pusha (size : Size16To32)
  | pushf (size : Size16Up)
  | pushSeg (size : Size16Up) (src : Seg)
  | rao (op : RaoOp) (size : Size32Up) (dst : Address) (src : Gpr)
  | readBase (size : Size32Up) (dst : Gpr) (src : BaseSeg)
  | reg (size : Size16Up) (r : Gpr)
  | ret (size : Size16Up) (popBytes : Bits 16)
  | retFar (size : Size16Up) (popBytes : Bits 16)
  | rorx (size : Size32Up) (dst : Gpr) (src : RegMem size.size) (count : Bits 8)
  | salc
  | scan (start : Half) (size : Size16Up) (dst : Gpr) (src : RegMem size.size)
  | scas (loop : Rep)
  | select (dst other : Gpr) (src : RegMem sz)
  | setcc (cond : Cond) (dst : RegMem .b8)
  | setzucc (cond : Cond) (dst : Gpr)
  | sfence | lfence | mfence | serialize | mcommit | pause
  | shift (op : ShiftOp) (size : Size) (dst : Ndd (RegMem size) (RegMem size)) (count : ShiftCount)
  | shiftx (op : PlainShift) (size : Size32Up) (dst : Gpr) (src : RegMem size.size) (count : Gpr)
  | stos (times : Times)
  | syscall | sysenter
  | test (size : Size) (left : RegMem size) (right : RegImm size)
  | toMem (dst : Address) (src : Gpr)
  | toReg (dst : Gpr) (src : RegMem sz)
  | ud2
  | unary (op : UnaryOp) (size : Size) (dst : Ndd (RmwDest size) (RegMem size))
  | verr (selector : RegMem .b16)
  | verw (selector : RegMem .b16)
  | withCarry (op : CarryOp) (size : Size) (operands : Ndd (RmwOperands size) (TwoOperands size))
  | writeBase (size : Size32Up) (dst : BaseSeg) (src : Gpr)
  | xadd (size : Size) (dst : RmwDest size) (src : Reg size)
  | xchg (size : Size) (left : RegMem size) (right : Reg size)
  | xlat (seg : Seg) (addressSize : Size16Up)
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## Arithmetic, logic and comparison -/
/-! ## Bits and bytes -/
/-! ## Data transfer -/
/-! ## Exchange -/
/-! ## Far transfers, software interrupts and system calls -/
/-! ## Fences and cache control -/
/-! ## Flags -/
/-! ## Near jumps, calls and returns -/
/-! ## Ports -/
/-! ## Segments -/
/-! ## Shifts and rotates -/
/-! ## Strings -/
/-! ## The stack -/
/-! General-purpose instructions, grouped as in SDM 1 5.1 and APM 1 3.3. -/
/-- `seg` is the segment of the operand at RSI. -/
/-- `size` is the width of a slot. -/
/-- `size` is the width of the target and of the return address.
/-- A register, or 16 bits of memory. -/
/-- A segment selector with an offset. In memory the offset comes first. -/
/-- APX can tell some instructions to leave the flags alone (NF). -/
/-- If the condition fails, a comparison sets these flags instead, with PF as CF and AF clear. -/
/-- If the condition fails, memory is not accessed. A register destination is written in full. -/
/-- The binary result that is corrected to decimal. -/
/-- The NOTRACK prefix lets an indirect branch land on something other than ENDBR. -/
/-- The segment registers whose base is read and written directly. -/
/-- The suffix of the PREFETCH mnemonic. -/
@[expose] public section
`offset` is relative to the next instruction. -/
end X86.Insn
inductive Adjusted | sum | difference
inductive AdxOp | adcx | adox
inductive AluOp | add | sub | and | or | xor
inductive Arithmetic
inductive BaseSeg | fs | gs
inductive BitOps
inductive BlsOp | blsi | blsmsk | blsr
inductive Branch
inductive BtOp | bts | btr | btc
inductive CacheInstr
inductive CarryOp | adc | sbb
inductive CfcmovOperands (sz : Size)
inductive Direction | left | right
inductive EnqcmdOp | enqcmd | enqcmds
inductive Exchange
inductive FarInstr
inductive FarPointer (sz : Size)
inductive FlagEffect | set | keep
inductive FlagInstr
inductive LoopOp | loop | loope | loopne
inductive Move
inductive PlainShift | shl | shr | sar
inductive PortInstr
inductive PrefetchHint | none | t0 | t1 | t2 | nta | w | it0 | it1 | rst2
inductive RaoOp | aadd | aand | aor | axor
inductive RegMem16
inductive SegmentInstr
inductive Shift
inductive ShiftOp | shl | shr | sar | rol | ror
inductive Sign | unsigned | signed
inductive SourceCond
inductive StackInstr
inductive StringOp
inductive Times | once | counted
inductive Tracking | tracked | noTrack
inductive UnaryOp | inc | dec | neg
module
namespace X86.Insn
public import X86.Syntax.Operand
structure Guard where
structure StringInstr where
