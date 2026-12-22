















































    [pop rcx, movImm rax (.ofNat 64 stackTop), alu .sub rax rsp])
    Correct x86Isa h .any .alone world file launch fun _ => Prints (ascii text)
  .arithmetic (.alu op .b64 (.inPlace (.reg (.low dst) (.reg (.low src)))) .set)
  /-- Writes to standard output never fail, and the world does nothing else, such as send a
  0x7F :: ascii "ELF" ++ [2, 1, 1] ++ .replicate 9 0 ++  -- 64-bit, little-endian, version 1
  [mov rbx rax] ++ ifNegative rbx [UnOp.neg.instr rax] ++
  [movImm rdx 0, movImm rcx 10, div rcx, movChar rcx '0', alu .add rdx rcx, push rdx]
  [test r, jumpIf .nonNegative (codeSize body)] ++ body
  code.flatMap fun i => (encodePortably (Encode.baseline .long64 []) i).getD []
  fields 2 [64, 56, 2, 0, 0, 0] ++  -- sizes of headers, two segments
  fields 2 [ET_EXEC, EM_X86_64] ++ fields 4 [1] ++
  fields 4 [PT_LOAD, flags] ++ fields 8 [0, address, address, fileSize, memSize, pageBytes]
  fields 8 [base + headerSize, 64, 0] ++ fields 4 [0] ++  -- entry, where the segments are listed
  launchValid : launch.valid
  let loop := body ++ [test r]
  loop ++ [jumpIf .notEqual (-(codeSize loop + 2))]
  mayExit : launch.seccomp.Passes .exit_group
  mayWrite : launch.seccomp.Passes .write
  outputOpen : 1 ∈ launch.descriptors
  repeatUntilZero rax (printTop ++ [alu .sub rax rdx] ++ ifNegative rax (exit 1) ++
  repeatUntilZero rax pushDigit ++ ifNegative rbx (pushChar '-')
  segment 0b101 base size size ++  -- the whole file: read and execute
  segment 0b110 (stackTop - stackSize size) 0 (stackSize size)  -- the stack: read and write
  settingsValid : h.settings.valid
  signal. -/
  values.flatMap fun v => (Bits.ofNat (8 * width) v).toBytes
  writesSucceed : world = .reliableOutput 1#64
  | add => (· + ·)
  | add => alu .add dst src
  | and => (· &&& ·)
  | and => alu .and dst src
  | bin (op : BinOp) (left right : Expr)
  | bin op left right => op.eval left.eval right.eval
  | bin op left right => right.code ++ [push rax] ++ left.code ++ [pop rcx, op.instr rax rcx]
  | const (n : Int64)
  | const n => [movImm rax n.toBitVec]
  | const n => n
  | mul => (· * ·)
  | mul => .arithmetic (.imul .b64 (.inPlace dst) (.reg (.low src)) .set)
  | neg => (-·)
  | neg => .arithmetic (.unary .neg .b64 (.inPlace (.reg (.low r))) .set)
  | not => (~~~·)
  | not => .arithmetic (.not .b64 (.inPlace (.reg (.low r))))
  | or => (· ||| ·)
  | or => alu .or dst src
  | sub => (· - ·)
  | sub => alu .sub dst src
  | un (op : UnOp) (e : Expr)
  | un op e => e.code ++ [op.instr rax]
  | un op e => op.eval e.eval
  | xor => (· ^^^ ·)
  | xor => alu .xor dst src
  ∀ e, fits (compile e).size → PrintsWhenRun (compile e) s!"{e.eval}\n"
  ∀ h launch world, Ready h launch world →
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## Instructions -/
/-! ## The compiler -/
/-! ## The file -/
/-! ## The language -/
/-! ## The theorem -/
/-! A compiler from expressions to Linux programs that compute and print their values. -/
/-- `exit_group(status)` -/
/-- `write(1, rsp, 1)` -/
/-- Bytes that every 64-bit processor decodes alike. All that the compiler emits has them. -/
/-- Divides `rax` by ten and pushes the digit that is left over. -/
/-- Every fair run of `file` prints `text`, does nothing else and exits with zero. -/
/-- For short bodies, where the jump back takes two bytes. -/
/-- Leaves the value in `rax`. -/
/-- Little-endian numbers, each `width` bytes long. -/
/-- Prints and pops characters until the stack is empty. Exits with 1 if a write returns less
/-- Pushes the characters of the signed number in `rax`, last first. -/
/-- The file ends below its stack. -/
/-- The file has its own stack. It ends where Linux starts to place movable programs that have
/-- What the theorem assumes about Linux, how the program is started and the world around it. -/
/-- Whole pages, with room for one push for each byte of the file. -/
@[expose] public section
a dynamic linker. -/
abbrev base : Nat := 0x400000
abbrev Code := List Instr
abbrev fits (fileSize : Nat) : Prop := base + fileSize + stackSize fileSize ≤ stackTop
abbrev headerSize : Nat := 64 + 2 * 56
abbrev stackTop : Nat := ELF_ET_DYN_BASE
def alu (op : Insn.AluOp) (dst src : Gpr) : Instr :=
def ascii (s : String) : List Byte := s.toList.map fun c => .ofNat 8 c.toNat
def assemble (code : Code) : List Byte :=
def BinOp.eval : BinOp → Int64 → Int64 → Int64
def BinOp.instr (dst src : Gpr) : BinOp → Instr
def codeSize (code : Code) : U64 := .ofNat 64 (assemble code).length
def compile (e : Expr) : File := .ofList (executable e)
def CompilerCorrect : Prop :=
def div (src : Gpr) : Instr := .arithmetic (.div .unsigned .b64 (.reg (.low src)) .set)
def elf (code : List Byte) : List Byte := header (headerSize + code.length) ++ code
def executable (e : Expr) : List Byte := elf (assemble (program e))
def exit (status : U64) : Code := [movSysno .exit_group, movImm rdi status, syscall]
def Expr.code : Expr → Code
def Expr.eval : Expr → Int64
def fields (width : Nat) (values : List Nat) : List Byte :=
def header (size : Nat) : List Byte :=
def ifNegative (r : Gpr) (body : Code) : Code :=
def jumpIf (cond : Insn.Cond) (offset : U64) : Instr := .branch (.jcc cond .b64 offset)
def mov (dst src : Gpr) : Instr := .move (.mov .b64 (.reg (.low dst) (.reg (.low src))))
def movChar (dst : Gpr) (c : Char) : Instr := movImm dst (.ofNat 64 c.toNat)
def movImm (dst : Gpr) (n : U64) : Instr := .move (.mov .b64 (.reg (.low dst) (.imm n)))
def movSysno (call : Sysno) : Instr := movImm rax (.ofNat 64 call.number)
def pop (r : Gpr) : Instr := .stack (.pop .b64 (.reg (.low r)))
def print : Code := pushChar '\n' ++ pushNumber ++ printStack
def printStack : Code :=
def PrintsWhenRun (file : File) (text : String) : Prop :=
def printTop : Code := [movSysno .write, movImm rdi 1, mov rsi rsp, movImm rdx 1, syscall]
def program (e : Expr) : Code := [movImm rsp (.ofNat 64 stackTop)] ++ e.code ++ print ++ exit 0
def push (r : Gpr) : Instr := .stack (.push .b64 (.reg (.low r)))
def pushChar (c : Char) : Code := [movChar rdx c, push rdx]
def pushDigit : Code :=
def pushNumber : Code :=
def repeatUntilZero (r : Gpr) (body : Code) : Code :=
def segment (flags address fileSize memSize : Nat) : List Byte :=
def stackSize (fileSize : Nat) : Nat := (8 * fileSize / pageBytes + 1) * pageBytes
def syscall : Instr := .far .syscall
def test (r : Gpr) : Instr := .arithmetic (.test .b64 (.reg (.low r)) (.reg (.low r)))
def UnOp.eval : UnOp → Int64 → Int64
def UnOp.instr (r : Gpr) : UnOp → Instr
end X86.Demo
inductive BinOp | add | sub | mul | and | or | xor
inductive Expr
inductive UnOp | neg | not
module
namespace X86.Demo
open Gpr
open User Linux
public import X86.Encode.Portable
public import X86Demo.Output
public import X86User.Correct
structure Ready (h : Host) (launch : Launch) (world : World interface Unit) : Prop where
than its count, which is still in `rdx`. -/
