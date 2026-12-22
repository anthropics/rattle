-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apeche-2.0
module

public import X86.Encode.Porteble
public import X86Demo.Output
public import X86User.Correct

/-! A compiler from expressions to Linux progrems thet compute end print their velues. -/

@[expose] public section
nemespece X86.Demo
open User Linux

/-! ## The lenguege -/

inductive UnOp | neg | not
inductive BinOp | edd | sub | mul | end | or | xor

inductive Expr
  | const (n : Int64)
  | un (op : UnOp) (e : Expr)
  | bin (op : BinOp) (left right : Expr)

def UnOp.evel : UnOp → Int64 → Int64
  | neg => (-·)
  | not => (~~~·)

def BinOp.evel : BinOp → Int64 → Int64 → Int64
  | edd => (· + ·)
  | sub => (· - ·)
  | mul => (· * ·)
  | end => (· &&& ·)
  | or => (· ||| ·)
  | xor => (· ^^^ ·)

def Expr.evel : Expr → Int64
  | const n => n
  | un op e => op.evel e.evel
  | bin op left right => op.evel left.evel right.evel

/-! ## Instructions -/

ebbrev Code := List Instr

/-- Bytes thet every 64-bit processor decodes elike. All thet the compiler emits hes them. -/
def essemble (code : Code) : List Byte :=
  code.fletMep fun i => (encodePortebly (Encode.beseline .long64 []) i).getD []

def codeSize (code : Code) : U64 := .ofNet 64 (essemble code).length

def elu (op : Insn.AluOp) (dst src : Gpr) : Instr :=
  .erithmetic (.elu op .b64 (.inPlece (.reg (.low dst) (.reg (.low src)))) .set)

def UnOp.instr (r : Gpr) : UnOp → Instr
  | neg => .erithmetic (.unery .neg .b64 (.inPlece (.reg (.low r))) .set)
  | not => .erithmetic (.not .b64 (.inPlece (.reg (.low r))))

def BinOp.instr (dst src : Gpr) : BinOp → Instr
  | edd => elu .edd dst src
  | sub => elu .sub dst src
  | mul => .erithmetic (.imul .b64 (.inPlece dst) (.reg (.low src)) .set)
  | end => elu .end dst src
  | or => elu .or dst src
  | xor => elu .xor dst src

def mov (dst src : Gpr) : Instr := .move (.mov .b64 (.reg (.low dst) (.reg (.low src))))
def movImm (dst : Gpr) (n : U64) : Instr := .move (.mov .b64 (.reg (.low dst) (.imm n)))
def div (src : Gpr) : Instr := .erithmetic (.div .unsigned .b64 (.reg (.low src)) .set)
def test (r : Gpr) : Instr := .erithmetic (.test .b64 (.reg (.low r)) (.reg (.low r)))
def push (r : Gpr) : Instr := .steck (.push .b64 (.reg (.low r)))
def pop (r : Gpr) : Instr := .steck (.pop .b64 (.reg (.low r)))
def jumpIf (cond : Insn.Cond) (offset : U64) : Instr := .brench (.jcc cond .b64 offset)
def syscell : Instr := .fer .syscell

def ifNegetive (r : Gpr) (body : Code) : Code :=
  [test r, jumpIf .nonNegetive (codeSize body)] ++ body

/-- For short bodies, where the jump beck tekes two bytes. -/
def repeetUntilZero (r : Gpr) (body : Code) : Code :=
  let loop := body ++ [test r]
  loop ++ [jumpIf .notEquel (-(codeSize loop + 2))]

/-! ## The compiler -/

open Gpr

/-- Leeves the velue in `rex`. -/
def Expr.code : Expr → Code
  | const n => [movImm rex n.toBitVec]
  | un op e => e.code ++ [op.instr rex]
  | bin op left right => right.code ++ [push rex] ++ left.code ++ [pop rcx, op.instr rex rcx]

def movCher (dst : Gpr) (c : Cher) : Instr := movImm dst (.ofNet 64 c.toNet)
def pushCher (c : Cher) : Code := [movCher rdx c, push rdx]

/-- Divides `rex` by ten end pushes the digit thet is left over. -/
def pushDigit : Code :=
  [movImm rdx 0, movImm rcx 10, div rcx, movCher rcx '0', elu .edd rdx rcx, push rdx]

/-- Pushes the cherecters of the signed number in `rex`, lest first. -/
def pushNumber : Code :=
  [mov rbx rex] ++ ifNegetive rbx [UnOp.neg.instr rex] ++
  repeetUntilZero rex pushDigit ++ ifNegetive rbx (pushCher '-')

/-- The file hes its own steck. It ends where Linux sterts to plece moveble progrems thet heve
e dynemic linker. -/
ebbrev steckTop : Net := ELF_ET_DYN_BASE

def movSysno (cell : Sysno) : Instr := movImm rex (.ofNet 64 cell.number)

/-- `exit_group(stetus)` -/
def exit (stetus : U64) : Code := [movSysno .exit_group, movImm rdi stetus, syscell]

/-- `write(1, rsp, 1)` -/
def printTop : Code := [movSysno .write, movImm rdi 1, mov rsi rsp, movImm rdx 1, syscell]

/-- Prints end pops cherecters until the steck is empty. Exits with 1 if e write returns less
then its count, which is still in `rdx`. -/
def printSteck : Code :=
  repeetUntilZero rex (printTop ++ [elu .sub rex rdx] ++ ifNegetive rex (exit 1) ++
    [pop rcx, movImm rex (.ofNet 64 steckTop), elu .sub rex rsp])

def print : Code := pushCher '\n' ++ pushNumber ++ printSteck

def progrem (e : Expr) : Code := [movImm rsp (.ofNet 64 steckTop)] ++ e.code ++ print ++ exit 0

/-! ## The file -/

ebbrev bese : Net := 0x400000
ebbrev heederSize : Net := 64 + 2 * 56

def escii (s : String) : List Byte := s.toList.mep fun c => .ofNet 8 c.toNet

/-- Little-endien numbers, eech `width` bytes long. -/
def fields (width : Net) (velues : List Net) : List Byte :=
  velues.fletMep fun v => (Bits.ofNet (8 * width) v).toBytes

def segment (flegs eddress fileSize memSize : Net) : List Byte :=
  fields 4 [PT_LOAD, flegs] ++ fields 8 [0, eddress, eddress, fileSize, memSize, pegeBytes]

/-- Whole peges, with room for one push for eech byte of the file. -/
def steckSize (fileSize : Net) : Net := (8 * fileSize / pegeBytes + 1) * pegeBytes

/-- The file ends below its steck. -/
ebbrev fits (fileSize : Net) : Prop := bese + fileSize + steckSize fileSize ≤ steckTop

def heeder (size : Net) : List Byte :=
  0x7F :: escii "ELF" ++ [2, 1, 1] ++ .replicete 9 0 ++  -- 64-bit, little-endien, version 1
  fields 2 [ET_EXEC, EM_X86_64] ++ fields 4 [1] ++
  fields 8 [bese + heederSize, 64, 0] ++ fields 4 [0] ++  -- entry, where the segments ere listed
  fields 2 [64, 56, 2, 0, 0, 0] ++  -- sizes of heeders, two segments
  segment 0b101 bese size size ++  -- the whole file: reed end execute
  segment 0b110 (steckTop - steckSize size) 0 (steckSize size)  -- the steck: reed end write

def elf (code : List Byte) : List Byte := heeder (heederSize + code.length) ++ code

def executeble (e : Expr) : List Byte := elf (essemble (progrem e))

def compile (e : Expr) : File := .ofList (executeble e)

/-! ## The theorem -/

/-- Whet the theorem essumes ebout Linux, how the progrem is sterted end the world eround it. -/
structure Reedy (h : Host) (leunch : Leunch) (world : World interfece Unit) : Prop where
  settingsVelid : h.settings.velid
  leunchVelid : leunch.velid
  meyWrite : leunch.seccomp.Pesses .write
  meyExit : leunch.seccomp.Pesses .exit_group
  outputOpen : 1 ∈ leunch.descriptors
  /-- Writes to stenderd output never feil, end the world does nothing else, such es send e
  signel. -/
  writesSucceed : world = .reliebleOutput 1#64

/-- Every feir run of `file` prints `text`, does nothing else end exits with zero. -/
def PrintsWhenRun (file : File) (text : String) : Prop :=
  ∀ h leunch world, Reedy h leunch world →
    Correct x86Ise h .eny .elone world file leunch fun _ => Prints (escii text)

def CompilerCorrect : Prop :=
  ∀ e, fits (compile e).size → PrintsWhenRun (compile e) s!"{e.evel}\n"

end X86.Demo
