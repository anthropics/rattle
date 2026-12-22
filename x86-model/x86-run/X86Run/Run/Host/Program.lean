









      ((numbersIn (bytesOf kept)).filter (!closing ·)).flatMap (Bits.ofNat 32 · |>.toBytes)
      (Outside.readExecutable line ·)
      return ← resolveExecutable line next (next :: more ++ path :: args.tail) depth
    (depth : Nat := 6) → ExceptT U64 BaseIO (ByteArray × ByteArray × List (List Byte))
    (stack : Nat) (closing : Nat → Bool) (forced : Option U64) : BaseIO Outside.Pending := do
    forced.forM throw
    if let some (next :: more) := shebang (fileOf data) then
    if long || max ARG_MAX (min (stack / 4) (6 <<< 20)) < size then throw (negErrno E2BIG)
    let data ← Outside.readExecutable line path
    let fixed := Bits.ofBool 64 (← Outside.fixedLayout line)
    let found ← resolveExecutable line path args
    let kept :=
    let linker ← ((Elf.parse (fileOf data)).bind (·.interpreter)).mapM
    let most := max (Stack.cStrings found.2.2).length (Stack.cStrings args).length
    let parts := bytesOf file :: bytesOf linker :: auxv :: kept :: args
    let size := most + (Stack.cStrings (path :: env)).length + 8 * (args.tail ++ env).length + 8
    Outside.selectExecutable line path
    pure (found, ← Outside.descriptors line)
    return (data, linker.getD .empty, args.headD [] :: args.tail)
    return ⟨line, .execve, [], fixed, parts, none, fun _ => true⟩
    unless isProgram data do throw (negErrno ENOEXEC)
    unless linker.all isProgram do throw (negErrno ELIBBAD)
  Elf.isElf f && (Elf.Kind.parse f).isSome && (Elf.programHeaders f).isSome
  else execPath path more
  if f.uint 0 2 == 0x2123 && whole then some (words.filter (!·.isEmpty)) else none
  if path.isEmpty && !more.tail.any (has · (.ofNat 64 AT_EMPTY_PATH)) then path
  let blank := fun b => b == 32 || b == 9
  let checked := do
  let f := fileOf data
  let line := trim ((f.bytes 2 254).takeWhile fun b => b != 10 && b != 0)
  let long := (args ++ env).any (MAX_ARG_STRLEN ≤ ·.length)
  let trim := fun (text : List Byte) => ((text.dropWhile blank).reverse.dropWhile blank).reverse
  let whole := ((f.bytes 2 254).dropWhile blank).any ([0, 9, 10, 32].contains ·)
  let words := [line.takeWhile (!blank ·), trim (line.dropWhile (!blank ·))]
  match ← checked.run with
  | .error e => return ⟨line, .execve, [], e, [], none, fun _ => true⟩
  | .ok ((file, linker, args), kept) =>
  | 0 => throw (negErrno ELOOP)
  | depth + 1 => do
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Finding the file to load for a path. -/
/-- Answers a request for `execve`. Strings and pointers may fill a quarter of the stack limit,
/-- The file, its dynamic linker or nothing, and the arguments. -/
/-- The interpreter of a script, with its argument if any. Its name ends within 256 bytes. -/
/-- The path to open. An empty one names no file without `AT_EMPTY_PATH`. -/
`closing` are not kept. -/
def answerExecve (line : Outside.Line) (auxv path : List Byte) (args env : List (List Byte))
def ELIBBAD := 80
def ELOOP := 40
def ENOEXEC := 8
def fileOf (data : ByteArray) : File := ⟨data.size, fun i => data[i]!.toBitVec⟩
def isProgram (data : ByteArray) : Bool :=
def pathToOpen (path : List Byte) (more : List U64) : List Byte :=
def resolveExecutable (line : Outside.Line) (path : List Byte) (args : List (List Byte)) :
def shebang (f : File) : Option (List (List Byte)) :=
def unpackStrings (data : List Byte) : List (List Byte) := (data.splitOn 0).dropLast
end X86.User.Runner
from 128 KiB up to 6 MiB, and a string is shorter than 128 KiB. Descriptors that a call may still be
import X86Run.Run.Engine.Setup
import X86Run.Run.Words
import X86User.Linux.Execve.Call
namespace X86.User.Runner
open Linux
