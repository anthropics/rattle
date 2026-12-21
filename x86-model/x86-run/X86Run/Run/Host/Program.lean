-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import X86User.Linux.Execve.Call
import X86Run.Run.Engine.Setup
import X86Run.Run.Words

/-! Finding the file to load for a path. -/
namespace X86.User.Runner
open Linux

def fileOf (data : ByteArray) : File := ⟨data.size, fun i => data[i]!.toBitVec⟩

/-- The interpreter of a script, with its argument if any. Its name ends within 256 bytes. -/
def shebang (f : File) : Option (List (List Byte)) :=
  let blank := fun b => b == 32 || b == 9
  let trim := fun (text : List Byte) => ((text.dropWhile blank).reverse.dropWhile blank).reverse
  let line := trim ((f.bytes 2 254).takeWhile fun b => b != 10 && b != 0)
  let words := [line.takeWhile (!blank ·), trim (line.dropWhile (!blank ·))]
  let whole := ((f.bytes 2 254).dropWhile blank).any ([0, 9, 10, 32].contains ·)
  if f.uint 0 2 == 0x2123 && whole then some (words.filter (!·.isEmpty)) else none

def isProgram (data : ByteArray) : Bool :=
  let f := fileOf data
  Elf.isElf f && (Elf.Kind.parse f).isSome && (Elf.programHeaders f).isSome

def ENOEXEC := 8
def ELOOP := 40
def ELIBBAD := 80

/-- The file, its dynamic linker or nothing, and the arguments. -/
def resolveExecutable (line : Outside.Line) (path : List Byte) (args : List (List Byte)) :
    (depth : Nat := 6) → ExceptT U64 BaseIO (ByteArray × ByteArray × List (List Byte))
  | 0 => throw (negErrno ELOOP)
  | depth + 1 => do
    let data ← Outside.readExecutable line path
    if let some (next :: more) := shebang (fileOf data) then
      return ← resolveExecutable line next (next :: more ++ path :: args.tail) depth
