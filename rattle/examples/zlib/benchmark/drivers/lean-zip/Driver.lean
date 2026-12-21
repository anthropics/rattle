




    (← IO.getStdout).write output
    -- The last field keeps the input alive, so that freeing it isn't timed.
    IO.eprintln s!"{time} {output.size} {input.size}"
    let input ← IO.FS.readBinFile path
    let output ← code task level input size
    let start ← IO.monoNanosNow
    let time := (← IO.monoNanosNow) - start
  -- time-batch.js puts files to warm up on first, and repeats the whole process.
  for (size, path) in pairs files do
  let level := level.toNat!.toUInt8
  let task :: level :: files := arguments | throw (.userError "too few arguments")
  match task with
  | "compress-raw" => pure (Deflate.deflateRaw input level)
  | "compress-zlib" => pure (ZlibEncode.compress input level)
  | "decompress-zlib" => IO.ofExcept (ZlibDecode.decompress input)
  | _ => []
  | _ => IO.ofExcept (Inflate.inflateSized input (sizeHint := size) (exact := true))
  | size :: path :: rest => (size.toNat!, path) :: pairs rest
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
@[noinline] def code (task : String) (level : UInt8) (input : ByteArray) (size : Nat) : IO ByteArray :=
def main (arguments : List String) : IO Unit := do
def pairs : List String → List (Nat × String)
import Zip.Native.Gzip
open Zip.Native
