-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

import Zip.Native.Gzip
open Zip.Native

@[noinline] def code (task : String) (level : UInt8) (input : ByteArray) (size : Nat) : IO ByteArray :=
  match task with
  | "compress-zlib" => pure (ZlibEncode.compress input level)
  | "decompress-zlib" => IO.ofExcept (ZlibDecode.decompress input)
  | "compress-raw" => pure (Deflate.deflateRaw input level)
  | _ => IO.ofExcept (Inflate.inflateSized input (sizeHint := size) (exact := true))

def pairs : List String → List (Nat × String)
  | size :: path :: rest => (size.toNat!, path) :: pairs rest
