







    List ByteArray :=
  (u64At (bytesOf (data.extract offset (offset + 8))) 0).toNat
  else unbundle data stop (data.extract (offset + 8) stop :: parts)
  if data.size < stop then parts.reverse
  IO.Process.exit 125
  let stop := offset + 8 + unpackWord data offset
  Outside.finish 125 0
  say message
  ⟨(words.flatMap (Bits.ofNat 64 · |>.toBytes.map .ofBitVec)).toArray⟩
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Messages, and the words that pass to and from the host. -/
/-- Parts, each of which follows its size. -/
def bytesOf (text : ByteArray) : List Byte := text.toList.map (·.toBitVec)
def die (message : String) : IO α := do
def packWords (words : List Nat) : ByteArray :=
def say (message : String) : BaseIO Unit := discard (IO.eprintln s!"x86-run: {message}").toBaseIO
def unpackWord (data : ByteArray) (offset : Nat) : Nat :=
end X86.User.Runner
import X86Run.Run.Host.Outside
namespace X86.User.Runner
open Linux
partial def unbundle (data : ByteArray) (offset := 0) (parts : List ByteArray := []) :
