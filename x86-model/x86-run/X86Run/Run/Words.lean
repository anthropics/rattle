-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import X86Run.Run.Host.Outside

/-! Messages, and the words that pass to and from the host. -/
namespace X86.User.Runner
open Linux

def say (message : String) : BaseIO Unit := discard (IO.eprintln s!"x86-run: {message}").toBaseIO

def die (message : String) : IO α := do
  say message
  Outside.finish 125 0
  IO.Process.exit 125

def bytesOf (text : ByteArray) : List Byte := text.toList.map (·.toBitVec)
