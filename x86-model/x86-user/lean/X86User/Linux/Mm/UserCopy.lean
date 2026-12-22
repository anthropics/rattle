







    demand (refused.all (← getMm).bufferMustFault)
    fail EFAULT
    forM (fun y => request (.pin y)) usable
    growToRefused x refused
    let start := max a (page * pageBytes)
    when (r.kind == .write && (← chance .partialWrite)) (havocAll usable)
    ⟨Bits.ofNat 64 start, min (a + r.size) ((page + 1) * pageBytes) - start, r.kind⟩
  (List.range' (a / pageBytes) (pagesFor (a + r.size) - a / pageBytes)).map fun page =>
  copyOut a bytes
  failIfFaults (.forStore a bytes)
  failIfFaults ⟨a, size, .read⟩
  let a := r.start.toNat
  let refused := (splitByPage r).filter x.bufferMustFault
  let usable := (splitByPage r).filter (!x.bufferMustFault ·)
  let x ← getMm
  pinRead a size
  when (!refused.isEmpty) do
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Copies between the kernel and a buffer that may fault. `pinRead` and `copyOut` in `Monad` are
/-- Fail with EFAULT if a page is sure to fault. It must stay so while Linux uses the others. -/
/-- The parts of a range within each page. -/
@[expose] public section
def copyFromUser (a : U64) (size : Nat) : M (List Byte) := do
def copyToUser (a : U64) (bytes : List Byte) : M Unit := do
def failIfFaults (r : Buffer) : M Unit := do
def splitByPage (r : Buffer) : List Buffer :=
end X86.User.Linux
instead if a page of it is sure to fault. -/
module
namespace X86.User.Linux
public import X86User.Linux.Mm.Stack
undefined unless the whole buffer is promised. `copyFromUser` and `copyToUser` fail with EFAULT
