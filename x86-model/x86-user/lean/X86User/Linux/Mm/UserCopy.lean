-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.Mm.Stack

/-! Copies between the kernel and a buffer that may fault. `pinRead` and `copyOut` in `Monad` are
undefined unless the whole buffer is promised. `copyFromUser` and `copyToUser` fail with EFAULT
instead if a page of it is sure to fault. -/

@[expose] public section
namespace X86.User.Linux

/-- The parts of a range within each page. -/
def splitByPage (r : Buffer) : List Buffer :=
  let a := r.start.toNat
  (List.range' (a / pageBytes) (pagesFor (a + r.size) - a / pageBytes)).map fun page =>
    let start := max a (page * pageBytes)
    ⟨Bits.ofNat 64 start, min (a + r.size) ((page + 1) * pageBytes) - start, r.kind⟩

/-- Fail with EFAULT if a page is sure to fault. It must stay so while Linux uses the others. -/
