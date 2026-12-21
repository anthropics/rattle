-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.Mm.Touch

/-! `mprotect` and `mseal`. -/

@[expose] public section
namespace X86.User.Linux

/-- The frame is private, and behind a page of `p` that passes the test. -/
def MmState.backsPrivatePage (x : MmState) (p : PageRange) (test : UserPage → Bool) (frame : Nat) :
    Bool :=
  !x.allPages p (·.all fun m => m.frame != frame || !test m) && !x.shared.get frame

/-- Rights are withdrawn first. One by one, threads drop the code from pages that end up not
executable, or private and no longer writable. A file may be mapped meanwhile. -/
def changeProtection (p : PageRange) (prot : U64) : M Unit := do
  let old ← getModifyMm (restrictProt p prot)
  demand (!has prot PROT_EXEC || !p.toList.any old.mayStillRun)
  let closed := old.backsPrivatePage p (·.writable && !has prot PROT_WRITE)
  when (has prot PROT_WRITE) (makeWritable p fun x => x)
  let drops := fun j (x : State) thread frame => thread == j
    && ((onMm (setProt p prot) x).cannotRun thread frame
      || x.backsPrivatePage p (fun _ => !has prot PROT_EXEC) frame || closed frame)
  let threads := (← get).spaceThreads
  inAnyOrder (fun j => request (.flushCode (drops j))) threads threads.length
  if has prot PROT_WRITE then makeWritable p (setProt p prot) else modifyMm (setProt p prot)

variable (A : Allocator) (cause : SyscallArgs)

/-- A failure has changed the pages before some page, the first hole or seal at the latest. -/
def mprotectPages (p : PageRange) (prot : U64) : M Unit := do
  spareVdso p
  drain
  match ← allocateAt A (fun _ => .modify cause p) fun x => x with
  | .granted _ _ => changeProtection p prot
  | .refused x error => do
    let last := p.find fun page => x.surelyFree page || x.sealed.get page
    let part ← choose (.upTo (p.count - 1))
    let stop := if error.isNone then last else min last (p.first + part)
    changeProtection (.span p.first stop) prot
    failIf (x.surelyFree stop) ENOMEM
    failRefused (x.changeError ⟨stop, 1⟩) [EPERM, EACCES] error

/-- The lowest page that may be in one mapping with this page of the stack. -/
def MmState.stackPartFrom (x : MmState) (page : Nat) : Nat :=
  let alike := fun q => (x.pages.get q).isNone || (x.isStack q
    && (x.rightsAt q == x.rightsAt page || !x.rightsExact.get q || !x.rightsExact.get page))
  page + 1 - ((List.range (page + 1 - x.stack.low)).takeWhile fun k => alike (page - k)).length

/-- `PROT_GROWSDOWN` starts where the first mapping in `p` starts, which must be stack. A failure
within one mapping changes nothing. What the stack gains meanwhile changes too. -/
