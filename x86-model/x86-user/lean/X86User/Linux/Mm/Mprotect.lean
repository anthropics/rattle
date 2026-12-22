












      && !x.files.any fun v => v.segment && x.stillMapsIn p v)
      fail ENOMEM
      failIf (a == 0#64) ENOMEM
      let part ← choose (.upTo (p.count - 1))
      onPages a size (mprotectPages A cause · rights)
      when error.isSome (modifyMm (sealPages ⟨p.first, part⟩))
      || x.backsPrivatePage p (fun _ => !has prot PROT_EXEC) frame || closed frame)
    && ((onMm (setProt p prot) x).cannotRun thread frame
    && (x.rightsAt q == x.rightsAt page || !x.rightsExact.get q || !x.rightsExact.get page))
    Bool :=
    changeProtection (.span p.first stop) prot
    changeProtection q prot
    demand (!p.toList.any (fun page => (x.forkAdvice.get page).wipeOnFork)
    demand (isProtection rights)
    else onPages a size (mprotectStack A cause · rights)
    failIf (!hasFlags rights PROT_NONE (readWrite ||| PROT_EXEC)) EINVAL
    failIf (p.count != pagesFor size.toNat || p.toList.any x.surelyFree) ENOMEM
    failIf (PageRange.of a size).wraps ENOMEM
    failIf (x.surelyFree stop) ENOMEM
    failRefused (x.changeError ⟨stop, 1⟩) [EPERM, EACCES] error
    grantOrFail A (.modify cause q) (x.changeError q) [EPERM, EACCES] (splitStack q)
    if !has prot PROT_GROWSDOWN then
    let last := p.find fun page => x.surelyFree page || x.sealed.get page
    let part ← choose (.upTo (p.count - 1))
    let stop := if error.isNone then last else min last (p.first + part)
    let x ← getMm
    match ← allocateAt A (fun _ => .modify cause p) (sealPages p) with
    modifyMm (splitStack q)
    mprotectPages A cause q prot
    return least + (← choose (.upTo (found - least))))
    spareVdso p
    when (has prot PROT_GROWSUP) (failAmong EINVAL [ENOMEM])
    | .granted _ _ => pure ()
    | .refused _ error => do
  !x.allPages p (·.all fun m => m.frame != frame || !test m) && !x.shared.get frame
  demand (!has prot PROT_EXEC || !p.toList.any old.mayStillRun)
  demand (found == p.stop || (x.pages.get found).isSome)
  drain
  drain
  else
  failIf (flags != 0#64) EINVAL
  failIf (misaligned a || (has prot PROT_GROWSDOWN && has prot PROT_GROWSUP)) EINVAL
  if has prot PROT_WRITE then makeWritable p (setProt p prot) else modifyMm (setProt p prot)
  if p.stop ≤ᵇ x.stack.seam then
  inAnyOrder (fun j => request (.flushCode (drops j))) threads threads.length
  let alike := fun q => (x.pages.get q).isNone || (x.isStack q
  let closed := old.backsPrivatePage p (·.writable && !has prot PROT_WRITE)
  let drops := fun j (x : State) thread frame => thread == j
  let first ← (if found <ᵇ x.stack.seam then pure x.stack.low else do
  let found := p.find (!x.surelyUnmapped ·)
  let least := x.stackPartFrom found
  let old ← getModifyMm (restrictProt p prot)
  let q := PageRange.span first p.stop
  let rights := prot &&& ~~~(PROT_SEM ||| PROT_GROWSDOWN ||| PROT_GROWSUP)
  let threads := (← get).spaceThreads
  let x ← getMm
  match ← allocateAt A (fun _ => .modify cause p) fun x => x with
  onPages a size fun p => do
  page + 1 - ((List.range (page + 1 - x.stack.low)).takeWhile fun k => alike (page - k)).length
  spareVdso p
  when (!x.isStack found) (failAmong EINVAL [ENOMEM])
  when (first == x.stack.low) (modifyMm fun y => setProt (.span y.stack.low first) prot y)
  when (found == p.stop) (failAmong ENOMEM [EINVAL])
  when (has prot PROT_WRITE) (makeWritable p fun x => x)
  when (size != 0#64) do
  { markImmovable p x with sealed := p.cover (fun _ => true) x.sealed }
  | .granted _ _ => changeProtection p prot
  | .refused x error => do
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! `mprotect` and `mseal`. -/
/-- `PROT_GROWSDOWN` starts where the first mapping in `p` starts, which must be stack. A failure
/-- `PROT_SEM` is ignored, and no mapping grows up. -/
/-- A failure has changed the pages before some page, the first hole or seal at the latest. -/
/-- A refusal has sealed the pages before some page. -/
/-- Rights are withdrawn first. One by one, threads drop the code from pages that end up not
/-- The frame is private, and behind a page of `p` that passes the test. -/
/-- The lowest page that may be in one mapping with this page of the stack. -/
@[expose] public section
def changeProtection (p : PageRange) (prot : U64) : M Unit := do
def MmState.backsPrivatePage (x : MmState) (p : PageRange) (test : UserPage → Bool) (frame : Nat) :
def MmState.stackPartFrom (x : MmState) (page : Nat) : Nat :=
def mprotect (a size prot : U64) : M Unit := do
def mprotectPages (p : PageRange) (prot : U64) : M Unit := do
def mprotectStack (p : PageRange) (prot : U64) : M Unit := do
def mseal (a size flags : U64) : M Unit := do
def sealPages (p : PageRange) (x : MmState) : MmState :=
end X86.User.Linux
executable, or private and no longer writable. A file may be mapped meanwhile. -/
module
namespace X86.User.Linux
public import X86User.Linux.Mm.Touch
variable (A : Allocator) (cause : SyscallArgs)
within one mapping changes nothing. What the stack gains meanwhile changes too. -/
