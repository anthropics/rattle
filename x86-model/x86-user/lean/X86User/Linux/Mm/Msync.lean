






      || (has flags MS_ASYNC && has flags MS_SYNC) then error == EINVAL
    || (error == EBUSY && has flags MS_INVALIDATE)
    || (error == ENOMEM && p.find (fun k => (x.pages.get k).isNone) != p.stop)
  (x.clip p).count != p.count || p.find x.surelyFree != p.stop
  else (has flags MS_SYNC && x.files.any fun v => v.shared && !v.pages.disjoint p)
  else if error == 0 then !x.hasHole p
  else if has flags MS_SYNC && !x.singleThreaded then true
  else if p.wraps then error == ENOMEM
  if misaligned a || !hasFlags flags 0#64 (MS_ASYNC ||| MS_INVALIDATE ||| MS_SYNC)
  let error := errnoOf result
  let p := PageRange.rounded a size
  let x ← get
  world.interpret (onReply fun a y => admitIf (fun r => fits x r || fits y r) a.result y)
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! `msync`, which the world answers within what the pages allow. -/
/-- The result must fit the state as the call starts or as the reply comes. -/
/-- Writing shared files may fail, and other threads may change mappings meanwhile. Otherwise only
@[expose] public section
bad arguments, `MS_INVALIDATE` (EBUSY) or a hole (ENOMEM) make the call fail. -/
def narrowed (fits : State → U64 → Bool) (world : M U64) : M U64 := do
def State.hasHole (x : State) (p : PageRange) : Bool :=
def State.msyncFits (x : State) (a size flags result : U64) : Bool :=
end X86.User.Linux
module
namespace X86.User.Linux
public import X86User.Linux.Descriptors
public import X86User.Linux.Mm.Pages
