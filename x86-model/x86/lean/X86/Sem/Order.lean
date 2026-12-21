-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Sem.Sem

/-! Accesses of one instruction that may come in any order, while their faults come in turn. -/

@[expose] public section
namespace X86
variable {α β : Type}

/-- Bytes loaded early, newest first: `none` until memory that is not plain user memory is met. -/
abbrev Early := Option (List Bytes)

def Early.after (x : Early) : (q : Req) → q.Ans → Early
  | .translate _ acc, .ok _ => if acc.isUser && !acc.isShadow then x else some (x.getD [])
  | .load loc, v => x.map (loc.place v :: ·)
  | _, _ => x

/-- Make any number of a tree's requests, noting the loads, and resume with the rest. -/
def Prog.advance (x : Early) : Prog β → (Early → Prog β → Prog α) → Prog α
  | .ask q k, resume => anyBool.bind fun
    | false => resume x (.ask q k)
    | true => .ask q fun a => advance (x.after q a) (k a) resume
  | t, resume => resume x t

/-- `ahead` may advance before each load, which takes the newest early bytes at its place if they
cover it. A store, lock or drain ends this. -/
def Prog.reusing (x : Early) (ahead : Prog β) : Prog α → Prog α
  | .ask (.load loc) k => ahead.advance x fun y rest =>
    match (y.bind (·.find? (overlap loc ·.loc))).filter (loc.all ·.loc.contains) with
    | some b => reusing y rest (k (Bits.ofBytes _ (loc.map (byteAfter · 0#8 b))))
    | none => .ask (.load loc) fun v => reusing (y.map (·.filter (!overlap loc ·.loc))) rest (k v)
  | .ask (.rmw .implicit loc f) k => .ask (.rmw .implicit loc f) fun v =>
    reusing (x.map (·.filter (!overlap loc ·.loc))) ahead (k v)
  | .ask (.rmw .lock loc f) k => .ask (.rmw .lock loc f) k
  | .ask (.store kind bytes) k => .ask (.store kind bytes) k
  | .ask (.fence .drain) k => .ask (.fence .drain) k
  | .ask q k => .ask q fun a => reusing x ahead (k a)
  | t => t

namespace Sem

def reusing (ahead m : Sem Unit) : Sem Unit := fun c r => Prog.reusing none (ahead c r) (m c r)

/-- Each of `reads`, whose addresses are known already, may be begun once before any load of `m`,
also if `m` never needs it. In a VMX guest such a read could exit, so none is made. -/
def readingAhead (reads : List (Sem Unit)) (m : Sem Unit) : Sem Unit := do
  if ← showsIf .loadsReorder (reads.length != 0 && !(← regs).virt.inVmxGuest) then
