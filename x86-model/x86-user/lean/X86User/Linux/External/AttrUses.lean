



























      (setAttr i a (old.or (shown.filter fun v => a.lasts x.boot.settings v)) x)
    (if c.given 1 then id else c.either (fileId k) id)
    (output : SyscallReply → Nat → Option AttrValue) (c : M SyscallReply) : M SyscallReply :=
    :: onlyIf (c.given 0) [sets (fileId k) (c.either (fileId k) (some [c.arg 0]))]
    admitIf (fun u => u.all fun v => old.all (· == v)) shown
    applyAll i (if isErrno a.result then [] else seen.uses call) y)
    else c.old (savedId k)
    else if c.given 1 && (c.old (realId k)).isNone then c.either (savedId k) id
    if c.given 0 || c.foreign k [realId] 1 then id
    let old := x.attr i a
    let seen := { asked with result := some [a.result.toNat], output := output a, old := y.attr i }
   sets (fileId k) file]
  [gets (realId k) (c.output 0), gets (effectiveId k) (c.output 1), gets (savedId k) (c.output 2)]
  [sets (realId k) real, sets (effectiveId k) effective, sets (savedId k) saved,
  arg : Nat → Nat
  c.given arg && held.all fun a => (c.old (a k)).any (· != [c.arg arg])
  c.interpret (onReply fun a y =>
  gets (fileId k) c.result
  if c.given arg then some [c.arg arg] else c.old a
  let id := c.givenOr 1 (effectiveId k)
  let id := c.givenOr 1 (effectiveId k)
  let id := some [c.arg 0]
  let other := fun a => if c.foreign k [realId, savedId] 0 then id else c.either a id
  let saved :=
  new.filter fun _ => new == c.old a
  old : Attr → Option AttrValue
  onlyIf (kinds &&& CLONE_NEWUSER.toNat != 0) (creds.map forgets)
  output : (arg : Nat) → Option AttrValue
  result : Option AttrValue
  setIds k (c.givenOr 0 (realId k)) id (c.givenOr 2 (savedId k))
  setIds k (c.givenOr 0 (realId k)) id saved id
  setIds k (other (realId k)) id (other (savedId k)) id
  updateTask i fun t => { t with attrs := v.toList.map (fun w => (a, w)) ++ t.attrs.without [a] }
  | .getegid => [gets (effectiveId .group) c.result]
  | .geteuid => [gets (effectiveId .user) c.result]
  | .getgid => [gets (realId .group) c.result]
  | .getgroups => [gets groupCount c.result]
  | .getresgid => c.getResId .group
  | .getresuid => c.getResId .user
  | .gets a shown =>
  | .getuid => [gets (realId .user) c.result]
  | .setfsgid => c.setFsId .group
  | .setfsuid => c.setFsId .user
  | .setgid => c.setId .group
  | .setgroups => [setsTo groupCount (c.arg 0)]
  | .setns => newUserNs (if c.arg 1 == 0 then CLONE_NEWUSER.toNat else c.arg 1)
  | .setregid => c.setReId .group
  | .setresgid => c.setResId .group
  | .setresuid => c.setResId .user
  | .setreuid => c.setReId .user
  | .sets a new => some (setAttr i a new x)
  | .setuid => c.setId .user
  | .unshare => newUserNs (c.arg 0)
  | [], x => some x
  | _ => []
  | first :: rest, x => (first.apply i x).bind (applyAll i rest)
  | gets (a : Attr) (shown : Option AttrValue)
  | sets (a : Attr) (new : Option AttrValue)
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! What world calls show and change of the attributes in `Linux/Attr`. -/
/-- `asked` knows only the arguments. -/
/-- A call, its reply and the values before it. -/
/-- A privileged caller sets all four. -/
/-- It may change nothing. -/
/-- The argument is a number that the caller has in none of these. -/
/-- The argument is not -1. -/
/-- The call leaves the new value or the old, so they must agree to be known. -/
/-- What a call that succeeds does. A value of `none` is not known. -/
/-- Which attributes may change depends only on the arguments. -/
@[expose] public section
def applyAll (i : Nat) : List AttrUse → State → Option State
def AttrUse.apply (i : Nat) (x : State) : AttrUse → Option State
def either (a : Attr) (new : Option AttrValue) : Option AttrValue :=
def foreign (k : IdKind) (held : List (IdKind → Attr)) (arg : Nat) : Bool :=
def forgets (a : Attr) : AttrUse := sets a none
def getResId (k : IdKind) : List AttrUse :=
def given (arg : Nat) : Bool := c.arg arg != 0xFFFFFFFF
def givenOr (arg : Nat) (a : Attr) : Option AttrValue :=
def newUserNs (kinds : Nat) : List AttrUse :=
def onlyIf (b : Bool) (uses : List AttrUse) : List AttrUse := if b then uses else []
def setAttr (i : Nat) (a : Attr) (v : Option AttrValue) : State → State :=
def setFsId (k : IdKind) : List AttrUse :=
def setId (k : IdKind) : List AttrUse :=
def setIds (k : IdKind) (real effective saved file : Option AttrValue) : List AttrUse :=
def setReId (k : IdKind) : List AttrUse :=
def setResId (k : IdKind) : List AttrUse :=
def setsTo (a : Attr) (n : Nat) : AttrUse := sets a (some [n])
def State.attr (x : State) (i : Nat) (a : Attr) : Option AttrValue := (x.task i).attrs.lookup a
def uses : Sysno → List AttrUse
def usingAttrs (i : Nat) (call : Sysno) (asked : CallView)
end CallView
end X86.User.Linux
inductive AttrUse
module
namespace CallView
namespace X86.User.Linux
open Attr AttrUse
public import X86User.Linux.Descriptors
structure CallView where
variable (c : CallView)
