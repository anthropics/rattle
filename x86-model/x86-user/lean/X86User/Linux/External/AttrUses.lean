-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.Descriptors

/-! What world calls show and change of the attributes in `Linux/Attr`. -/

@[expose] public section
namespace X86.User.Linux

/-- What a call that succeeds does. A value of `none` is not known. -/
inductive AttrUse
  | gets (a : Attr) (shown : Option AttrValue)
  | sets (a : Attr) (new : Option AttrValue)

/-- A call, its reply and the values before it. -/
structure CallView where
  arg : Nat → Nat
  result : Option AttrValue
  output : (arg : Nat) → Option AttrValue
  old : Attr → Option AttrValue

namespace CallView
open Attr AttrUse
variable (c : CallView)

def forgets (a : Attr) : AttrUse := sets a none

def setsTo (a : Attr) (n : Nat) : AttrUse := sets a (some [n])

def onlyIf (b : Bool) (uses : List AttrUse) : List AttrUse := if b then uses else []

/-- The argument is not -1. -/
def given (arg : Nat) : Bool := c.arg arg != 0xFFFFFFFF

def givenOr (arg : Nat) (a : Attr) : Option AttrValue :=
  if c.given arg then some [c.arg arg] else c.old a

/-- The call leaves the new value or the old, so they must agree to be known. -/
def either (a : Attr) (new : Option AttrValue) : Option AttrValue :=
  new.filter fun _ => new == c.old a

/-- The argument is a number that the caller has in none of these. -/
def foreign (k : IdKind) (held : List (IdKind → Attr)) (arg : Nat) : Bool :=
  c.given arg && held.all fun a => (c.old (a k)).any (· != [c.arg arg])

def setIds (k : IdKind) (real effective saved file : Option AttrValue) : List AttrUse :=
  [sets (realId k) real, sets (effectiveId k) effective, sets (savedId k) saved,
   sets (fileId k) file]

/-- A privileged caller sets all four. -/
def setId (k : IdKind) : List AttrUse :=
  let id := some [c.arg 0]
  let other := fun a => if c.foreign k [realId, savedId] 0 then id else c.either a id
  setIds k (other (realId k)) id (other (savedId k)) id

def setReId (k : IdKind) : List AttrUse :=
  let id := c.givenOr 1 (effectiveId k)
  let saved :=
    if c.given 0 || c.foreign k [realId] 1 then id
    else if c.given 1 && (c.old (realId k)).isNone then c.either (savedId k) id
    else c.old (savedId k)
  setIds k (c.givenOr 0 (realId k)) id saved id

