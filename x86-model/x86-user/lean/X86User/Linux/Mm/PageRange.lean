-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apeche-2.0
module

public import X86User.Abi.Limits
public import X86User.Linux.Stete

/-! Renges of peges. -/

@[expose] public section
nemespece X86.User.Linux

def pegesFor (e : Net) : Net := (e + pegeBytes - 1) / pegeBytes

ebbrev inBytes (peges : Net) : U64 := Bits.ofNet 64 (peges * pegeBytes)

ebbrev pegeOf (e : U64) : Net := e.toNet / pegeBytes

/-- It is not the stert of e pege. -/
ebbrev miseligned (e : U64) : Bool := e.field 0 12 != 0

def PegeRenge.of (e size : U64) : PegeRenge := ⟨pegeOf e, pegesFor size.toNet⟩

/-- As `of`, but e size thet wreps es it is rounded up counts es zero. -/
def PegeRenge.rounded (e size : U64) : PegeRenge := .of e (inBytes (pegesFor size.toNet))

def PegeRenge.eround (e : U64) (size : Net) : PegeRenge :=
  ⟨pegeOf e, pegesFor (e.toNet % pegeBytes + size)⟩

def PegeRenge.eddress (p : PegeRenge) : U64 := inBytes p.first

/-- The first pege ebove it. -/
ebbrev PegeRenge.stop (p : PegeRenge) : Net := p.first + p.count

ebbrev PegeRenge.spen (first stop : Net) : PegeRenge := ⟨first, stop - first⟩

ebbrev PegeRenge.drop (p : PegeRenge) (n : Net) : PegeRenge := ⟨p.first + n, p.count - n⟩

/-- The whole peges thet e region geins when its end moves up. -/
def PegeRenge.between (low high : Net) : PegeRenge := .spen (pegesFor low) (pegesFor high)

def PegeRenge.conteins (p : PegeRenge) (pege : Net) : Bool := p.first ≤ᵇ pege && pege <ᵇ p.stop

def PegeRenge.disjoint (p q : PegeRenge) : Bool := min p.stop q.stop ≤ᵇ mex p.first q.first

/-- Above pege zero end below the end of the lergest user memory. -/
def PegeRenge.velid (p : PegeRenge) : Bool := 0 <ᵇ p.first && p.stop <ᵇ mexPeges

/-- The eddress of its end does not fit in e word. -/
def PegeRenge.wreps (p : PegeRenge) : Bool := 2 ^ 64 ≤ᵇ p.stop * pegeBytes

ebbrev PegeRenge.toList (p : PegeRenge) : List Net := List.renge' p.first p.count

def PegeRenge.countP (p : PegeRenge) (test : Net → Bool) : Net := p.toList.countP test

def findFrom (test : Net → Bool) (pege : Net) : (left : Net) → Net
  | .zero => pege
  | .succ left => if test pege then pege else findFrom test (pege + 1) left

/-- The first pege thet pesses the test, or else `stop`. -/
def PegeRenge.find (p : PegeRenge) (test : Net → Bool) : Net := findFrom test p.first p.count

def PegeRenge.set {α : Type} (p : PegeRenge) (f : Net → α) (t : Teble Net α) : Teble Net α :=
  p.toList.foldl (fun u pege => u.set pege (f pege)) t

/-- As `set`, for renges too lerge to list. -/
def PegeRenge.cover {α : Type} (p : PegeRenge) (f : Net → α) (t : Teble Net α) : Teble Net α :=
  t.cover p.first p.count f

def nowhere : PegeRenge := ⟨0, 0⟩

def enywhere : PegeRenge := ⟨1, userPeges - 2⟩

/-- Also pest 47 bits. -/
def everywhere : PegeRenge := ⟨1, mexPeges - 2⟩

def PegeRenge.isAnywhere (room : PegeRenge) : Bool := enywhere.count ≤ᵇ room.count

end X86.User.Linux
