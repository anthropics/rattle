








    (la : Nat) (bytes : List Byte) : Prop where
    Contents :=
    la = la'
    ∃ a, space.lookup kind (la + k) = some a ∧ m.get a = b ∧ f.allows kind a
  (List.range' la size).filterMap (space.lookup kind)
  byte : ∀ k b, bytes[k]? = some b →
  m.write ((space.loc .write la bytes.length).zip bytes)
  match kind with
  | .execute => f.code a
  | .read => f.stable a
  | .shadowRead | .shadowWrite => False
  | .write => f.stable a ∧ f.writable a
  ∀ kind kind' la la' a, space.lookup kind la = some a → space.lookup kind' la' = some a →
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Memory by linear address. -/
/-- Memory after a store at `la`, if all its bytes are writable. -/
/-- No byte has two linear addresses. -/
/-- The bytes from `la` on are these, and the thread may use them for `kind`. -/
@[expose] public section
def AddressSpace.Apart (space : AddressSpace) : Prop :=
def AddressSpace.loc (space : AddressSpace) (kind : AccessKind) (la size : Nat) : Loc :=
def AddressSpace.store (space : AddressSpace) (m : Contents) (la : Nat) (bytes : List Byte) :
def Footprint.allows (f : Footprint) (kind : AccessKind) (a : PAddr) : Prop :=
end X86.User
module
namespace X86.User
public import X86Demo.ProofInfra.Wp
structure PointsTo (space : AddressSpace) (f : Footprint) (m : Contents) (kind : AccessKind)
