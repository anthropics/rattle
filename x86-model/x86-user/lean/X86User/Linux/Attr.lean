




















    fun y => (auxv.lookup y.2).map fun id => (y.1, [id.field 0 32])
   (.fileId .user, AT_EUID), (.realId .group, AT_GID), (.effectiveId .group, AT_EGID),
   (.savedId .group, AT_EGID), (.fileId .group, AT_EGID)].filterMap
  (inAuxv auxv).filter fun y => y.1.lasts c y.2
  [(Attr.realId .user, AT_UID), (.effectiveId .user, AT_EUID), (.savedId .user, AT_EUID),
  [IdKind.user, .group].flatMap fun k => [realId k, effectiveId k, savedId k, fileId k]
  deriving DecidableEq
  deriving DecidableEq
  | .group => c.overflowGid
  | .user => c.overflowUid
  | _ => true
  | _ => true
  | effectiveId (kind : IdKind)
  | effectiveId _ | savedId _ | fileId _ => false
  | fileId (kind : IdKind)
  | groupCount
  | realId (kind : IdKind)
  | realId k | effectiveId k | savedId k | fileId k => v != [overflow c k]
  | savedId (kind : IdKind)
  | user | group
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Attributes of a thread that only it can change, such as its user. The model knows a value
/-- A number, or the 32-bit words of a buffer. -/
/-- For the thread of a new program. -/
/-- The known values. The first entry counts. -/
/-- The program may change identity. -/
/-- What a new user namespace changes. -/
/-- Whether a shown value stays. An identity may get a number in its namespace later. -/
@[expose] public section
abbrev Attrs := List (Attr × AttrValue)
abbrev AttrValue := List Nat
def afterExec (t : Attrs) : Attrs := t.filter (·.1.keptByExec)
def agree (t u : Attrs) : Bool := t.all fun y => (u.lookup y.1).all (· == y.2)
def atStart (c : Settings) (auxv : List (U64 × U64)) : Attrs :=
def creds : List Attr :=
def inAuxv (auxv : List (U64 × U64)) : Attrs :=
def keptByExec : Attr → Bool
def lasts (c : Settings) (v : AttrValue) : Attr → Bool
def over (new t : Attrs) : Attrs := new ++ without (new.map (·.1)) t
def overflow (c : Settings) : IdKind → Nat
def without (gone : List Attr) (t : Attrs) : Attrs := t.filter (!gone.contains ·.1)
end Attr
end Attrs
end X86.User.Linux
inductive Attr
inductive IdKind
module
namespace Attr
namespace Attrs
namespace X86.User.Linux
once a call has set or shown it. -/
public import X86User.Abi.ElfNumbers
public import X86User.Linux.Settings
