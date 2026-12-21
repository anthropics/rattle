-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Abi.ElfNumbers
public import X86User.Linux.Settings

/-! Attributes of a thread that only it can change, such as its user. The model knows a value
once a call has set or shown it. -/

@[expose] public section
namespace X86.User.Linux

inductive IdKind
  | user | group
  deriving DecidableEq

inductive Attr
  | realId (kind : IdKind)
  | effectiveId (kind : IdKind)
  | savedId (kind : IdKind)
  | fileId (kind : IdKind)
  | groupCount
  deriving DecidableEq

/-- A number, or the 32-bit words of a buffer. -/
abbrev AttrValue := List Nat

/-- The known values. The first entry counts. -/
abbrev Attrs := List (Attr × AttrValue)

namespace Attr

/-- What a new user namespace changes. -/
def creds : List Attr :=
  [IdKind.user, .group].flatMap fun k => [realId k, effectiveId k, savedId k, fileId k]

def overflow (c : Settings) : IdKind → Nat
