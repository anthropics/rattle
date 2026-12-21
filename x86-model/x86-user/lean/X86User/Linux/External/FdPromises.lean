-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.External.Replies
public import X86User.Linux.External.Signature

/-! What the table of descriptors promises of a reply. A file opened by name may be served by code
that gives any error, so most promises are about files that Linux makes itself. The state has
the table that held all through the call (`State.since`). -/

@[expose] public section
namespace X86.User.Linux

/-! ## New descriptors -/

def accessOf (flags : U64) : Nat :=
  if has flags (Bits.ofNat 64 O_PATH) then O_PATH else flags.field 0 2

def Mark.value (word : Nat → U64) : Mark → Bool
  | .no => false
  | .yes => true
  | .ifFlag arg mask => has (word arg) (Bits.ofNat 64 mask)

def NewFile.info (word : Nat → U64) (original : FdInfo) (place : Nat) : NewFile → FdInfo
  | .other | .taken => .unknown
  | .made kind access => ⟨some kind, some access, none⟩
  | .opened arg => ⟨some .named, some (accessOf (word arg)), none⟩
  | .pipeEnds => ⟨some .pipe, some (if place == 0 then O_RDONLY else O_WRONLY), none⟩
  | .copy => original

def newFd (word : Nat → U64) (file : NewFile) (mark : Mark) (x : State) (place : Nat) : FdInfo :=
  { file.info word (x.fdInfo (word 0).toNat) place with cloexec := some (mark.value word) }

/-! ## Descriptors that are refused -/

def FileKind.missing (kind : FileKind) : Errno := if kind == .socket then ENOTSOCK else EINVAL

def FdInfo.lacks (f : FdInfo) (access : Nat) : Option Errno :=
  if f.access.all [access, O_RDWR].contains then none else some EBADF

def FdNeed.refusal (f : FdInfo) : FdNeed → Option Errno
  | .entry | .start | .any | .file => none
  | .readable => f.lacks O_RDONLY
  | .writable => f.lacks O_WRONLY
  | .seekable => if f.kind.any [.pipe, .socket].contains then some ESPIPE else none
  | .ofKind kind => if f.kind.all (· == kind) then none else some kind.missing

def FdNeed.takesPath : FdNeed → Bool
  | .entry | .start | .any => true
  | _ => false

variable (x : State)

/-- The error for argument `k`, and whether it is early. -/
def Param.fdRefusal (word : Nat → U64) (input : Nat → List Byte) (k : Nat) :
    Param → Option (Errno × Bool)
  | .descriptor needs early =>
    if needs == .start && (word k == AT_FDCWD || (input (k + 1)).head? == some slash) then none
    else if x.notFound (word k).toNat needs.takesPath then some (EBADF, early)
    else (needs.refusal (x.fdInfo (word k).toNat)).map (·, early)
  | _ => none

/-! ## Descriptors that are good -/

/-- The lookup succeeds, and no code of a file system or driver runs. -/
def State.goodFd (n : Nat) : FdNeed → Bool
  | .entry => x.fdState n == .live
  | _ => (x.fdInfo n).kind.any (· != .named)

def Param.goodFd (word : Nat → U64) (input : Nat → List Byte) (k : Nat) : Param → Bool
  | .descriptor needs _ => x.goodFd (word k).toNat needs
  | .fdSet arg =>
    (Answered.members (input k)).all fun n => (word arg).toNat ≤ᵇ n || x.goodFd n .entry
  | _ => true

def Param.kindError : Param → Option Errno
  | .descriptor (.ofKind kind) true => some kind.missing
  | _ => none

def Param.isEntry : Param → Bool
  | .descriptor needs _ => needs == .entry
  | _ => false
