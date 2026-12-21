





























      && areEvents (bytes.drop (16 + size)) left)
      [fun result => excused result || !barred.contains (errnoOf result)] else [])
      || (!refused.any (·.2) && isErrno result)]
      || a.outputs.all fun y => areEvents (y.take a.result.toNat) y.length]
    ![EINTR, ERESTARTNOINTR, ERESTARTNOHAND, ERESTART_RESTARTBLOCK].contains (errnoOf a.result)
    (Answered.members (input k)).all fun n => (word arg).toNat ≤ᵇ n || x.goodFd n .entry
    (excused : U64 → Bool) : List (U64 → Bool) :=
    ++ (c.success x word).toList.map fun fits result => isErrno result || fits result.toNat
    [fun result => refused.any (negErrno ·.1 == result) || excused result
    [restarts, fun a => kind != some .inotify || !apart || isErrno a.result
    bytes.isEmpty || (name.length == size && size % 16 == 0 && name.getLast?.all (· == 0#8)
    else (needs.refusal (x.fdInfo (word k).toNat)).map (·, early)
    else if x.notFound (word k).toNat needs.takesPath then some (EBADF, early)
    if needs == .start && (word k == AT_FDCWD || (input (k + 1)).head? == some slash) then none
    let name := (bytes.drop 16).take size
    let size := (u64At bytes 12).field 0 32
    List (SyscallReply → Bool) :=
    M SyscallReply :=
    Param → Option (Errno × Bool)
  else (if good && c.namesAllFds x word then
  else c.interpret (onReply fun a y => admitIf (·.all fun fits => fits a) (promises y) y)
  else if [.read, .readv, .pread64, .preadv, .preadv2].contains c.call then
  else if [.write, .writev].contains c.call then [restarts] else []
  else if c.fds.closesOne then if good then [(!isErrno ·)] else []
  if !refused.isEmpty then
  if (promises x).isEmpty then c
  if f.access.all [access, O_RDWR].contains then none else some EBADF
  if has flags (Bits.ofNat 64 O_PATH) then O_PATH else flags.field 0 2
  if kind.all [.named, .socket, .memfd].contains then []
  let barred := EBADF :: c.params.filterMap Param.kindError
  let f := x.fdInfo (word 0).toNat
  let good := c.params.zipIdx.all fun y => y.1.goodFd x word input y.2
  let input := fun arg => inputs.getD arg []
  let kind := (x.fdInfo n).kind
  let refused := c.params.zipIdx.filterMap fun y => y.1.fdRefusal x word input y.2
  let restarts := fun (a : SyscallReply) =>
  let word := fun arg => words.getD arg 0#64
  match c.fds with
  match c.fds with
  { file.info word (x.fdInfo (word 0).toNat) place with cloexec := some (mark.value word) }
  | .closes first last => first == last
  | .copy => original
  | .descriptor (.ofKind kind) true => some kind.missing
  | .descriptor needs _ => needs == .entry
  | .descriptor needs _ => x.goodFd (word k).toNat needs
  | .descriptor needs early =>
  | .entry => x.fdState n == .live
  | .entry | .start | .any => true
  | .entry | .start | .any | .file => none
  | .epoll | .pidfd => some fun _ => false
  | .eventfd => some (· == 8)
  | .eventfd => some (· == 8)
  | .fdSet arg =>
  | .getsAccess => f.access.map fun access result => accessOf (Bits.ofNat 64 result) == access
  | .getsMark => f.cloexec.map fun set result => result == if set then 1 else 0
  | .ifFlag arg mask => has (word arg) (Bits.ofNat 64 mask)
  | .inotify => some fun result => result != 0 && result % 16 == 0
  | .made kind access => ⟨some kind, some access, none⟩
  | .named | .socket | .memfd => none
  | .no => false
  | .ofKind kind => if f.kind.all (· == kind) then none else some kind.missing
  | .opened arg => ⟨some .named, some (accessOf (word arg)), none⟩
  | .other | .taken => .unknown
  | .pipe => some fun result => if size ≤ᵇ PIPE_BUF then result == size else result != 0
  | .pipeEnds => ⟨some .pipe, some (if place == 0 then O_RDONLY else O_WRONLY), none⟩
  | .readable => f.lacks O_RDONLY
  | .reads => f.kind.bind (·.reads (word 2).toNat)
  | .replaces arg _ => x.fdLimit.any ((word arg).toNat <ᵇ min NR_OPEN_DEFAULT ·)
  | .seekable => if f.kind.any [.pipe, .socket].contains then some ESPIPE else none
  | .signalfd => some fun result => result != 0 && result % 128 == 0
  | .succ left =>
  | .timerfd => some fun result => 8 ≤ᵇ size && [0, 8].contains result
  | .uses => true
  | .writable => f.lacks O_WRONLY
  | .writes => f.kind.bind (·.writes (word 2).toNat)
  | .yes => true
  | .zero => bytes.isEmpty
  | _ => (x.fdInfo n).kind.any (· != .named)
  | _ => c.params.any Param.isEntry
  | _ => false
  | _ => false
  | _ => false
  | _ => none
  | _ => none
  | _ => none
  | _ => none
  | _ => some fun _ => false
  | _ => true
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## Descriptors that are good -/
/-! ## Descriptors that are refused -/
/-! ## New descriptors -/
/-! What the table of descriptors promises of a reply. A file opened by name may be served by code
/-- `SA_RESTART` works on known kinds but `named`, `socket` and `memfd`. `inotify` gives whole
/-- At most `left` events. Each has 16 bytes, which end in the length of a name that follows. -/
/-- Tests of the result. `excused` are the errors for other arguments. -/
/-- The call gives `EBADF` and `kindError` only for the arguments of its row. -/
/-- The error for argument `k`, and whether it is early. -/
/-- The lookup succeeds, and no code of a file system or driver runs. -/
/-- The reply keeps the promises, if there are any as the call starts in `x`. -/
/-- The results of `read` with room of this size, other than errors. -/
/-- What the first argument stands for decides a result that is no error. -/
@[expose] public section
def accessOf (flags : U64) : Nat :=
def areEvents (bytes : List Byte) : (left : Nat) → Bool
def FdInfo.lacks (f : FdInfo) (access : Nat) : Option Errno :=
def FdNeed.refusal (f : FdInfo) : FdNeed → Option Errno
def FdNeed.takesPath : FdNeed → Bool
def FdUse.closesOne : FdUse → Bool
def FileKind.missing (kind : FileKind) : Errno := if kind == .socket then ENOTSOCK else EINVAL
def FileKind.reads (size : Nat) : FileKind → Option (Nat → Bool)
def FileKind.writes (size : Nat) : FileKind → Option (Nat → Bool)
def keepingPromises (promises : State → List (SyscallReply → Bool)) (c : M SyscallReply) :
def Mark.value (word : Nat → U64) : Mark → Bool
def newFd (word : Nat → U64) (file : NewFile) (mark : Mark) (x : State) (place : Nat) : FdInfo :=
def NewFile.info (word : Nat → U64) (original : FdInfo) (place : Nat) : NewFile → FdInfo
def Param.fdRefusal (word : Nat → U64) (input : Nat → List Byte) (k : Nat) :
def Param.goodFd (word : Nat → U64) (input : Nat → List Byte) (k : Nat) : Param → Bool
def Param.isEntry : Param → Bool
def Param.kindError : Param → Option Errno
def Signature.fdPromises (c : Signature) (words : List U64) (inputs : List (List Byte))
def Signature.namesAllFds (word : Nat → U64) (c : Signature) : Bool :=
def Signature.success (word : Nat → U64) (c : Signature) : Option (Nat → Bool) :=
def Signature.transferPromises (c : Signature) (n : Nat) (apart : Bool) :
def State.goodFd (n : Nat) : FdNeed → Bool
end X86.User.Linux
events to a buffer that is `apart`. -/
module
namespace X86.User.Linux
public import X86User.Linux.External.Replies
public import X86User.Linux.External.Signature
that gives any error, so most promises are about files that Linux makes itself. The state has
the table that held all through the call (`State.since`). -/
variable (x : State)
