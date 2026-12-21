







































  (locking call result params).raising [sigxfsz]
  (lockingAlone call .small params).onFds (.returns none new mark)
  /-- A `long` or an address, and the row covers only zero. -/
  /-- A `long`, and the result is at most this. -/
  /-- A file would pass its limit. -/
  /-- A number in the low 32 bits. -/
  /-- A signal ends the call with these errors only. In other rows a driver, file system
  /-- An `int` that must be open, for such a file. If `early`, Linux tests that first. -/
  /-- An `int`, and the row covers only this value. -/
  /-- An `int`, and the row covers only values with no bits but these. -/
  /-- An argument has the flags of `open`. -/
  /-- As `always` if it sends its signal. It may succeed without sending. -/
  /-- As `always`, also when the caller is the only thread (see `drainThenSend`). -/
  /-- As `always`, unless the signal in argument 1 is zero. -/
  /-- As `keeps`, and it looks up no descriptors but its arguments. -/
  /-- As `outCounted` for bytes, but more may be written, as by a packet that proves to be bad. -/
  /-- As `outCounted` for bytes, which have this shape unless some are in a shared mapping. -/
  /-- As `outCounted`, but if there is no room at all, the result is the number needed. -/
  /-- As `outIovec`, but the result says nothing of what is written. -/
  /-- As `outStruct`, and the bytes pass the check. -/
  /-- As `outStruct`, but perhaps written before the call fails. -/
  /-- As `outStruct`: strings of one size that end in zero. -/
  /-- As `prompt`, and the world is not asked to cut it short. -/
  /-- As `reads`, with several buffers. -/
  /-- As `small`, and no less than an argument. -/
  /-- As many (address, length) pairs (`iovec`) as an argument says, naming bytes to send. -/
  /-- As many bits as an argument says, in whole 64-bit words. They may be cleared. Null
  /-- As many bytes as an argument says. The result is at most their number. -/
  /-- As many items as an argument says. -/
  /-- As many items as an argument says. The last two of their eight bytes are the output, written
  /-- Below 2 ^ 31, such as a descriptor. -/
  /-- Below 2 ^ 32. -/
  /-- Entries of a directory, end to end. Each has its length at byte 16, a multiple of 8, and a
  /-- If an argument, or the first word that it points to, has this flag. -/
  /-- It has a position, unlike pipes and sockets. -/
  /-- It moves bytes with one buffer. -/
  /-- Linux may have no use for it. -/
  /-- Linux may refuse it with EINVAL unless the check passes. -/
  /-- New ones come in the control data at an argument. Its length is written two further on. -/
  /-- No bits but these. -/
  /-- No one is there to receive. -/
  /-- Nothing if it is `AT_FDCWD` or the string after it starts with a slash. -/
  /-- Null stands for no buffer. -/
  /-- One bit fewer than an argument says, in whole 64-bit words. -/
  /-- One that some process has. -/
  /-- Only read. -/
  /-- Only the arguments limit it. -/
  /-- Only what Linux keeps for every descriptor. -/
  /-- Perhaps written in part, and not read. -/
  /-- Perhaps written in part, as many bytes as an argument says. -/
  /-- Perhaps written in part. An argument points to the number of bytes, an `int`. -/
  /-- Read up to the first zero byte, and no further than 15 bytes. -/
  /-- Read up to the first zero byte, and no further than `PATH_MAX`. -/
  /-- Read, and perhaps written in part. -/
  /-- Read, as many bytes as an argument says. -/
  /-- Room for as many items as an argument says. The result is the number written. -/
  /-- Such pairs, naming room elsewhere filled in order, as for `outReceived`. -/
  /-- That of argument 0. -/
  /-- The argument becomes a copy of argument 0, in place of any other with the number. -/
  /-- The buffer of an argument gets new ones. -/
  /-- The buffer of an argument gets the limit on new ones. -/
  /-- The call does not wait, and only its arguments make it fail, not `Launch.refusals`. -/
  /-- The input starts with a new limit. -/
  /-- The last byte, if any, is zero. -/
  /-- The number of pairs at an argument. The request shows their lengths, or the number if it is
  /-- The result is a new descriptor. An argument may say where the search starts. -/
  /-- The result shows the mark of argument 0, or how it was opened. -/
  /-- The row records no change. -/
  /-- The same, unless argument 3 has `MSG_NOSIGNAL`. -/
  /-- The signal in argument 1 may reach the caller's own process. -/
  /-- The value of an argument, up to `MAX_RW_COUNT`, or a smaller multiple of the page size other
  /-- The value of an argument. -/
  /-- Those from one argument to another go. A single argument goes even on an error, but for a
  /-- With several threads it does so before it acts or succeeds, mostly to count a reference to a
  /-- Written in full if the call succeeds, and not at all if it fails. -/
  c.call == number && (c.params.zip words).all fun x => x.1.accepts x.2
  call : Sysno
  deriving DecidableEq
  deriving DecidableEq
  deriving DecidableEq
  fds : FdUse
  file or directory entry, or to lock the table of descriptors. -/
  in full if the call succeeds. The result is at most their number. -/
  locks : Locking
  or socket decides. -/
  params : List Param
  raises : List Raise
  refusal. -/
  result : Result
  rows.map fun c => if c.result.cutErrors.isSome then c else { c with result := c.result.prompt }
  stands for none. -/
  than zero. -/
  too large. -/
  zero after byte 18, so its name ends within it. -/
  { opening call new mark params with result := .prompt .small }
  | .checked _ p => p.accepts word
  | .checked _ p => p.truncate word
  | .const value => word.field 0 32 == value
  | .cutWith errors _ => some errors
  | .flags mask => word.slice 0 32 &&& ~~~Bits.ofNat 32 mask == 0#32
  | .infallible _ | .failsWith _ _ | .noWait _ => some []
  | .int | .const _ | .flags _ | .descriptor _ _ => (word.zext 32).zext 64
  | .null => word == 0#64
  | .optional p | .perhaps p | .checked _ p => p.core
  | _ => none
  | _ => true
  | _ => word
  | always
  | any | file | readable | writable
  | atLeast (arg : Nat)
  | bits (mask : Nat)
  | both (one other : Check)
  | checked (check : Check) (p : Param)
  | closes (first last : Nat)
  | const (value : Nat)
  | copy
  | cString
  | cutWith (errors : List Errno) (r : Result)
  | descriptor (needs : FdNeed) (early : Bool)
  | dirents
  | entry
  | evenAlone
  | failsWith (errors : List Errno) (r : Result)
  | fdSet (arg : Nat)
  | fills (arg count : Nat) (file : NewFile) (mark : Mark)
  | fixed (bytes : Nat)
  | flags (mask : Nat)
  | getsLimit (arg : Nat)
  | getsMark | getsAccess
  | ifFlag (arg mask : Nat)
  | ifSent
  | inArray (extent : Extent)
  | inCounted (arg : Nat)
  | infallible (r : Result)
  | inIovec (arg : Nat)
  | inout (extent : Extent)
  | inSized (arg : Nat)
  | inStruct (bytes : Nat)
  | int
  | iovcnt (arg : Nat)
  | items (arg itemBytes : Nat)
  | keeps
  | long
  | made (kind : FileKind) (access : Nat)
  | marks (first last : Nat) (mark : Mark)
  | maxCount
  | multipleOf (unit : Nat)
  | never
  | no | yes
  | nodes (arg : Nat)
  | noWait (r : Result)
  | null
  | ofKind (kind : FileKind)
  | opened (arg : Nat)
  | optional (p : Param)
  | other
  | outChecked (bytes : Nat) (check : Check)
  | outCounted (arg itemBytes : Nat)
  | outEvenOnError (bytes : Nat)
  | outIovec (arg : Nat)
  | outIovecPartial (arg : Nat)
  | outOrCount (arg itemBytes : Nat)
  | outPartial (bytes : Nat)
  | outPartialSized (arg : Nat)
  | outReceived (arg : Nat)
  | outShaped (arg : Nat) (shape : Shape)
  | outSizedBy (arg : Nat)
  | outStrings (count size : Nat)
  | outStruct (bytes : Nat)
  | p => p
  | part (offset bytes : Nat) (check : Check)
  | passing (check : Check)
  | perhaps (p : Param)
  | pipeEnds
  | pollfds (arg : Nat)
  | range (least most : Nat)
  | reads | writes
  | receives (arg : Nat)
  | replaces (arg : Nat) (mark : Mark)
  | returns (lowest : Option Nat) (file : NewFile) (mark : Mark)
  | same (arg : Nat)
  | sameOrPages (arg : Nat)
  | scatters
  | seekable
  | sent
  | setsLimit
  | sigpipe
  | sigpipeUnlessQuiet
  | sigxfsz
  | small
  | start
  | string
  | taken
  | taskName
  | unlessProbe
  | unsigned
  | uses
  | wide
  | zero
  ⟨call, result, params, .always, [], .keeps⟩
  ⟨call, result, params, .evenAlone, [], .keeps⟩
  ⟨call, result, params, .never, [], .keeps⟩
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! How a row of the table in `Rows` describes a system call about the outside world.
/-- `doSyscall` lets `socket` and `socketpair` of other families only fail. -/
/-- A signal brings no error. -/
/-- A signal that a call may bring on its caller. -/
/-- A test of a number, or of bytes that Linux reads or writes. Numbers have no sign. -/
/-- How the argument is passed. -/
/-- How the kernel uses one argument. A call other than `ioctl` fails if a buffer that it `needs` is
/-- It may extend a file, or copy one as an overlay file system does before a change. -/
/-- It returns a new descriptor. -/
/-- Linux finds and tests it before anything else. -/
/-- One row of the table. The kernel ignores arguments after the listed ones. -/
/-- Other errors may come first. -/
/-- Rows that do not say how a signal ends them are `prompt`. -/
/-- The file behind a new descriptor. -/
/-- The length in bytes of a buffer. Arguments are numbered from 0. -/
/-- The number that `outSizedBy` reads. The kernel may replace it. -/
/-- The part of a register that the kernel looks at. -/
/-- The same for a file that Linux makes by itself. -/
/-- What a call does with descriptors. -/
/-- What a call needs of the file behind a descriptor. All but `entry`, `start` and `any` refuse
/-- What a call returns if it succeeds, and how it can fail if Linux refuses no argument. -/
/-- What a call that succeeds has written. -/
/-- Whether `execve` is to close a descriptor. -/
/-- Whether the call runs a locked instruction before it acts, which makes earlier stores of the
@[expose] public section
`CLAIM.md` lists. -/
`O_PATH`. -/
`process_vm_readv` or `/proc/self/mem` are the exceptions. It assumes that no such file is open for
caller reach memory. -/
def accepts (c : Signature) (number : Sysno) (words : List U64) : Bool :=
def dirFd : Param := lateFd .start
def fd (needs : FdNeed) : Param := descriptor needs true
def ifCloexec (arg : Nat) : Mark := .ifFlag arg O_CLOEXEC
def lateFd (needs : FdNeed) : Param := descriptor needs false
def locking (call : Sysno) (result : Result) (params : List Param) : Signature :=
def lockingAlone (call : Sysno) (result : Result) (params : List Param) : Signature :=
def lockless (call : Sysno) (result : Result) (params : List Param) : Signature :=
def making (call : Sysno) (new : NewFile) (mark : Mark) (params : List Param) : Signature :=
def mayGrowFile (call : Sysno) (result : Result) (params : List Param) : Signature :=
def onFds (c : Signature) (fds : FdUse) : Signature := { c with fds := fds }
def opening (call : Sysno) (new : NewFile) (mark : Mark) (params : List Param) : Signature :=
def Param.accepts (word : U64) : Param → Bool
def Param.core : Param → Param
def Param.truncate (word : U64) : Param → U64
def prompts (rows : List Signature) : List Signature :=
def raising (c : Signature) (signals : List Raise) : Signature := { c with raises := signals }
def Result.cutErrors : Result → Option (List Errno)
def Result.prompt (r : Result) : Result := .cutWith [] r
def socketFamilies : List Nat := [AF_UNIX, AF_INET, AF_INET6, AF_NETLINK, AF_PACKET, AF_VSOCK]
def socketFd : Param := fd (.ofKind .socket)
def socklen : Param := inout (fixed 4)
end Signature
end X86.User.Linux
inductive Check
inductive Extent
inductive FdNeed
inductive FdUse
inductive Locking
inductive Mark
inductive NewFile
inductive Param
inductive Raise
inductive Result
inductive Shape
module
namespace Signature
namespace X86.User.Linux
null or faults. -/
open Param Extent Raise
public import X86User.Abi.Commands
public import X86User.Abi.Errno
public import X86User.Abi.Flags
public import X86User.Abi.Sysno
row says. Mapped files, buffers that fault, bytes read past the row and reads of that memory by
structure Signature where
The claim: in a call that a row covers, the kernel uses the caller's memory and returns only as the
writing, that no device treats data as addresses, and that descriptors are of the kinds that
