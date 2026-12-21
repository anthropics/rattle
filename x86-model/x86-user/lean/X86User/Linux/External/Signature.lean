-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Abi.Commands
public import X86User.Abi.Errno
public import X86User.Abi.Flags
public import X86User.Abi.Sysno

/-! How a row of the table in `Rows` describes a system call about the outside world.

The claim: in a call that a row covers, the kernel uses the caller's memory and returns only as the
row says. Mapped files, buffers that fault, bytes read past the row and reads of that memory by
`process_vm_readv` or `/proc/self/mem` are the exceptions. It assumes that no such file is open for
writing, that no device treats data as addresses, and that descriptors are of the kinds that
`CLAIM.md` lists. -/

@[expose] public section
namespace X86.User.Linux

/-- The length in bytes of a buffer. Arguments are numbered from 0. -/
inductive Extent
  | fixed (bytes : Nat)
  /-- As many items as an argument says. -/
  | items (arg itemBytes : Nat)
  /-- One bit fewer than an argument says, in whole 64-bit words. -/
  | nodes (arg : Nat)

/-- What a call that succeeds has written. -/
inductive Shape
  /-- The last byte, if any, is zero. -/
  | string
  /-- Entries of a directory, end to end. Each has its length at byte 16, a multiple of 8, and a
  zero after byte 18, so its name ends within it. -/
  | dirents

/-- What a call needs of the file behind a descriptor. All but `entry`, `start` and `any` refuse
`O_PATH`. -/
inductive FdNeed
  /-- Only what Linux keeps for every descriptor. -/
  | entry
  /-- Nothing if it is `AT_FDCWD` or the string after it starts with a slash. -/
  | start
  | any | file | readable | writable
  /-- It has a position, unlike pipes and sockets. -/
  | seekable
  | ofKind (kind : FileKind)
  deriving DecidableEq

/-- A test of a number, or of bytes that Linux reads or writes. Numbers have no sign. -/
inductive Check
  /-- No bits but these. -/
  | bits (mask : Nat)
  | range (least most : Nat)
  | multipleOf (unit : Nat)
  | part (offset bytes : Nat) (check : Check)
  | both (one other : Check)

/-- How the kernel uses one argument. A call other than `ioctl` fails if a buffer that it `needs` is
null or faults. -/
inductive Param
  /-- A number in the low 32 bits. -/
  | int
  | long
  /-- A `long`, and the result is at most this. -/
  | maxCount
  /-- An `int`, and the row covers only this value. -/
  | const (value : Nat)
  /-- An `int`, and the row covers only values with no bits but these. -/
  | flags (mask : Nat)
  /-- A `long` or an address, and the row covers only zero. -/
  | null
  /-- An `int` that must be open, for such a file. If `early`, Linux tests that first. -/
  | descriptor (needs : FdNeed) (early : Bool)
  /-- Read up to the first zero byte, and no further than `PATH_MAX`. -/
  | cString
  /-- Read up to the first zero byte, and no further than 15 bytes. -/
  | taskName
  | inStruct (bytes : Nat)
  /-- Written in full if the call succeeds, and not at all if it fails. -/
  | outStruct (bytes : Nat)
  /-- As `outStruct`, and the bytes pass the check. -/
  | outChecked (bytes : Nat) (check : Check)
  /-- As `outStruct`: strings of one size that end in zero. -/
  | outStrings (count size : Nat)
  /-- As `outStruct`, but perhaps written before the call fails. -/
  | outEvenOnError (bytes : Nat)
  /-- Perhaps written in part, and not read. -/
  | outPartial (bytes : Nat)
  /-- Only read. -/
  | inArray (extent : Extent)
  /-- Read, and perhaps written in part. -/
  | inout (extent : Extent)
  /-- As many items as an argument says. The last two of their eight bytes are the output, written
  in full if the call succeeds. The result is at most their number. -/
  | pollfds (arg : Nat)
  /-- As many bits as an argument says, in whole 64-bit words. They may be cleared. Null
  stands for none. -/
  | fdSet (arg : Nat)
  /-- Read, as many bytes as an argument says. -/
  | inSized (arg : Nat)
  /-- Perhaps written in part. An argument points to the number of bytes, an `int`. -/
  | outSizedBy (arg : Nat)
  /-- Perhaps written in part, as many bytes as an argument says. -/
  | outPartialSized (arg : Nat)
  /-- As many bytes as an argument says. The result is at most their number. -/
  | inCounted (arg : Nat)
  /-- Room for as many items as an argument says. The result is the number written. -/
  | outCounted (arg itemBytes : Nat)
  /-- As `outCounted`, but if there is no room at all, the result is the number needed. -/
  | outOrCount (arg itemBytes : Nat)
  /-- As `outCounted` for bytes, which have this shape unless some are in a shared mapping. -/
  | outShaped (arg : Nat) (shape : Shape)
  /-- As `outCounted` for bytes, but more may be written, as by a packet that proves to be bad. -/
  | outReceived (arg : Nat)
  /-- As many (address, length) pairs (`iovec`) as an argument says, naming bytes to send. -/
  | inIovec (arg : Nat)
  /-- Such pairs, naming room elsewhere filled in order, as for `outReceived`. -/
  | outIovec (arg : Nat)
  /-- As `outIovec`, but the result says nothing of what is written. -/
  | outIovecPartial (arg : Nat)
  /-- The number of pairs at an argument. The request shows their lengths, or the number if it is
  too large. -/
  | iovcnt (arg : Nat)
  /-- Null stands for no buffer. -/
  | optional (p : Param)
  /-- Linux may have no use for it. -/
  | perhaps (p : Param)
  /-- Linux may refuse it with EINVAL unless the check passes. -/
  | checked (check : Check) (p : Param)

/-- What a call returns if it succeeds, and how it can fail if Linux refuses no argument. -/
inductive Result
  | zero
  /-- Below 2 ^ 31, such as a descriptor. -/
  | small
  /-- As `small`, and no less than an argument. -/
  | atLeast (arg : Nat)
  | passing (check : Check)
  /-- Below 2 ^ 32. -/
  | unsigned
  /-- Only the arguments limit it. -/
  | wide
  /-- The value of an argument. -/
  | same (arg : Nat)
  /-- The value of an argument, up to `MAX_RW_COUNT`, or a smaller multiple of the page size other
  than zero. -/
  | sameOrPages (arg : Nat)
  /-- The call does not wait, and only its arguments make it fail, not `Launch.refusals`. -/
  | infallible (r : Result)
  | failsWith (errors : List Errno) (r : Result)
  /-- A signal ends the call with these errors only. In other rows a driver, file system
  or socket decides. -/
  | cutWith (errors : List Errno) (r : Result)
  /-- As `prompt`, and the world is not asked to cut it short. -/
  | noWait (r : Result)

/-- A signal brings no error. -/
def Result.prompt (r : Result) : Result := .cutWith [] r

def Result.cutErrors : Result → Option (List Errno)
