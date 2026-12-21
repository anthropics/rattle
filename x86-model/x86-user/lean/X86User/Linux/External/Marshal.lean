-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.External.AttrUses
public import X86User.Linux.External.OpenFiles
public import X86User.Linux.Mm.Freed
public import X86User.Linux.Signal.Pending
public import X86User.Linux.External.Rows
public import X86User.Linux.External.Replies
public import X86User.Linux.External.SignalRecords
public import X86User.Linux.Mm.UserCopy

/-! A world call as a stay in the kernel: pin the buffers, ask the world, store its reply. -/

@[expose] public section
namespace X86.User.Linux

/-- Where the world may write, and how many bytes a successful result promises. -/
structure OutBuffer where
  ranges : List Buffer
  minWritten : (result : Nat) → Nat
  /-- No more is written, and nothing on failure. -/
  exact : Bool
  valid : List Byte → Bool

/-- One argument, ready to send. -/
structure Marshalled where
  arg : Arg
  out : Option OutBuffer
  /-- The largest successful result. -/
  maxResult : Option Nat

abbrev Marshalled.plain (arg : Arg) : Marshalled := ⟨arg, none, none⟩

abbrev Marshalled.value (v : U64) : Marshalled := .plain (.value v)

/-- Written whole if the call succeeds, and not at all if it fails. -/
def outWhole (x : Buffer) (valid : List Byte → Bool) : OutBuffer :=
  ⟨[x], fun _ => x.size, true, valid⟩

/-- As many items as the result says, up to the size of the buffer. -/
def outItems (x : Buffer) (itemBytes : Nat) : OutBuffer :=
  ⟨[x], fun result => min (result * itemBytes) x.size, true, fun _ => true⟩

/-- At least `least result` bytes on success. More may be written, even if the call fails. -/
def outAtLeast (ranges : List Buffer) (least : (result : Nat) → Nat) : OutBuffer :=
  ⟨ranges, least, false, fun _ => true⟩

def totalSize (ranges : List Buffer) : Nat := (ranges.map (·.size)).sum

def disjointFrom (a : U64) (size : Nat) (x : Buffer) : Bool :=
  a.toNat + size ≤ᵇ x.start.toNat || x.start.toNat + x.size ≤ᵇ a.toNat

def argNat (words : List U64) (arg : Nat) : Nat := (words.getD arg 0#64).toNat

def Extent.bytes (words : List U64) : Extent → Nat
  | .fixed bytes => bytes
  | .items arg itemBytes => argNat words arg * itemBytes
  | .nodes arg => (argNat words arg + 62) / 64 * 8

def Check.passes (bytes : List Byte) : Check → Bool
  | .bits mask => u64At bytes 0 &&& ~~~Bits.ofNat 64 mask == 0#64
  | .range least most => least ≤ᵇ (u64At bytes 0).toNat && (u64At bytes 0).toNat ≤ᵇ most
  | .multipleOf unit => (u64At bytes 0).toNat % unit == 0
  | .part offset size check => check.passes ((bytes.drop offset).take size)
  | .both one other => one.passes bytes && other.passes bytes

/-- At most `left` entries. -/
def areDirents (bytes : List Byte) : (left : Nat) → Bool
  | .zero => bytes.isEmpty
  | .succ left =>
    let size := (u64At (bytes.take 18) 16).toNat
    let entry := bytes.take size
    bytes.isEmpty || (entry.length == size && size % 8 == 0 && (entry.drop 19).contains 0#8
      && areDirents (bytes.drop size) left)

def Shape.holds (bytes : List Byte) : Shape → Bool
  | .string => bytes.getLast?.all (· == 0#8)
  | .dirents => areDirents bytes bytes.length

/-! ## Pinning -/

/-- The string without its final zero, or cut short. `seen` is the part before `a`, backwards. -/
def pinString (a : U64) (seen : List Byte) : (left : Nat) → M (List Byte)
  | .zero => pure seen.reverse
  | .succ left => do
    let byte ← pinRead a 1
    match byte == [0#8] with
    | true => pure seen.reverse
    | false => pinString (a + 1#64) (byte ++ seen) left

def pinIovecs (a : U64) (kind : AccessKind) : (left : Nat) → M (List Buffer)
  | .zero => pure []
  | .succ left => do
    let pair ← pinRead a 16
    pure (⟨u64At pair 0, (u64At pair 8).toNat, kind⟩ :: (← pinIovecs (a + 16#64) kind left))

/-- Linux reads no pair if there are too many. Some vast numbers are left out. -/
def importIovec (a : U64) (pairs : Nat) (kind : AccessKind) : M (List Buffer) := do
  demand (pairs ≤ᵇ UIO_MAXIOV || UIO_MAXIOV <ᵇ pairs % 2 ^ 32)
  pinIovecs a kind (if pairs ≤ᵇ UIO_MAXIOV then pairs else 0)

/-- Pairs that name room to write, outside that room. -/
def importOutIovec (a : U64) (pairs : Nat) : M (List Buffer) := do
  let ranges ← importIovec a pairs .write
  demand (ranges.all (disjointFrom a (16 * pairs)))
  pure ranges

/-- Even an empty range must have a user address. -/
def demandUserStart (x : Buffer) : M Unit :=
  when (!(x.start.toNat ≤ᵇ taskSize)) do demand ((← get).isUserAddress x.start)

def pinReadBuffer (x : Buffer) : M (List Byte) := do
  let bytes ← request (.pinRead x)
  demandUserStart x
  pure bytes

def pinBuffer (x : Buffer) : M Unit := do
  request (.pin x)
  demandUserStart x

/-- Read without a pin if `peek` can, so others may change the bytes before and after. -/
def readNow (a : U64) (size : Nat) : M (List Byte) := do
  match (← peek ⟨a, size, .read⟩).1 with
  | some bytes => pure bytes
  | none => pinRead a size

/-- Others may write the data meanwhile. The result is empty for output. -/
def pinData (x : Buffer) : M (List Byte) := do
  let bytes ← request (.pinLoose x)
  demandUserStart x
  pure bytes

def marshalIn (copy : Buffer → M (List Byte)) (ranges : List Buffer) (most : Option Nat) :
    M Marshalled := do
  pure ⟨.input ((← mapM copy ranges).flatMap fun bytes => bytes), none, most⟩

def marshalOut (target : OutBuffer) (most : Option Nat) : M Marshalled :=
  pure ⟨.output (totalSize target.ranges), some target, most⟩

/-- A shared page may be mapped twice in the buffer. -/
def marshalShaped (x : Buffer) (shape : Shape) : M Marshalled := do
  let y ← getMm
  let valid := fun bytes => shape.holds bytes
    || (splitByPage { x with size := bytes.length }).any fun r => y.sharedAt r.start.toNat r.size
  marshalOut { outItems x 1 with valid := valid } (some x.size)

/-- `keeps` relates the old and new values of each byte, so the pin is not loose. -/
def marshalInout (a : U64) (size : Nat) (most : Option Nat) (keeps : Byte → Byte → Bool) :
    M Marshalled := do
  let old ← pinReadBuffer ⟨a, size, .write⟩
  let valid := fun (new : List Byte) => (old.zip new).all fun x => keeps x.1 x.2
  pure ⟨.input old, some ⟨[⟨a, size, .write⟩], fun _ => 0, false, valid⟩, most⟩

def marshalPollfds (a : U64) (items : Nat) : M Marshalled := do
  let old ← pinData ⟨a, 8 * items, .read⟩
  let answers := (List.range items).map fun k => Buffer.mk (a + Bits.ofNat 64 (8 * k + 6)) 2 .write
  let asked := old.zipIdx.map fun x => if x.2 % 8 <ᵇ 6 then x.1 else 0#8
  pure ⟨.input asked, some (outAtLeast answers fun _ => 2 * items), some items⟩

/-- Null is sent as a number. -/
def Param.nullable : Param → Bool
  | .cString | .inStruct _ | .outStruct _ | .outPartial _ | .inout _ | .inSized _ | .outSizedBy _
  | .outEvenOnError _ | .pollfds _ | .fdSet _ | .outPartialSized _ | .inArray _
  | .outChecked _ _ | .optional _ => true
  | .perhaps p | .checked _ p => p.nullable
  | _ => false

abbrev Param.isNull (p : Param) (a : U64) : Bool := p.nullable && a == 0#64

/-- Linux may read memory after the call has had an effect. -/
def Param.readsLate : Param → Bool
  | .outSizedBy _ | .inCounted _ | .inIovec _ | .pollfds _ => true
  | .optional p | .perhaps p | .checked _ p => p.readsLate
  | _ => false

/-- The buffer of an argument, or the first word of a string or first pair. Empty for a length kept
in memory. Lists of descriptors are read whole before they are written. -/
def Param.buffer (words : List U64) (a : U64) : Param → Buffer
  | .cString | .taskName => ⟨a, 8, .read⟩
  | .inStruct bytes => ⟨a, bytes, .read⟩
  | .inSized arg | .inCounted arg => ⟨a, argNat words arg, .read⟩
  | .outStruct bytes | .outChecked bytes _ | .outEvenOnError bytes | .outPartial bytes =>
    ⟨a, bytes, .write⟩
  | .outStrings count size => ⟨a, count * size, .write⟩
  | .outPartialSized arg | .outShaped arg _ | .outReceived arg => ⟨a, argNat words arg, .write⟩
  | .outCounted arg itemBytes | .outOrCount arg itemBytes =>
    ⟨a, argNat words arg * itemBytes, .write⟩
  | .inArray extent => ⟨a, extent.bytes words, .read⟩
  | .inout extent => ⟨a, extent.bytes words, .write⟩
  | .pollfds arg => ⟨a, 8 * argNat words arg, .read⟩
  | .fdSet arg => ⟨a, (argNat words arg + 63) / 64 * 8, .read⟩
  | .inIovec arg | .outIovec arg | .outIovecPartial arg =>
    ⟨a, 16 * min 1 (argNat words arg), .read⟩
  | .iovcnt arg => ⟨words.getD arg 0#64, 16 * min 1 a.toNat, .read⟩
  | .optional p | .perhaps p | .checked _ p => p.buffer words a
  | _ => ⟨a, 0, .read⟩

/-- `x` is the buffer at `a`. -/
def Param.marshal (words : List U64) (a : U64) (x : Buffer) : Param → M Marshalled
  | .int | .long | .const _ | .flags _ | .null | .descriptor _ _ => pure (.value a)
  | .maxCount => pure ⟨.value a, none, some a.toNat⟩
  | .cString => do return .plain (.input (← pinString a [] PATH_MAX))
  | .taskName => do return .plain (.input (← pinString a [] 15))
  | .inStruct _ | .inSized _ | .inArray _ => marshalIn pinReadBuffer [x] none
  | .inCounted _ => marshalIn pinData [x] (some x.size)
  | .outStruct _ => marshalOut (outWhole x fun _ => true) none
  | .outChecked _ check =>
    marshalOut (outWhole x fun bytes => bytes.isEmpty || check.passes bytes) none
  | .outStrings _ size =>
    marshalOut (outWhole x (·.zipIdx.all fun y => (y.2 + 1) % size != 0 || y.1 == 0#8)) none
  | .outEvenOnError _ => marshalOut (outAtLeast [x] fun _ => x.size) none
  | .outPartial _ | .outPartialSized _ => marshalOut (outAtLeast [x] fun _ => 0) none
  | .outCounted arg itemBytes => marshalOut (outItems x itemBytes) (some (argNat words arg))
  | .outOrCount arg itemBytes =>
    let room := argNat words arg
    marshalOut (outItems x itemBytes) (if room == 0 then none else some room)
  | .outShaped _ shape => marshalShaped x shape
  | .outReceived _ => marshalOut (outAtLeast [x] (min · x.size)) (some x.size)
  | .inout _ => marshalInout a x.size none fun _ _ => true
  | .pollfds arg => marshalPollfds a (argNat words arg)
  | .fdSet arg =>
    marshalInout a x.size (some (3 * argNat words arg)) fun old new => new &&& old == new
  | .outSizedBy arg => do
    let size ← pinReadU32 (words.getD arg 0#64)
    marshalOut (outAtLeast [⟨a, size, .write⟩] fun _ => 0) none
  | .inIovec arg => do
    let ranges ← importIovec a (argNat words arg) .read
    marshalIn pinData ranges (some (totalSize ranges))
  | .outIovec arg => do
    let ranges ← importOutIovec a (argNat words arg)
    marshalOut (outAtLeast ranges fun result => result) (some (totalSize ranges))
  | .outIovecPartial arg => do
    marshalOut (outAtLeast (← importOutIovec a (argNat words arg)) fun _ => 0) none
  | .iovcnt arg => do
    let ranges ← importIovec (words.getD arg 0#64) a.toNat .read
    let lengths := ranges.flatMap fun y => (Bits.ofNat 64 y.size).toBytes
    pure (if a.toNat ≤ᵇ UIO_MAXIOV then .plain (.input lengths) else .value a)
  | .optional p | .perhaps p | .checked _ p => p.marshal words a x

def marshalArg (words : List U64) (x : Param × U64) : M Marshalled :=
  if x.1.isNull x.2 then pure (.value 0#64) else x.1.marshal words x.2 (x.1.buffer words x.2)

def outputs (args : List Marshalled) : List Buffer := (args.filterMap (·.out)).flatMap (·.ranges)

/-- Loose pins, once all arguments are read. -/
def pinOutputs (args : List Marshalled) : M Unit := forM (fun x => void (pinData x)) (outputs args)

/-! ## Replies -/

def OutBuffer.fits (t : OutBuffer) (result : U64) (bytes : List Byte) : Bool :=
  bytes.length ≤ᵇ totalSize t.ranges
    && (isErrno result || t.minWritten result.toNat ≤ᵇ bytes.length)
    && (!t.exact || bytes.length ≤ᵇ if isErrno result then 0 else t.minWritten result.toNat)
    && t.valid bytes

def forSignal (result : U64) : Bool :=
  [EINTR, ERESTARTSYS, ERESTARTNOINTR, ERESTARTNOHAND, ERESTART_RESTARTBLOCK].contains
    (errnoOf result)

def Result.allows (words : List U64) (result : U64) : Result → Bool
  | .zero => isErrno result || result == 0#64
  | .small => isErrno result || result.toNat <ᵇ 2 ^ 31
  | .atLeast arg =>
    isErrno result || (argNat words arg ≤ᵇ result.toNat && result.toNat <ᵇ 2 ^ 31)
  | .passing check => isErrno result || check.passes result.toBytes
  | .unsigned => isErrno result || result.toNat <ᵇ 2 ^ 32
  | .wide => true
  | .same arg => isErrno result || result.toNat == argNat words arg
  | .sameOrPages arg =>
    let most := min (argNat words arg) MAX_RW_COUNT
    isErrno result || result.toNat == most
      || (result != 0#64 && result.toNat <ᵇ most && result.toNat % pageBytes == 0)
  | .infallible r => !isErrno result && r.allows words result
  | .failsWith errors r =>
    (!isErrno result || errors.contains (errnoOf result)) && r.allows words result
  | .cutWith errors r => (forSignal result && errors.contains (errnoOf result))
    || (!forSignal result && r.allows words result)
  | .noWait r => !forSignal result && r.allows words result

def Result.refusable : Result → Bool
  | .infallible _ => false
  | _ => true

def Result.interruptible : Result → Bool
  | .infallible _ | .noWait _ => false
  | _ => true

def Check.accepts (check : Check) : Arg → Bool
  | .value v => check.passes v.toBytes
  | .input bytes => check.passes bytes
  | _ => true

/-- The call cannot succeed without the first byte of the buffer. -/
def Param.needs : Param → Bool
  | .cString | .taskName | .inStruct _ | .inSized _ | .inArray _ | .inout _ | .pollfds _
  | .outStruct _ | .outChecked _ _ | .outStrings _ _ | .outEvenOnError _ => true
  | _ => false

def Param.lacks (p : Param) (words : List U64) (arg : Arg) : Bool :=
  p.needs && (arg == .fault || (arg == .value 0#64 && (p.buffer words 0#64).size != 0))

def Arg.unlessNull (arg : Arg) (errors : List (Errno × Bool)) : List (Errno × Bool) :=
  if arg == .value 0#64 then [] else errors

/-- The errors for an argument that Linux may refuse, and whether it must. -/
def Param.refusals (words : List U64) (arg : Arg) : Param → List (Errno × Bool)
  | .optional p => arg.unlessNull (p.refusals words arg)
  | .perhaps p => (p.refusals words arg).map fun x => (x.1, false)
  | .checked check p =>
    (if check.accepts arg then [] else [(EINVAL, false)]) ++ p.refusals words arg
  | .fdSet _ => if arg == .fault then [(EFAULT, true)] else []
  | p => if p.lacks words arg then [(EFAULT, true)] else []

/-- A driver or server decides what `ioctl` needs. -/
def Signature.refusals (c : Signature) (words : List U64) (args : List Arg) : List (Errno × Bool) :=
  if c.call == .ioctl then [] else (c.params.zip args).flatMap fun x => x.1.refusals words x.2

def Signature.admits (c : Signature) (words : List U64) (args : List Marshalled)
    (allowed : U64 → Bool) : U64 → Bool :=
  let refused := c.refusals words (args.map (·.arg))
  if refused.isEmpty then allowed
  else fun result => refused.any (negErrno ·.1 == result)
    || ((isErrno result || !refused.any (·.2)) && allowed result)

def wellFormedReply (allowed : U64 → Bool) (args : List Marshalled) (a : SyscallReply) : Bool :=
  let targets := args.filterMap (·.out)
  allowed a.result && targets.length == a.outputs.length
    && ((targets.zip a.outputs).all fun x => x.1.fits a.result x.2)
    && (isErrno a.result || (args.filterMap (·.maxResult)).all (a.result.toNat ≤ᵇ ·))

def scatter (bytes : List Byte) : List Buffer → M Unit
  | [] => pure ()
  | x :: rest => do
    store x.start (bytes.take x.size)
    scatter (bytes.drop x.size) rest

def unmarshal (args : List Marshalled) (otherwise : M SyscallReply) :
    Option SyscallReply → M SyscallReply
  | none => otherwise
  | some a => do
    forM (fun x => scatter x.2 x.1.ranges) ((args.filterMap (·.out)).zip a.outputs)
    pure a

/-- Buffers may be left half written. The call is over before other processes see the thread go. -/
def replyWhenKilled (args : List Marshalled) : M SyscallReply := do
  let x ← get
  when (x.writesFiles || !x.alone) (askEvenIfDying .abandon)
  when (← chance .partialWrite) (havocAll (outputs args))
  pure ⟨negErrno EINTR, [], none⟩

/-- Ask and store the reply. Once the state is `ready`, `otherwise` may run instead. -/
abbrev askOr (call : Sysno) (allowed : U64 → Bool) (args : List Marshalled) (cut : Bool)
    (ready : State → Bool) (otherwise : M SyscallReply) : M SyscallReply := do
  let q := Request.syscall call (args.map (·.arg)) cut
  unmarshal args otherwise (← askWorld q (wellFormedReply allowed args) ready)

/-- In a dying process the reply may never come. -/
def askUninterruptibly (call : Sysno) (allowed : U64 → Bool) (args : List Marshalled) :
    M SyscallReply :=
  askOr call allowed args (cut := false) (·.dying) (replyWhenKilled args)

/-- The world hears that the process is dying, and may still reply. If it does not, a call that
