














































































































        (receivedFds x args arg) c
        else []
      && !(splitByPage r).any fun y => x.sharedAt y.start.toNat y.size
      && areDirents (bytes.drop size) left)
      (filledFds args arg count) c
      (fun a => some (if isErrno a.result then [] else [a.result.toNat])) c
      (fun fits (a : SyscallReply) => fits a.result)
      (keepingRule x words args (c.ask i words fits args) (replyRule c.call)))
      (mark.value (leadingWord words args)) x.fds c
      (newFd (leadingWord words args) file mark)
      ++ c.transferPromises (y.since i table) (argNat words 0) apart
      ++ if promised <ᵇ x.2.length then lastByte (firstBytes (x.2.length - skipped) x.1.ranges)
      Answered.mk x words (args.map (·.arg.contents)) (places.map (writtenFor args a)) a.result
      drain
      givingFds i .fills (min room SCM_MAX_FD + 1) 0 x.fds (fun _ _ => new)
      out := arg.out.map fun t => { t with exact := false, valid := fun _ => true } }
      send
      x.shared.get frame || x.files.any (·.frames.contains frame)
      || (result != 0#64 && result.toNat <ᵇ most && result.toNat % pageBytes == 0)
    && !x.mapsAny (.around (words.getD 1 0#64) 8) fun frame =>
    && (!t.exact || bytes.length ≤ᵇ if isErrno result then 0 else t.minWritten result.toNat)
    && ((targets.zip a.outputs).all fun x => x.1.fits a.result x.2)
    && (isErrno a.result || (args.filterMap (·.maxResult)).all (a.result.toNat ≤ᵇ ·))
    && (isErrno result || t.minWritten result.toNat ≤ᵇ bytes.length)
    && t.valid bytes
    (!isErrno result || errors.contains (errnoOf result)) && r.allows words result
    ((List.range args.length).map (writtenFor args a)) a.result
    (a.signal.filter (c.mayRaise words)).toList
    (allowed : U64 → Bool) : U64 → Bool :=
    (args : List Marshalled) (bare : M SyscallReply) : M SyscallReply :=
    (args : List Marshalled) (bare : M SyscallReply) : M SyscallReply :=
    (c : M SyscallReply) : FdUse → M SyscallReply
    (c : M SyscallReply) : M SyscallReply :=
    (c.fdPromises (y.since i table) words (args.map (·.arg.contents)) excused).map
    (errnoOf result)
    (if check.accepts arg then [] else [(EINVAL, false)]) ++ p.refusals words arg
    (marshal : Param × U64 → M Marshalled) : M U64 := do
    (outputs (args.eraseIdx arg)).all (disjointFrom r.start r.size) && !x.unreached r
    (ready : State → Bool) (otherwise : M SyscallReply) : M SyscallReply := do
    (U64 → Bool) → List Marshalled → M SyscallReply :=
    (x.bufferMustFault · == faults)
    bytes.isEmpty || (entry.length == size && size % 8 == 0 && (entry.drop 19).contains 0#8
    c.admits words args allowed result || (c.result.refusable && isRefusal refusals result)
    c.interpret (onReply fun a => admitIf (!holds || rule ·) (shown a))
    c.onTable i x words args (attrsAround i x c.call words args
    closingFds i (argNat words first) (argNat words last + 1 - argNat words first) (first == last) c
    demand (!y.1.isInout || x.mustFault .read y.2)
    demand (kept (← get))
    else
    else replacingFd i (argNat words arg) x.fds (newFd (leadingWord words args) .copy mark · 0) c
    FdUse → Option Placing :=
    firstBytes (promised - skipped) x.1.ranges
    forM (fun x => scatter x.2 x.1.ranges) ((args.filterMap (·.out)).zip a.outputs)
    forM (leaveJunk x words) ((c.params.zip words).filter (x.argMustFault words))
    givingFds i .fills count 0 x.fds (newFd (leadingWord words args) file mark)
    givingFds i .returns 1 ((lowest.map (argNat words)).getD 0) x.fds
    if argNat words arg == argNat words 0 then c
    if room == 0 then c
    isErrno result || (argNat words arg ≤ᵇ result.toNat && result.toNat <ᵇ 2 ^ 31)
    isErrno result || result.toNat == most
    let a ← awaitReply (.syscall c.call (args.map (·.arg)) false) early fun _ => true
    let arg ← marshalArg words y
    let buffer := y.1.buffer words y.2
    let byte ← pinRead a 1
    let byte ← readNow (a + Bits.ofNat 64 k) 1
    let entry := bytes.take size
    let holds := places.all (x.fillsApart args)
    let k := (← anyBits 4).toNat
    let lengths := ranges.flatMap fun y => (Bits.ofNat 64 y.size).toBytes
    let marked := has (words.getD 3 0#64) (Bits.ofNat 64 MSG_CMSG_CLOEXEC)
    let most := min (argNat words arg) MAX_RW_COUNT
    let new : FdInfo := ⟨none, none, if marked then some true else none⟩
    let orFault := fun result => result == negErrno EFAULT || allowed result
    let pair ← pinRead a 16
    let places := List.range args.length
    let promised := if isErrno a.result then 0 else x.1.minWritten a.result.toNat
    let ranges ← importIovec (words.getD arg 0#64) a.toNat .read
    let ranges ← importIovec a (argNat words arg) .read
    let ranges ← importOutIovec a (argNat words arg)
    let result ← c.invoke i x words orFault (marshalArgOrFault i x words)
    let room := argNat words arg
    let room := controlRoom words arg
    let shown := fun (a : SyscallReply) =>
    let size := (u64At (bytes.take 18) 16).toNat
    let size ← pinReadU32 (words.getD arg 0#64)
    M (Option q.Reply) := do
    M Marshalled := do
    M Marshalled := do
    M Marshalled := do
    M SyscallReply :=
    M SyscallReply := do
    M SyscallReply := do
    M SyscallReply := do
    M SyscallReply := do
    M U64 := do
    markingFds i (argNat words first) (argNat words last + 1 - argNat words first)
    marshalFault i x buffer (y.1.mostAtFault buffer)
    marshalIn pinData ranges (some (totalSize ranges))
    marshalInout a x.size (some (3 * argNat words arg)) fun old new => new &&& old == new
    marshalOut (outAtLeast (← importOutIovec a (argNat words arg)) fun _ => 0) none
    marshalOut (outAtLeast [⟨a, size, .write⟩] fun _ => 0) none
    marshalOut (outAtLeast ranges fun result => result) (some (totalSize ranges))
    marshalOut (outItems x itemBytes) (if room == 0 then none else some room)
    marshalOut (outWhole x (·.zipIdx.all fun y => (y.2 + 1) % size != 0 || y.1 == 0#8)) none
    marshalOut (outWhole x fun bytes => bytes.isEmpty || check.passes bytes) none
    match byte == [0#8] with
    match ← awaitReply q fails fun _ => true with
    modifyState (expectAsIn i x)
    Option (Answered → Bool) → M SyscallReply
    Option (List Nat) :=
    Option SyscallReply → M SyscallReply
    pinOutputs args
    pure (if a.toNat ≤ᵇ UIO_MAXIOV then .plain (.input lengths) else .value a)
    pure (⟨u64At pair 0, (u64At pair 8).toNat, kind⟩ :: (← pinIovecs (a + 16#64) kind left))
    pure a
    pure result
    pure { arg with
    replyWhenKilled args
    request q
    rereadTime a (time.take k ++ byte ++ time.drop (k + 1)) left
    scatter (bytes.drop x.size) rest
    signal == SIGPIPE && !has (words.getD 3 0#64) (Bits.ofNat 64 MSG_NOSIGNAL)
    some (fdsInControl control control.length)
    some ⟨none, none, file.fresh word (mark.flags word), filledFds args arg count⟩
    store x.start (bytes.take x.size)
    unmarshal args (drainFirst (sendAndReceive i c allowed args)) a
    wellFormedReply allowed args a && (free || isErrno a.result)
    when (!c.params.any Param.readsLate) unpinReads
    when (← chance .failsLate) (modifyState restore)
    { x with start := x.start + Bits.ofNat 64 (x.size - 1), size := 1 }
    | false => pinString (a + 1#64) (byte ++ seen) left
    | none => do
    | some a => pure (some a)
    | true => pure seen.reverse
    || (!forSignal result && r.allows words result)
    || ((isErrno result || !refused.any (·.2)) && allowed result)
    || (result == negErrno EFAULT && args.any (·.arg == .fault))
    || (splitByPage { x with size := bytes.length }).any fun r => y.sharedAt r.start.toNat r.size
    ⟨a, 16 * min 1 (argNat words arg), .read⟩
    ⟨a, argNat words arg * itemBytes, .write⟩
    ⟨a, bytes, .write⟩
    ⟨none, none, fun _ => none, receivedFds x args arg⟩
    ⟨some (argNat words 0), some (argNat words arg), fun _ => none, result⟩
  !args[arg]?.any (·.arg == .fault) && (outputs args[arg]?.toList).all fun r =>
  !y.1.isNull y.2 && x.bufferMustFault (y.1.buffer words y.2)
  ((args.filterMap (·.out)).zip a.outputs).flatMap fun x =>
  (c.params.zip registers).map fun x => x.1.truncate x.2
  (ranges.filter (·.size != 0)).getLast?.toList.map fun x =>
  (realtime absolute : Bool)
  (splitByPage { buffer with size := min buffer.size (2 ^ 31) }).filter
  /-- No more is written, and nothing on failure. -/
  /-- The largest successful result. -/
  [EINTR, ERESTARTSYS, ERESTARTNOINTR, ERESTARTNOHAND, ERESTART_RESTARTBLOCK].contains
  a.toNat + size ≤ᵇ x.start.toNat || x.start.toNat + x.size ≤ᵇ a.toNat
  admitIf (x.fillsApart args) 1 (totalSize (outputs args) / 128)
  allowed a.result && targets.length == a.outputs.length
  arg : Arg
  askOr call allowed args (cut := false) (·.dying) (replyWhenKilled args)
  askOr call allowed args (cut := true) (·.dying) (lastReply i call allowed args)
  bytes.length ≤ᵇ totalSize t.ranges
  c
  c.fds.around i x words args (c.onFiles i x words args (keepingPromises x promises bare))
  c.raises.any (·.allows words signal)
  demand (pairs ≤ᵇ UIO_MAXIOV || UIO_MAXIOV <ᵇ pairs % 2 ^ 32)
  demand (ranges.all (disjointFrom a (16 * pairs)))
  demandUserStart x
  demandUserStart x
  demandUserStart x
  drain
  else
  else
  else
  else askOr c.call allowed args (cut := false) (·.signalPending i) interrupted
  else c.invoke i x words allowed (marshalArg words)
  else followingFiles i x.fds uses (placing.getD .nothing) view bare
  else fun result => refused.any (negErrno ·.1 == result)
  else if ((← getModifyState (expose i)).task i).sigpending then interrupted
  else none
  exact : Bool
  failIf (!validTimespec time) EINVAL
  failIfFaults ⟨a, 16, .read⟩
  forM (raiseOnSelf i (if c.raises.contains .sent then some target else none))
  forM pinBuffer (x.partsOf buffer false)
  fun
  growToRefused x.mm refused
  if !c.result.interruptible then askUninterruptibly c.call allowed args
  if !x.lowestFds || (placing.isNone && idle) then bare
  if (args[arg]?.bind (·.out)).isSome then a.outputs.getD place [] else []
  if (asked.uses call).isEmpty || !x.keepsIds then c else usingAttrs i call asked output c
  if (c.params.zip words).any (x.argMustFault words) then
  if a == 0#64 then pure none else return some ⟨realtime, absolute, ← pinTimespec a⟩
  if arg == .value 0#64 then [] else errors
  if argNat words arg == 0 then 0 else (argNat words (arg + 1) - 16) / 4
  if c.call == .ioctl then [] else (c.params.zip args).flatMap fun x => x.1.refusals words x.2
  if c.locks.drains words then drainThenSend i c else sendAndReceive i c
  if isErrno a.result then some [] else admitIf (· == 4 * count) bytes.length (fdsIn bytes)
  if refused.isEmpty then allowed
  if x.1.isNull x.2 then pure (.value 0#64) else x.1.marshal words x.2 (x.1.buffer words x.2)
  if x.argMustFault words y then
  if x.fillsApart args arg && (written.isEmpty || !isErrno a.result) then
  if x.singleThreaded && !x.writesFiles then send
  if x.singleThreaded && !x.writesFiles then sendAndReceive i c allowed args
  if x.tasks.length == 1 then x else updateTask i (fun t => { t with exposed := true }) x
  let a ← fillingFreed x.mm (outputs args) (c.filled args) do
  let allowed := c.result.allows words
  let answers := (List.range items).map fun k => Buffer.mk (a + Bits.ofNat 64 (8 * k + 6)) 2 .write
  let apart := x.fillsApart args 1
  let args ← mapM marshal (c.params.zip words)
  let asked : CallView := ⟨argNat words, none, fun _ => none, fun _ => none⟩
  let asked := old.zipIdx.map fun x => if x.2 % 8 <ᵇ 6 then x.1 else 0#8
  let buffer := y.1.buffer words y.2
  let bytes := writtenFor args a arg
  let bytes ← request (.pinLoose x)
  let bytes ← request (.pinRead x)
  let c := drainFirst (sendAndReceive i row (result.allows []) (args.map .plain))
  let check := fun q => do
  let control := written.take (u64At (writtenFor args a (arg + 2)) 0).toNat
  let early := fun (a : SyscallReply) =>
  let excused := fun result => c.admits words args (fun _ => false) result
  let fits := fun result =>
  let fixed := x.spaceThreads.length == 1
  let free := (x.tasks.length == 1 && c.locks != .evenAlone) || c.locks == .ifSent
  let grows := (c.params.zip words).any fun y => x.unreached (y.1.buffer words y.2)
  let idle := uses.all fun use => x.tasks.length == 1 && (x.openFiles.names.get use.number).isNone
  let interrupted := askInterrupted i c.call allowed args
  let killed := do
  let old ← pinData ⟨a, 8 * items, .read⟩
  let old ← pinReadBuffer ⟨a, size, .write⟩
  let output := fun a arg => admitIf shows arg (fdsIn (writtenFor args a arg))
  let own := fun (r : U64 × Buffer) => r.1 == (x.task i).tid
  let place := ((args.take arg).filterMap (·.out)).length
  let placing := c.fds.placing x words args
  let promises := fun (y : State) =>
  let q := Request.syscall call (args.map (·.arg)) cut
  let q := Request.syscall call (args.map (·.arg)) true
  let ranges ← importIovec a pairs .write
  let refusals := if grows then EFAULT :: x.refusals else x.refusals
  let refused := c.refusals words (args.map (·.arg))
  let refused := x.partsOf buffer true
  let restore := changeMask i fun t => { t with blocked := t.savedMask.getD t.blocked }
  let result := fun (a : SyscallReply) => some (if isErrno a.result then [] else [a.result.toNat])
  let row := Signature.lockless call result []
  let row ← orUnmodelled (Signature.find call registers)
  let shows := fun arg => argNat words arg != 0 && x.fillsApart args arg
  let skipped := if c.call == .getdents64 then 7 else 0
  let table := x.fds
  let target := if c.call == .kill then words.getD 0 0#64 else 0#64
  let targets := args.filterMap (·.out)
  let time ← rereadTime a (← readNow a 16) (← anyBits 4).toNat
  let uses := fileUses i (view x ⟨0#64, [], none⟩) fixed (x.fillsApart args 1) c.call
  let valid := fun (new : List Byte) => (old.zip new).all fun x => keeps x.1 x.2
  let valid := fun bytes => shape.holds bytes
  let view := fun y a => Answered.mk y words (args.map (·.arg.contents))
  let word := leadingWord words args
  let words := c.words registers
  let written := writtenFor args a arg
  let x ← get
  let x ← get
  let x ← get
  let x ← get
  let y ← getMm
  marshalOut { outItems x 1 with valid := valid } (some x.size)
  match (← peek ⟨a, size, .read⟩).1 with
  match args[arg]?.map (·.arg) with
  maxResult : Option Nat
  minWritten : (result : Nat) → Nat
  modifyState (expectFaults i refused)
  modifyState (setSigpending i)
  notify (.ending none)
  ofWord (← c.interpret check).result
  ofWord (← row.perform i registers)
  out : Option OutBuffer
  p.needs && (arg == .fault || (arg == .value 0#64 && (p.buffer words 0#64).size != 0))
  pinIovecs a kind (if pairs ≤ᵇ UIO_MAXIOV then pairs else 0)
  pure (← askWorld d.request (fun _ => true) ready).isSome
  pure a.result
  pure bytes
  pure bytes
  pure ranges
  pure time
  pure ⟨.fault, none, most⟩
  pure ⟨.input ((← mapM copy ranges).flatMap fun bytes => bytes), none, most⟩
  pure ⟨.input asked, some (outAtLeast answers fun _ => 2 * items), some items⟩
  pure ⟨.input old, some ⟨[⟨a, size, .write⟩], fun _ => 0, false, valid⟩, most⟩
  pure ⟨.output (totalSize target.ranges), some target, most⟩
  pure ⟨negErrno EINTR, [], none⟩
  ranges : List Buffer
  request (.pin x)
  timespec : List Byte
  unmarshal args killed (← awaitReply q (wellFormedReply allowed args) fun _ => true)
  unmarshal args otherwise (← askWorld q (wellFormedReply allowed args) ready)
  unpinReads
  valid : List Byte → Bool
  when (!(x.start.toNat ≤ᵇ taskSize)) do demand ((← get).isUserAddress x.start)
  when (buffer.kind == .write && (← chance .partialWrite)) (havocAll (x.partsOf buffer false))
  when (x.writesFiles || !x.alone) (askEvenIfDying .abandon)
  when (← chance .partialWrite) (havocAll (outputs args))
  { x with expectedFaults := parts.map (fun r => ((x.task i).tid, r)) ++ x.expectedFaults }
  { y with expectedFaults := x.expectedFaults.filter own ++ y.expectedFaults.filter (!own ·) }
  | .always | .ifSent | .evenAlone => true
  | .atLeast arg =>
  | .bits mask => u64At bytes 0 &&& ~~~Bits.ofNat 64 mask == 0#64
  | .both one other => one.passes bytes && other.passes bytes
  | .checked check p =>
  | .closes first last =>
  | .cString => do return .plain (.input (← pinString a [] PATH_MAX))
  | .cString | .inStruct _ | .outStruct _ | .outPartial _ | .inout _ | .inSized _ | .outSizedBy _
  | .cString | .taskName => ⟨a, 8, .read⟩
  | .cString | .taskName | .inStruct _ | .inSized _ | .inArray _ | .inout _ | .pollfds _
  | .cutWith errors r => (forSignal result && errors.contains (errnoOf result))
  | .dirents => areDirents bytes bytes.length
  | .failsWith errors r =>
  | .fdSet _ => if arg == .fault then [(EFAULT, true)] else []
  | .fdSet arg =>
  | .fdSet arg => ⟨a, (argNat words arg + 63) / 64 * 8, .read⟩
  | .fills arg count file mark =>
  | .fills arg count file mark =>
  | .fixed bytes => bytes
  | .getsLimit arg => gettingFdLimit (writtenFor args · arg) c
  | .inArray extent => ⟨a, extent.bytes words, .read⟩
  | .inCounted _ => marshalIn pinData [x] (some x.size)
  | .inCounted _ | .outReceived _ => some x.size
  | .infallible _ => false
  | .infallible _ | .noWait _ => false
  | .infallible r => !isErrno result && r.allows words result
  | .inIovec arg => do
  | .inIovec arg | .outIovec arg | .outIovecPartial arg =>
  | .inout _ => marshalInout a x.size none fun _ _ => true
  | .inout _ => true
  | .inout extent => ⟨a, extent.bytes words, .write⟩
  | .input bytes => check.passes bytes
  | .input contents => contents
  | .inSized arg | .inCounted arg => ⟨a, argNat words arg, .read⟩
  | .inStruct _ | .inSized _ | .inArray _ => marshalIn pinReadBuffer [x] none
  | .inStruct bytes => ⟨a, bytes, .read⟩
  | .int | .long | .const _ | .flags _ | .null | .descriptor _ _ => pure (.value a)
  | .iovcnt arg => do
  | .iovcnt arg => ⟨words.getD arg 0#64, 16 * min 1 a.toNat, .read⟩
  | .items arg itemBytes => argNat words arg * itemBytes
  | .keeps | .uses | .writes | .getsMark | .getsAccess => c
  | .marks first last mark =>
  | .maxCount => pure ⟨.value a, none, some a.toNat⟩
  | .multipleOf unit => (u64At bytes 0).toNat % unit == 0
  | .never => false
  | .nodes arg => (argNat words arg + 62) / 64 * 8
  | .noWait r => !forSignal result && r.allows words result
  | .optional p => arg.unlessNull (p.refusals words arg)
  | .optional p | .perhaps p | .checked _ p => p.buffer words a
  | .optional p | .perhaps p | .checked _ p => p.isInout
  | .optional p | .perhaps p | .checked _ p => p.marshal words a x
  | .optional p | .perhaps p | .checked _ p => p.readsLate
  | .outChecked _ _ | .optional _ => true
  | .outChecked _ check =>
  | .outCounted _ _ | .outOrCount _ _ | .outShaped _ _ | .inIovec _ | .outIovec _ => some 0
  | .outCounted arg itemBytes => marshalOut (outItems x itemBytes) (some (argNat words arg))
  | .outCounted arg itemBytes | .outOrCount arg itemBytes =>
  | .outEvenOnError _ => marshalOut (outAtLeast [x] fun _ => x.size) none
  | .outEvenOnError _ | .pollfds _ | .fdSet _ | .outPartialSized _ | .inArray _
  | .outIovec arg => do
  | .outIovecPartial arg => do
  | .outOrCount arg itemBytes =>
  | .outPartial _ | .outPartialSized _ => marshalOut (outAtLeast [x] fun _ => 0) none
  | .outPartialSized arg | .outShaped arg _ | .outReceived arg => ⟨a, argNat words arg, .write⟩
  | .outReceived _ => marshalOut (outAtLeast [x] (min · x.size)) (some x.size)
  | .outShaped _ shape => marshalShaped x shape
  | .outSizedBy _ | .inCounted _ | .inIovec _ | .pollfds _ => true
  | .outSizedBy arg => do
  | .outStrings _ size =>
  | .outStrings count size => ⟨a, count * size, .write⟩
  | .outStruct _ => marshalOut (outWhole x fun _ => true) none
  | .outStruct _ | .outChecked _ _ | .outStrings _ _ | .outEvenOnError _ => true
  | .outStruct bytes | .outChecked bytes _ | .outEvenOnError bytes | .outPartial bytes =>
  | .part offset size check => check.passes ((bytes.drop offset).take size)
  | .passing check => isErrno result || check.passes result.toBytes
  | .perhaps p => (p.refusals words arg).map fun x => (x.1, false)
  | .perhaps p | .checked _ p => p.nullable
  | .pollfds arg => marshalPollfds a (argNat words arg)
  | .pollfds arg => ⟨a, 8 * argNat words arg, .read⟩
  | .range least most => least ≤ᵇ (u64At bytes 0).toNat && (u64At bytes 0).toNat ≤ᵇ most
  | .reads | .scatters => readingSignals i (argNat words 0) x (x.recordRoom args) c
  | .receives arg =>
  | .receives arg => admitIf (· != 0) (controlRoom words arg)
  | .replaces arg _ => admitIf (· != argNat words 0) (argNat words arg)
  | .replaces arg mark =>
  | .returns _ .copy _ => some ⟨some (argNat words 0), none, fun _ => none, result⟩
  | .returns _ .taken _ => some ⟨none, none, fun _ => none, fun a => (result a).filter (·.isEmpty)⟩
  | .returns _ file mark => some ⟨none, none, file.fresh word (mark.flags word), result⟩
  | .returns lowest file mark =>
  | .same arg => isErrno result || result.toNat == argNat words arg
  | .sameOrPages arg =>
  | .sent => signal == argNat words 1
  | .setsLimit => settingFdLimit (u64At (args.flatMap (·.arg.contents)) 0).toNat c
  | .sigpipe => signal == SIGPIPE
  | .sigpipeUnlessQuiet =>
  | .sigxfsz => signal == SIGXFSZ
  | .small => isErrno result || result.toNat <ᵇ 2 ^ 31
  | .string => bytes.getLast?.all (· == 0#8)
  | .succ left =>
  | .succ left => do
  | .succ left => do
  | .succ left => do
  | .taskName => do return .plain (.input (← pinString a [] 15))
  | .unlessProbe => argNat words 1 != 0
  | .unsigned => isErrno result || result.toNat <ᵇ 2 ^ 32
  | .value v => check.passes v.toBytes
  | .wide => true
  | .zero => bytes.isEmpty
  | .zero => isErrno result || result == 0#64
  | .zero => pure []
  | .zero => pure seen.reverse
  | .zero => pure time
  | [] => []
  | [] => pure ()
  | _ => []
  | _ => false
  | _ => false
  | _ => false
  | _ => false
  | _ => none
  | _ => none
  | _ => true
  | _ => true
  | _ => true
  | _ => words.getD arg 0#64
  | _ => ⟨a, 0, .read⟩
  | none => c
  | none => otherwise
  | none => pinRead a size
  | p => if p.lacks words arg then [(EFAULT, true)] else []
  | some (Arg.input bytes) => u64At bytes 0
  | some a => do
  | some bytes => pure bytes
  | some rule =>
  | x :: rest => do
  | x :: rest => { x with size := min count x.size } :: firstBytes (count - x.size) rest
  ⟨[x], fun _ => x.size, true, valid⟩
  ⟨[x], fun result => min (result * itemBytes) x.size, true, fun _ => true⟩
  ⟨ranges, least, false, fun _ => true⟩
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## Bad pointers -/
/-! ## Pinning -/
/-! ## Replies -/
/-! ## Time limits -/
/-! A world call as a stay in the kernel: pin the buffers, ask the world, store its reply. -/
/-- `keeps` relates the old and new values of each byte, so the pin is not loose. -/
/-- `x` is the buffer at `a`. -/
/-- A bad `inout` buffer must fault for reading too. Other buffers may be written before the call
/-- A bad buffer may have been written in part. -/
/-- A driver or server decides what `ioctl` needs. -/
/-- A lone thread's calls are not followed if they place no file and name none in `names`. -/
/-- A null pointer means no limit. -/
/-- A number, or the first word of what is read. -/
/-- A request that has no row and fills no buffer. `kept` must hold until the reply. -/
/-- A shared page may be mapped twice in the buffer. -/
/-- A thread with a signal due may ask the world to cut an interruptible call short. -/
/-- As many items as the result says, up to the size of the buffer. -/
/-- Ask and store the reply. Once the state is `ready`, `otherwise` may run instead. -/
/-- At least `least result` bytes on success. More may be written, even if the call fails. -/
/-- At most `left` entries. -/
/-- Buffers may be left half written. The call is over before other processes see the thread go. -/
/-- Control data shows nothing if it may be overwritten or comes with an error. -/
/-- Earlier stores reach memory before the request. The call may end before that, which shows as a
/-- Even an empty range must have a user address. -/
/-- In a dying process the reply may never come. -/
/-- Linux may copy the bytes one by one, in any order. -/
/-- Linux may read memory after the call has had an effect. -/
/-- Linux reads no pair if there are too many. Some vast numbers are left out. -/
/-- Loose pins, once all arguments are read. -/
/-- Marshal, pin, ask under all rules, and raise the signal of the reply. The stack may fail to grow
/-- Null is sent as a number. -/
/-- One argument, ready to send. -/
/-- Others may write the data meanwhile. The result is empty for output. -/
/-- Pages that fault must go on doing so (`expectedFaults`), and Linux may use the others. -/
/-- Pairs that name room to write, outside that room. -/
/-- Pass a call to the world by its row. An error in the reply ends the call. -/
/-- Read without a pin if `peek` can, so others may change the bytes before and after. -/
/-- The buffer of an argument, or the first word of a string or first pair. Empty for a length kept
/-- The call cannot succeed without the first byte of the buffer. -/
/-- The errors for an argument that Linux may refuse, and whether it must. -/
/-- The largest result if the buffer faults. Some files move no data, or ignore faults. -/
/-- The order of `drainThenSend` for another request, which only a failure ends early. -/
/-- The parts that fault, or the others. Linux gets no further than 2 GiB into the buffer. -/
/-- The reply keeps the rule, if that holds for such buffers. -/
/-- The rules about descriptors: the table, open files and promises. -/
/-- The seconds are not negative, and the nanoseconds are less than a second. -/
/-- The string without its final zero, or cut short. `seen` is the part before `a`, backwards. -/
/-- The world hears that the process is dying, and may still reply. If it does not, a call that
/-- Thread `i` expects the faults that it did in `x`. -/
/-- What the argument names to fill is in private memory that needs no more stack, and no other
/-- What the result promises, and the last byte of a longer output. `getdents64` skips up to seven
/-- Where the world may write, and how many bytes a successful result promises. -/
/-- Whether the time is up. The world keeps it. No reply is needed once the state is `ready`. -/
/-- Written whole if the call succeeds, and not at all if it fails. -/
@[expose] public section
abbrev askOr (call : Sysno) (allowed : U64 → Bool) (args : List Marshalled) (cut : Bool)
abbrev Marshalled.plain (arg : Arg) : Marshalled := ⟨arg, none, none⟩
abbrev Marshalled.value (v : U64) : Marshalled := .plain (.value v)
abbrev Param.isNull (p : Param) (a : U64) : Bool := p.nullable && a == 0#64
abbrev TimeLimit.request (d : TimeLimit) : Request := .timeout d.realtime d.absolute d.timespec
argument overlaps it. -/
bytes after a name. -/
def areDirents (bytes : List Byte) : (left : Nat) → Bool
def Arg.contents : Arg → List Byte
def Arg.unlessNull (arg : Arg) (errors : List (Errno × Bool)) : List (Errno × Bool) :=
def argNat (words : List U64) (arg : Nat) : Nat := (words.getD arg 0#64).toNat
def askInterrupted (i : Nat) (call : Sysno) (allowed : U64 → Bool) (args : List Marshalled) :
def askUninterruptibly (call : Sysno) (allowed : U64 → Bool) (args : List Marshalled) :
def askWhile (i : Nat) (call : Sysno) (result : Result) (kept : State → Bool) (args : List Arg) :
def attrsAround (i : Nat) (x : State) (call : Sysno) (words : List U64) (args : List Marshalled)
def Check.accepts (check : Check) : Arg → Bool
def Check.passes (bytes : List Byte) : Check → Bool
def controlRoom (words : List U64) (arg : Nat) : Nat :=
def demandUserStart (x : Buffer) : M Unit :=
def disjointFrom (a : U64) (size : Nat) (x : Buffer) : Bool :=
def drainFirst (c : M SyscallReply) : M SyscallReply := do
def drainThenSend (i : Nat) (c : Signature) (allowed : U64 → Bool) (args : List Marshalled) :
def expectAsIn (i : Nat) (x y : State) : State :=
def expectFaults (i : Nat) (parts : List Buffer) (x : State) : State :=
def expose (i : Nat) (x : State) : State :=
def Extent.bytes (words : List U64) : Extent → Nat
def external (i : Nat) (call : Sysno) (registers : List U64) : M U64 := do
def failOrSend (q : Request) (fails : q.Reply → Bool) (send : M (Option q.Reply)) :
def FdUse.around (i : Nat) (x : State) (words : List U64) (args : List Marshalled)
def FdUse.placing (x : State) (words : List U64) (args : List Marshalled) :
def filledFds (args : List Marshalled) (arg count : Nat) (a : SyscallReply) : Option (List Nat) :=
def firstBytes (count : Nat) : List Buffer → List Buffer
def forSignal (result : U64) : Bool :=
def importIovec (a : U64) (pairs : Nat) (kind : AccessKind) : M (List Buffer) := do
def importOutIovec (a : U64) (pairs : Nat) : M (List Buffer) := do
def keepingRule (x : State) (words : List U64) (args : List Marshalled) (c : M SyscallReply) :
def lastByte (ranges : List Buffer) : List Buffer :=
def lastReply (i : Nat) (call : Sysno) (allowed : U64 → Bool) (args : List Marshalled) :
def leadingWord (words : List U64) (args : List Marshalled) (arg : Nat) : U64 :=
def leaveJunk (x : State) (words : List U64) (y : Param × U64) : M Unit := do
def Locking.drains (words : List U64) : Locking → Bool
def marshalArg (words : List U64) (x : Param × U64) : M Marshalled :=
def marshalArgOrFault (i : Nat) (x : State) (words : List U64) (y : Param × U64) :
def marshalFault (i : Nat) (x : State) (buffer : Buffer) (most : Option Nat) : M Marshalled := do
def marshalIn (copy : Buffer → M (List Byte)) (ranges : List Buffer) (most : Option Nat) :
def marshalInout (a : U64) (size : Nat) (most : Option Nat) (keeps : Byte → Byte → Bool) :
def marshalOut (target : OutBuffer) (most : Option Nat) : M Marshalled :=
def marshalPollfds (a : U64) (items : Nat) : M Marshalled := do
def marshalShaped (x : Buffer) (shape : Shape) : M Marshalled := do
def outAtLeast (ranges : List Buffer) (least : (result : Nat) → Nat) : OutBuffer :=
def OutBuffer.fits (t : OutBuffer) (result : U64) (bytes : List Byte) : Bool :=
def outItems (x : Buffer) (itemBytes : Nat) : OutBuffer :=
def outputs (args : List Marshalled) : List Buffer := (args.filterMap (·.out)).flatMap (·.ranges)
def outWhole (x : Buffer) (valid : List Byte → Bool) : OutBuffer :=
def Param.buffer (words : List U64) (a : U64) : Param → Buffer
def Param.isInout : Param → Bool
def Param.lacks (p : Param) (words : List U64) (arg : Arg) : Bool :=
def Param.marshal (words : List U64) (a : U64) (x : Buffer) : Param → M Marshalled
def Param.mostAtFault (x : Buffer) : Param → Option Nat
def Param.needs : Param → Bool
def Param.nullable : Param → Bool
def Param.readsLate : Param → Bool
def Param.refusals (words : List U64) (arg : Arg) : Param → List (Errno × Bool)
def pinBuffer (x : Buffer) : M Unit := do
def pinData (x : Buffer) : M (List Byte) := do
def pinIovecs (a : U64) (kind : AccessKind) : (left : Nat) → M (List Buffer)
def pinOutputs (args : List Marshalled) : M Unit := forM (fun x => void (pinData x)) (outputs args)
def pinReadBuffer (x : Buffer) : M (List Byte) := do
def pinString (a : U64) (seen : List Byte) : (left : Nat) → M (List Byte)
def pinTimespec (a : U64) : M (List Byte) := do
def Raise.allows (words : List U64) (signal : Signo) : Raise → Bool
def readNow (a : U64) (size : Nat) : M (List Byte) := do
def readTimeLimit (realtime absolute : Bool) (a : U64) : M (Option TimeLimit) := do
def receivedFds (x : State) (args : List Marshalled) (arg : Nat) (a : SyscallReply) :
def replyWhenKilled (args : List Marshalled) : M SyscallReply := do
def rereadTime (a : U64) (time : List Byte) : (left : Nat) → M (List Byte)
def Result.allows (words : List U64) (result : U64) : Result → Bool
def Result.interruptible : Result → Bool
def Result.refusable : Result → Bool
def scatter (bytes : List Byte) : List Buffer → M Unit
def sendAndReceive (i : Nat) (c : Signature) (allowed : U64 → Bool) (args : List Marshalled) :
def Shape.holds (bytes : List Byte) : Shape → Bool
def Signature.admits (c : Signature) (words : List U64) (args : List Marshalled)
def Signature.ask (c : Signature) (i : Nat) (words : List U64) :
def Signature.filled (c : Signature) (args : List Marshalled) (a : SyscallReply) : List Buffer :=
def Signature.invoke (c : Signature) (i : Nat) (x : State) (words : List U64) (allowed : U64 → Bool)
def Signature.mayRaise (c : Signature) (words : List U64) (signal : Signo) : Bool :=
def Signature.onFiles (c : Signature) (i : Nat) (x : State) (words : List U64)
def Signature.onTable (c : Signature) (i : Nat) (x : State) (words : List U64)
def Signature.perform (c : Signature) (i : Nat) (registers : List U64) : M U64 := do
def Signature.refusals (c : Signature) (words : List U64) (args : List Arg) : List (Errno × Bool) :=
def Signature.words (c : Signature) (registers : List U64) : List U64 :=
def State.argMustFault (x : State) (words : List U64) (y : Param × U64) : Bool :=
def State.fillsApart (x : State) (args : List Marshalled) (arg : Nat) : Bool :=
def State.partsOf (x : State) (buffer : Buffer) (faults : Bool) : List Buffer :=
def State.recordRoom (x : State) (args : List Marshalled) : Option Nat :=
def totalSize (ranges : List Buffer) : Nat := (ranges.map (·.size)).sum
def unmarshal (args : List Marshalled) (otherwise : M SyscallReply) :
def validTimespec (time : List Byte) : Bool := !(u64At time 0).msb && (u64At time 8).toNat <ᵇ 10 ^ 9
def waitWithTimeout (d : TimeLimit) (ready : State → Bool) : M Bool := do
def wellFormedReply (allowed : U64 → Bool) (args : List Marshalled) (a : SyscallReply) : Bool :=
def writtenFor (args : List Marshalled) (a : SyscallReply) (arg : Nat) : List Byte :=
end X86.User.Linux
fails. -/
in memory. Lists of descriptors are read whole before they are written. -/
mapping that was ever writable needs no such order. -/
module
namespace X86.User.Linux
public import X86User.Linux.External.AttrUses
public import X86User.Linux.External.OpenFiles
public import X86User.Linux.External.Replies
public import X86User.Linux.External.Rows
public import X86User.Linux.External.SignalRecords
public import X86User.Linux.Mm.Freed
public import X86User.Linux.Mm.UserCopy
public import X86User.Linux.Signal.Pending
reply alone: a failure or, where `Locking` allows it, any result. A lone thread with no shared
structure Marshalled where
structure OutBuffer where
structure TimeLimit where
to a buffer. -/
waits under another mask may yet restore the old one. -/
