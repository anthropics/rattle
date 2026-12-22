

































































          .ask (.pinLoose ⟨start, count.toNat, .read⟩) fun bytes =>
          .ret a.result).bind (syscallReturn i u) := by
          [lentWord fd, sentBytes (bytes ++ []) count.toNat, lentWord count]).bind
          fun _ =>
          Resumed Q (returned u a.result) (holding after pending)) :
        (∀ number, a.signal = some number → goal.post after.trace (.killed number)) ∧
        fun a => (forM (raiseOnSelf i none) (a.signal.filter (writeRow.mayRaise [])).toList).bind
        P a y ∧ y.Intact S.linux (q.pinnedAfter (S.linux.space v.kernel) pins) := by
        true ↔ Sent size a)
        ∀ pending, (holding after pending).kernel.Plain i →
      && !sigismember (x.task i).blocked number) := by
      ((drainThenSend i writeRow anyResult
      ((raiseOnSelf i none number).bind fun _ => syscallReturn i u result) pins v := by
      ((Signature.invoke
      ((Signature.perform
      ((unlessGroupExit i).bind k) pins { v with kernel := y } := by
      (.ask (.send q fun x => x) fun _ => .ask (.receive q (admitIf fits) ready) k) pins v := by
      (a :: b :: c :: more)).bind k) [] v := by
      (by simpa [Signature.mayRaise, Raise.allows] using fatal) (dies _ raised) post
      (finish_wp plain granted (rest pending plain))
      (holding v (v.kernel.pending ++ [g])) := by
      (marshalArg [fd, start, count])).bind (syscallReturn i u) =
      (marshalArg [Param.int.truncate a, use.truncate b, c])).bind k) [] v) :
      (Sent bytes.length) v fun a after =>
      (taken_wp plain doomed granted dies)
      (toWord (exitGroup i (.exited ((u.gpr.get .rdi).slice 0 8)))).bind (syscallReturn i u) := by
      (use.buffer [Param.int.truncate a, use.truncate b, c] (use.truncate b)) = false)
      ({ Buffer.pin ⟨start, bytes.length, .read⟩ v.kernel.space with loose := true } :: pins) v) :
      .ask (.pinLoose ⟨start, size, .read⟩) fun bytes => .ret (sentBytes (bytes ++ []) size) := by
      0#64 ∧ (v.kernel.task i).robustList = 0#64) ∧ (v.kernel.task i).exposed = false := by
      [disposition, show stopSignals.contains number = false by obtain rfl | rfl := raised <;> rfl]
      [Param.int.truncate a, use.truncate b, c] (fun _ => true)
      dequeueSignal i (v.kernel.unblocked i) w.kernel := by
      exact kept
      exact rest
      fun _ => switchTo_alone (e ▸ plain.stores.2)⟩, ?_⟩
      handled]
      have reached := MmState.reached (Bool.and_eq_true_iff.1 grants).1
      if x.keepsSignal g then { x with pending := x.pending ++ [g] } else x := by
      KernelProg.bind_assoc]
      KernelProgWp f K W goal i Q (k (some a)) pins (v.answered i q a)) :
      KernelProgWp f S.linux W goal i Q ((unmarshal lent unmodelled (some a)).bind k) pins after) :
      KernelWp f K W goal i pins v q P →
      KernelWp f S.linux W goal i pins v q fun a y =>
      next.mono fun a y h => ih a h.2 h.1
      refine get_wp granted ?_
      Resumed Q { u with gpr := u.gpr.set .rax result } (holding v pending)) :
      setGroupExit (.killed number) (queueSignal g x) else queueSignal g (flushSignals [] x) := by
      show v.kernel.pages.space.lookup _ _ = _ from found]
      simp only [KernelReq.ranges, List.filter, reached]
      ThreadGroup.dying, dying]
      v := by
      { v with kernel := setGroupExit status { v.kernel with pending := pending } } := by
      ↔ Sent size ⟨result, [], raised⟩ := by
      ∨ (y = { x with pending := x.pending ++ [g] } ∧ x.Doomed i g)
      ∨ ∃ pending, y = { x with pending := pending } ∧ y.Plain i := by
      ⟨call, .wide, [Signature.fd needs, use, .long], locks, raises, fds⟩ i
      ⟨call, .wide, [Signature.fd needs, use, .long], locks, raises, fds⟩ i v.kernel
      ⟨granted, switchTo_kept rfl rfl rfl⟩ (doomed_wp plain granted dies)
      ⟨result, [], raised⟩ = true
    ((v.kernel.task i).clearChildTid =
    (alone : v.kernel.alone = true) (granted : v.Intact S.linux pins)
    (buffer : PointsTo v.kernel.space f v.mem .read start.toNat bytes)
    (buffer : PointsTo v.kernel.space f v.mem .read start.toNat bytes)
    (ends : (setGroupExit status v.kernel).groupExit = some final)
    (f : x.Inherits i fd.toNat) (found : x.Has i fd.toNat) :
    (found : v.kernel.Has i fd.toNat)
    (found : x.Has i fd.toNat) {args ask} :
    (free : ∀ w task, W.willMove w task = false) : W.Passive :=
    (fun g => isFor (x.task i).tid g && sigismember (x.unblocked i) g.signo) = [] :=
    (good : v.kernel.bufferMustFault
    (granted : v.Intact K pins) (tests : ∀ a, fits a = true ↔ Fits a)
    (granted : v.Intact S.linux pins) (dies : goal.post v.trace (.killed g.signo)) :
    (granted : v.Intact S.linux pins) (dies : goal.post v.trace status) :
    (h : PointsTo v.kernel.space f v.mem kind start.toNat bytes) :
    (k : β → KernelProg interface κ γ) : (m : KernelProg interface κ α) →
    (keeps : v.Keeps S.linux i { v with kernel := x } pins)
    (KernelProg.bind (if (false || (_ && MmState.bufferMustFault _ _ || false)) = true
    (m.bind g).bind k = m.bind fun a => (g a).bind k
    (other : (number.field 0 32 == Sysno.restart_syscall.number) = false)
    (P : q.Reply → View interface κ → Prop) : Prop where
    (passes : ∀ args, (v.kernel.task i).seccomp (number.field 0 32) args = none)
    (plain : v.kernel.Plain i) (granted : v.Intact S.linux pins)
    (plain : v.kernel.Plain i) (promised : v.kernel.space.lookup acc.kind la.toNat = some a)
    (post : goal.post v.trace (.exited ((u.gpr.get .rdi).slice 0 8))) :
    (post : goal.post v.trace final) :
    (post : goal.post v.trace status) :
    (post : Resumed Q u v) :
    (post : Resumed Q u v) : KernelProgWp f S.linux W goal i Q (exitToUser i u) pins v := by
    (post : Resumed Q { u with gpr := u.gpr.set .rax result } v) :
    (raised : number = SIGPIPE ∨ number = SIGXFSZ) (dies : goal.post v.trace (.killed number))
    (raised : number = SIGPIPE ∨ number = SIGXFSZ) :
    (rest : KernelProgWp f S.linux W goal i Q
    (rest : KernelProgWp f S.linux W goal i Q (k bytes)
    (rest : KernelProgWp f S.linux W goal i Q (k v.kernel) pins v) :
    (rest : KernelProgWp f S.linux W goal i Q (k v.kernel) pins { v with kernel := x }) :
    (rest : ∀ a after, Fits a → after.kernel = v.kernel → after.mem = v.mem → P a after →
    (rest : ∀ a, Fits a → P a (v.answered i q a) →
    (rest : ∀ pending, (holding v pending).kernel.Plain i →
    (setGroupExit status x).groupExit = some status := by
    (size : count.toNat = bytes.length)
    (slow : c.result.interruptible = true)
    (tests : ∀ a, wellFormedReply anyResult lent a = true ↔ Fits a)
    (unseen : v.kernel.exitObservable = false) (root : v.kernel.isRoot = true)
    (v : View interface State) : Prop :=
    (w : KernelProgWp f S.linux W goal i Q c pins v) :
    (w : KernelWp f S.linux W goal i pins v q P) : v.Grants S.linux q.ranges ∧
    (wellFormedReply anyResult [lentWord fd, sentBytes bytes size, lentWord count] a =
    (wp : KernelProgWp f S.linux W goal i Q (dispatch .any S i u) [] v) :
    (writeRow.invoke i x [fd, start, count] (fun _ => true)
    (x : Exchange W goal i (.syscall .write [.value fd, .input bytes, .value count] false)
    (x : Exchange W goal i (.syscall c.call (lent.map (·.arg)) false) Fits v P)
    (∀ a y, P a y → Q a y) → KernelWp f K W goal i pins v q Q
    (∃ pending, y = setGroupExit (.killed number) { x with pending := pending })
    [.sigpipe, .sigxfsz], .writes⟩
    admitIf fits a x = some y ↔ fits a = true ∧ x = y := by
    all_goals exact rest
    all_goals simp_all
    Bool.and_false, Bool.false_eq_true, if_false, if_true, pure, KernelProg.bind, kills]
    Bool.not_false, Bool.and_true, ↓reduceIte]
    case peek | rmw => exact w.elim
    case pinRead | pin | pinLoose | load | store =>
    case true => exact .inl ⟨_, rfl⟩
    cases e : x.disposition number <;> simp_all [keepsSignal, effectiveDisposition, g]
    cases found : v.kernel.tasks.find? (·.thread == i) <;> rw [found] at own
    cases now
    cases q
    dispatch .any S i u =
    e ▸ plain.noHandlers _
    exact (x.answered a fitting ⟨_, _, after, replies⟩).imp (⟨·, granted, id⟩) (rest a fitting)
    exact change_wp ((if_neg unspared).trans (sent.trans held)) ⟨granted, switchTo_kept rfl rfl rfl⟩
    exact ends
    exact incur_wp (v := ⟨_, _, _⟩) plain granted
    exact processEnd_wp plain.root bare.1.2 (ends_again dying) dies
    exact ⟨a, _, _, admitIf_some.2 ⟨(tests a).2 fitting, rfl⟩, replies⟩
    FdUse.closesOne, argNat, f.1, f.2, beq_eq_false_iff_ne.1 found, Signature.onFiles,
    FdUse.placing, fileUses, FileUse.reads, FileUse.writes, FileUse.moving, FileUse.onBody,
    FileUse.atStart, Answered.number, Answered.word]
    fun a y z fits replies => ((w.2 x reached).2.2 a y z fits replies).imp_right (k _ _)⟩⟩
    goal.allowed (v.answered i q a).trace ∧ P a (v.answered i q a)
    have fitting := (tests a).1 ok
    have once : isQueueable g = false := by obtain rfl | rfl := raised <;> rfl
    have own := plain.own
    have rest : KernelProgWp f S.linux W goal i Q (.ask q fun a => growingStack [] (k a)) pins v :=
    have unseen := plain.unseen
    have ⟨_, found, _⟩ := h.head
    have ⟨grants, next⟩ := KernelWp.intact granted w
    have ⟨raised, fatal⟩ := Option.filter_eq_some_iff.1 found
    held := List.forall_mem_append.2 ⟨plain.held, List.forall_mem_singleton.2 blocked⟩ }⟩)
    if_pos (by exact Bool.and_eq_true_iff.2 ⟨plain.root, plain.stores.2⟩)]
    KernelProgWp f K W goal i Q
    KernelProgWp f S.linux W goal i Q
    KernelProgWp f S.linux W goal i Q
    KernelProgWp f S.linux W goal i Q ((drainThenSend i c anyResult lent).bind k) pins v := by
    KernelProgWp f S.linux W goal i Q ((getModifyState g).bind k) pins v :=
    KernelProgWp f S.linux W goal i Q ((toWord (m.bind ofWord)).bind k) pins v
    KernelProgWp f S.linux W goal i Q (.ask (.pinLoose ⟨start, bytes.length, .read⟩) k) pins v := by
    KernelProgWp f S.linux W goal i Q (.exit (.thread (processEnd i status))) pins v := by
    KernelProgWp f S.linux W goal i Q (enter .any S i u (.fault (.pageFault la acc cause))) []
    KernelProgWp f S.linux W goal i Q (enter .any S i u .interrupt) [] v :=
    KernelProgWp f S.linux W goal i Q (exitGroup i status) pins v := by
    KernelProgWp f S.linux W goal i Q (get.bind k) pins v :=
    KernelProgWp f S.linux W goal i Q (growingStack [] c) pins v := by
    KernelProgWp f S.linux W goal i Q (m.bind k) pins v →
    KernelProgWp f S.linux W goal i Q (syscall .any S i u) [] v := by
    KernelProgWp f S.linux W goal i Q (syscall .any S i u) [] v := by
    KernelProgWp f S.linux W goal i Q (syscall .any S i u) [] v := by
    KernelProgWp f S.linux W goal i Q (syscallReturn i u result) pins
    KernelProgWp f S.linux W goal i Q (syscallReturn i u result) pins
    KernelProgWp f S.linux W goal i Q (syscallReturn i u result) pins v := by
    KernelReq.ranges, KernelReq.pinnedAfter, Pin.intact, Buffer.pin]
    let g : SigInfo := ⟨(x.task i).tid, false, number, some SI_USER, more, none⟩
    let y := postSignal g now x
    List.any_eq_false.2 fun g held => by simp [unblocked, inSet_not (plain.held g held)]⟩
    marshalIn pinData [⟨start, size, .read⟩] (some size) =
    obtain rfl | rfl := raised <;> nofun
    obtain rfl | rfl := raised <;> rfl
    plain.calm]
    plain.noSequences]
    refine .inr (.inl ⟨rfl, ⟨rfl, rfl⟩, rfl, ?_, ?_⟩)
    refine get_wp kept ?_
    refine ⟨⟨by simp [View.Intact, KernelReq.pinnedAfter],
    refine ⟨⟨by simp [View.Intact, KernelReq.pinnedAfter], id⟩, ?_⟩
    repeat' split
    rw [isFatal, plain.own]; simp [KernelTask.accepts, isFor, g]
    rw [State.exitObservable, plain.own] at unseen
    show y.spuriouslyWoken = [] from e ▸ plain.unwoken]
    sigismember (~~~set) number = false := by
    Signature.fdPromises, Signature.transferPromises, Signature.fd, Param.fdRefusal,
    simp [all, queueSignal, once]
    simp [arrive, stands, State.exiting, plain.alive]
    simp [dequeueForDelivery, going, all, next, kills, Option.filter, doomed.untimed, spendHandler,
    simp [free, isFor, doomed.own]
    simp [killDuringDump, State.dumping, plain.alive]
    simp [MmState.bufferMustFault, MmState.mustFault,
    simp [State.deliverable, State.unblocked, ThreadGroup.dying, alive, task]
    simp only
    simp only [KernelProg.bind, dying]
    simp only [KernelProg.bind, last, releaseThreadMemory, exitRobustList, bare, task,
    simp only [KernelProg.bind, show (removeTask i y).writesFiles = false from e ▸ bare.1.1]
    simp only [KernelProg.bind, State.deliveryFuel, Nat.add_right_comm _ 2, deliverLoop, void, bind,
    simp only [State.nextSignal, task, held, List.filter_append, plain.quiet]
    simp_all [State.mustDeliver, State.unblocked, isFor, doomed.own]
    simpa using unseen
    State.notFound, FdNeed.refusal, FdInfo.lacks, Param.goodFd, State.goodFd, Signature.success,
    subst e
    then _ else _) _) _ _
    Transfer ((g.set .rcx rcx).set .r11 r11) number fd start count :=
    unfold State.task at own
    unlessGroupExit, KernelProg.bind_assoc]
    v.Grants S.linux [⟨start, bytes.length, kind⟩] :=
    v.kernel.bufferMustFault ⟨start, bytes.length, kind⟩ = false := by
    W.describes w i q = true ∧ (goal.mayWait ∨ W.willReply w i q = true)
    wellFormedReply anyResult [lentWord fd, sentBytes bytes size, lentWord count]
    writeRow.onTable i x [fd, start, count] args ask = ask := by
    x.writesFiles = false ∧ x.alone = true := by
    {Fits : q.Reply → Prop} {fits : q.Reply → Bool}
    {Fits P}
    {k : Option q.Reply → KernelProg interface κ UserRegs}
    {pins : List Pin} {v : View interface κ} {P : q.Reply → View interface κ → Prop}
    {q : KernelReq interface κ} → {P Q : q.Ans → View interface κ → Prop} →
    {ready : κ → Bool} (x : Exchange W goal i q Fits v P) (waits : ready v.kernel = false)
    · obtain rfl | rfl := raised <;> simp_all [unblocked, sigismember, Bits.bit, g]
    · simp [← e, removeTask, setGroupExit, own, KernelTask.new]
    · simp_all [keepsSignal, effectiveDisposition, g]
    · simpa [← e, removeTask, setGroupExit, own] using List.find?_some found
    ∃ a, Fits a ∧ ∃ w', W.Replies w i q a w'
    ⟨w.1, fun seen same => k _ _ (w.2 seen same)⟩
    ⟨x.due w after, fun due => ?_, fun a _ _ fitting replies => ?_⟩⟩
  (Bool.and_true _).trans h.granted
  (v.asked i q).note (.reply i q a)
  all_goals grind
  answered : ∀ a, Fits a → (∃ w w', W.Reachable (v.asked i q).trace w ∧ W.Replies w i q a w') →
  asked : goal.allowed (v.asked i q).trace
  Bool.or_eq_false_iff.2 ⟨plain.going,
  case true =>
  cases bytes with
  cases found : a.signal.filter (writeRow.mayRaise []) with
  cases kept : x.keepsSignal g
  cases q <;> simp_all +contextual [KernelWp, View.Keeps, View.Intact, View.Grants, View.note,
  cases spared : x.isFatal g
  cases status <;> rfl
  cases y.mustDeliver i
  due : ∀ w, W.Reachable (v.asked i q).trace w →
  erw [good, Bool.and_false]
  erw [send_write low (plain.inherited _) found, size]
  exact (buffer.seen same).symm ▸ rest
  exact .inr (.inr ⟨_, rfl, { plain with
  exact fun _ _ => post ..
  exact lend_bytes low ▸ rfl
  exact List.any_eq_false.2 fun g held => by simp [unblocked, inSet_not (plain.held g held)]
  exact rest
  exact resume_wp plain granted post
  exact resume_wp plain rfl post
  exact unseen.1
  exact unseenEnd_wp plain.alive plain.unseen plain.root plain.stores.2 granted dies
  exact wp
  exact x.wp plain.calm granted tests fun a fitting => rest a _ fitting rfl rfl
  exact ⟨fun most => ⟨rfl, most⟩, fun sent => sent.most⟩
  exact ⟨id, post⟩
  exact ⟨id, post⟩
  exact ⟨id, post⟩
  generalize e : holding v (v.kernel.pending ++ [g]) = w
  generalize e : setGroupExit status { v.kernel with pending := pending } = y
  have alive : w.kernel.groupExit = none := e ▸ plain.alive
  have all : flushSignals [] x = x := by simp [flushSignals, List.filter_eq_self.2]
  have all : w.kernel.deliverable i true = v.kernel.unblocked i := by
  have bare : (v.kernel.writesFiles = false ∧ v.kernel.alone = true) ∧
  have blocked : sigismember (x.task i).blocked number = true := by
  have due : w.kernel.mustDeliver i = true := by
  have dying : y.groupExit = some status := by rw [← e, setGroupExit, plain.alive]; rfl
  have ends {k : State → M UserRegs} : KernelProgWp f S.linux W goal i Q
  have fatal : x.isFatal g = (x.keepsSignal g && x.disposition number == .kill
  have free := doomed.unblocked
  have going : w.kernel.stopped = false := e ▸ plain.going
  have granted := (grants_one (S := S) buffer).pin (pins := []) rfl
  have halts : x.disposition number ≠ .stop := by
  have handled := plain.noHandlers number
  have handled {set} : (dequeueSignal i set w.kernel).disposition g.signo ≠ .handle :=
  have held : w.kernel.pending = v.kernel.pending ++ [g] := e ▸ rfl
  have kept : View.Intact S.linux { v with kernel := y } pins := e ▸ granted
  have kept : w.Intact S.linux pins := e ▸ granted
  have kills : w.kernel.effectiveDisposition g.signo = .kill := e ▸ doomed.kills
  have last : (removeTask i y).tasks.isEmpty = true := by
  have named : x.tasks.find? (·.tid == g.target) = some (x.task i) := by rw [plain.own]; simp [g]
  have next : w.kernel.nextSignal i (v.kernel.unblocked i) = some g := by
  have queued : queueSignal g (flushSignals [] x) =
  have result : y = if x.isFatal g && (now || false) then
  have sent {g a now} : arrive g now a v.kernel = pick g v.kernel (postSignal g a v.kernel) := by
  have stands {g now} : killDuringDump g now v.kernel = v.kernel := by
  have taken : dequeueForDelivery i true w.kernel =
  have task : w.kernel.task i = v.kernel.task i := e ▸ rfl
  have task : y.task i = v.kernel.task i := e ▸ rfl
  have unseen := plain.unseen
  have unspared {a b c} : ¬([SIGKILL, SIGSTOP].contains number && a && b && c) = true := by
  induction c generalizing pins v with
  intro g y
  kills : x.effectiveDisposition g.signo = .kill
  List.filter_eq_nil_iff.2 fun g held => by simp [unblocked, inSet_not (plain.held g held)]
  low : start.toNat ≤ taskSize
  most : isErrno a.result = true ∨ a.result.toNat ≤ size
  obtain ⟨number, rfl, rfl, rfl, low⟩ := t
  obtain ⟨pending, doomed⟩ | ⟨held, doomed⟩ | ⟨pending, held, plain⟩ := plain.post raised
  offered : ∀ w, W.Reachable (v.asked i q).trace w → W.willReply w i q = true →
  outputs : a.outputs = []
  own : g.target = (x.task i).tid ∧ g.processDirected = false
  rax : g.get .rax = number
  rdi : Param.int.truncate (g.get .rdi) = fd
  rdx : g.get .rdx = count
  refine borrow_wp buffer ?_
  refine change_wp (if_pos (beq_iff_eq.2 plain.single)) ⟨granted, id⟩ ?_
  refine change_wp rfl ⟨granted, id⟩ ?_
  refine change_wp rfl ⟨rfl, id⟩ ?_
  refine change_wp taken ⟨kept, switchTo_kept rfl rfl rfl⟩ ?_
  refine get_wp granted (get_wp granted fun _ _ _ _ => ?_)
  refine get_wp granted ?_
  refine get_wp granted ?_
  refine get_wp granted ?_
  refine get_wp kept ?_
  refine get_wp kept ?_
  refine get_wp kept ?_
  refine get_wp kept fun _ _ => ?_
  refine get_wp rfl ?_
  refine get_wp rfl ?_
  refine get_wp rfl ?_
  refine handOver_wp plain granted rfl x fits_sent ?_
  refine systemCall_wp number plain.unfiltered.2 rfl ?_
  refine systemCall_wp t.rax plain.unfiltered.1 rfl ?_
  refine toWord_wp (perform_wp (use := .inCounted 2) (size ▸ refuses_held buffer :) ?_)
  refine ⟨grants_one buffer, fun seen same => ?_⟩
  refine ⟨⟨x.asked, granted, id⟩, waits, fun w after =>
  resume_wp plain rfl post
  rfl
  rfl
  rintro a ⟨_, _, _⟩ _ rfl rfl ⟨dies, post⟩
  rsi : g.get .rsi = start
  rw [all] at queued result
  rw [Bool.and_true, Bool.or_eq_true, leb_iff]
  rw [dispatch, callNumber, number]
  rw [dispatch, callNumber, number]
  rw [dispatch_exitGroup number]
  rw [KernelProgWp, processEnd,
  rw [KernelProgWp, processEnd, if_pos (by exact Bool.and_eq_true_iff.2 ⟨root, alone⟩)]
  rw [KernelProgWp, processEnd, root, alone, ends]
  rw [List.append_nil, KernelProg.bind_assoc]
  rw [ofWord]
  rw [promised]
  rw [result, queued]
  rw [setGroupExit, dying]
  rw [View.loc, Buffer.loc_eq]
  show ((((marshalIn pinData [⟨start, _, _⟩] _).bind _).bind _).bind _).bind _ = _
  show (isErrno result || (result.toNat ≤ᵇ size && true)) = true ↔ _
  show KernelProgWp _ _ _ _ _ _
  show KernelProgWp _ _ _ _ _ _ (((forM _ (Option.toList _)).bind _).bind _) _ _
  show KernelProgWp _ _ _ _ _ _ (.exit (.thread _)) _ _
  show KernelProgWp _ _ _ _ _ _ (.exit (.thread _)) _ _
  simp [admitIf]
  simp [Signature.onTable, FdUse.around, keepingPromises,
  simp [State.singleThreaded, plain.single, (Bool.and_eq_true_iff.1 plain.stores.2).1]
  simp only [alive, pure, KernelProg.bind]
  simp only [callNumber, rax, other, passes]
  simp only [exitOrDeliver, refreshRseq, plain.noSequences, plain.uncut, plain.idle, plain.unwoken,
  simp only [exitOrDeliver, refreshRseq, task, plain.noSequences, plain.uncut,
  simp only [exitOrDeliver, refreshRseq, task, plain.noSequences, plain.uncut, due]
  simp only [going, all, next, checkTimer, lookUpAction, doomed.untimed, Option.isSome,
  simp only [KernelProg.bind, plain.singleThreaded, plain.stores.1, sendAndReceive, slow,
  simp only [KernelProg.bind, plain.uncut]
  simp only [KernelProg.bind, pure, plain.alive, returnLive, refreshRseq,
  simp only [KernelProg.bind, State.deliveryFuel, Nat.add_right_comm _ 2, deliverLoop, void, bind,
  simp only [KernelProg.bind, ThreadGroup.dying, plain.alive, plain.unseen]
  simp only [marshalIn, mapM, pinData, demandUserStart, (leb_iff ..).2 low]
  simp only [signalPending, ThreadGroup.dying, plain.alive, plain.going, plain.uncut]
  simp only [Signature.invoke, unwatched_write f found]
  simp only [State.exitObservable, Bool.or_eq_false_iff, Bool.not_eq_false'] at unseen
  simp only [ThreadGroup.dying, alive, unseen]
  simp_all [sigismember, Bits.bit]
  split
  subst e
  unblocked : sigismember (x.unblocked i) g.signo = true
  untimed : timerOf g = none
  v.note (.request i q)
  { v with kernel.pending := pending }
  {pins : List Pin} {S : Scope}
  | .ask _ _, _, _, w => KernelWp.mono w fun _ _ => toWord_wp
  | .ask q rest => congrArg (KernelProg.ask q) (funext fun a => bind_assoc g k (rest a))
  | .choose _, _, _, w, k => fun a allowed => k _ _ (w a allowed)
  | .exit (.fail _), _, _, w => w.elim
  | .exit (.thread _), _, _, w | .exit .unmodelled, _, _, w => w
  | .flushCode _, _, _, w, k => k _ _ w
  | .getModify _, _, _, w, k | .pin _, _, _, w, k | .block _, _, _, w, k | .fork _, _, _, w, k
  | .load .., _, _, w, k => ⟨w.1, fun seen same => ⟨(w.2 seen same).1, k _ _ (w.2 seen same).2⟩⟩
  | .notify _, _, _, w, k | .send .., _, _, w, k => ⟨w.1, k _ _ w.2⟩
  | .peek _, _, _, w, _ | .rmw .., _, _, w, _ | .spawn .., _, _, w, _ | .exec .., _, _, w, _ => w
  | .pinRead _, _, _, w, k | .pinLoose _, _, _, w, k =>
  | .receive .., _, _, w, k => ⟨w.1, fun x reached => ⟨(w.2 x reached).1, (w.2 x reached).2.1,
  | .ret _ | .exit _ => rfl
  | .ret _, _, _, w => by rw [KernelProg.bind, toWord_ofWord]; exact w
  | .scanNonzero .., _, _, w, k => fun used => ⟨(w used).1, k _ _ (w used).2⟩
  | .store .., _, _, w, k => ⟨w.1, w.2.1, k _ _ w.2.2⟩
  | .unpin _, _, _, w, k | .drain, _, _, w, k | .drainOther _, _, _, w, k
  | ask q k ih =>
  | cons =>
  | nil => rfl
  | none => exact finish_wp (v := ⟨_, _, _⟩) plain granted (post _ plain)
  | ret | exit => exact w
  | some number =>
  | ⟨_, [], _⟩ => fits_nothing
  | ⟨_, _ :: _, _⟩ => ⟨nofun, fun sent => nomatch sent.outputs⟩
  · cases y.signalPending i <;> exact ends
  · exact .inr (.inr ⟨x.pending, by simp [fatal, kept], by simpa [fatal, kept] using plain⟩)
  · exact change_wp ((if_neg unspared).trans (sent.trans doomed))
  · exact change_wp ((if_neg unspared).trans (sent.trans held)) ⟨granted, switchTo_kept rfl rfl rfl⟩
  · exact congrArg KernelProg.ret (by simp [negErrno, errnoOf, -BitVec.toNat_neg])
  · have ⟨a, fitting, _, replies⟩ := x.offered w after due
  · obtain ⟨ok, rfl⟩ := admitIf_some.1 fitting
  · refine get_wp kept fun _ _ => ?_
  · rfl
  · rw [held] at plain
  ∀ junk, Q (clobber u junk) v
  ⟨.write, .wide, [Signature.fd .writable, .inCounted 2, .long], .always,
  ⟨fun _ _ _ _ => still _ _ _ _, fun _ _ owes => nomatch owes.symm.trans (free _ _)⟩
  ⟨new ▸ keeps, new ▸ rest⟩
  ⟨t.rax, t.rdi, t.rsi, t.rdx, t.low⟩
  ⟨⟨granted, id⟩, rest⟩
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## `write` -/
/-! ## A request and its reply -/
/-! ## Going back -/
/-! ## System calls -/
/-! Rules for stays in Linux: going back to the program, `exit_group` and `write`. -/
/-- `Q` holds whatever became of the state that `clobberOnReturn` may change. -/
/-- A call with one buffer, which does not fault. -/
/-- A word that is turned into a failure and back is returned as it was. -/
/-- It is right to ask `q`, and `P` follows each reply that fits. -/
/-- PIPE and XFSZ are fatal now or when taken, dropped or held back. -/
/-- The registers of `read` and `write`. -/
/-- The stack does not grow for a call whose buffers are promised. -/
/-- The thread has a signal of its own to take, which kills. -/
@[expose] public section
abbrev writeRow : Signature :=
def anyResult (_ : U64) : Bool := true
def holding (v : View interface State) (pending : List SigInfo) : View interface State :=
def lentWord (w : U64) : Marshalled := ⟨.value w, none, none⟩
def Resumed (Q : UserRegs → View interface State → Prop) (u : UserRegs)
def returned (u : UserRegs) (result : U64) : UserRegs := { u with gpr := u.gpr.set .rax result }
def sentBytes (bytes : List Byte) (most : Nat) : Marshalled := ⟨.input bytes, none, some most⟩
def View.answered (v : View interface κ) (i : Nat) (q : Request) (a : q.Reply) : View interface κ :=
def View.asked (v : View interface κ) (i : Nat) (q : Request) : View interface κ :=
end Linux
end X86.User
module
namespace Linux
namespace X86.User
open Linux
public import X86Demo.ProofInfra.Program
public import X86Demo.ProofInfra.Proofs.Current
public import X86Demo.ProofInfra.Proofs.Holds
structure Exchange (q : Request) (Fits : q.Reply → Prop) (v : View interface κ)
structure Sent (size : Nat) (a : SyscallReply) : Prop where
structure State.Doomed (x : State) (i : Nat) (g : SigInfo) : Prop where
structure Transfer (g : Table Gpr U64) (number fd start count : U64) : Prop where
theorem admitIf_some {α : Type} {fits : α → Bool} {a} {x y : κ} :
theorem borrow_wp {k : List Byte → M UserRegs}
theorem change_wp {g : State → State} {k : State → M UserRegs} {x : State} (new : g v.kernel = x)
theorem dispatch_exitGroup (number : u.gpr.get .rax = 231#64) :
theorem doomed_wp {result status pending} (plain : v.kernel.Plain i)
theorem ends_again {x : State} {status} (dying : x.groupExit = some status) :
theorem Exchange.wp {K : Kernel interface κ} {Q : UserRegs → View interface κ → Prop} {q : Request}
theorem exitGroup_wp (plain : v.kernel.Plain i) (number : u.gpr.get .rax = 231#64)
theorem finish_wp {result} (plain : v.kernel.Plain i) (granted : v.Intact S.linux pins)
theorem fits_nothing {size raised} {result : U64} :
theorem fits_sent {size : Nat} : (a : SyscallReply) →
theorem get_wp {k : State → M UserRegs} (granted : v.Intact S.linux pins)
theorem grants_one {kind : AccessKind}
theorem handOver_wp {c : Signature} {lent : List Marshalled} {k : SyscallReply → M UserRegs}
theorem incur_wp {number result} (plain : v.kernel.Plain i) (granted : v.Intact S.linux pins)
theorem inSet_not {set : U64} {number} (held : sigismember set number = true) :
theorem interrupt_wp (plain : v.kernel.Plain i) (post : Resumed Q u v) :
theorem KernelProg.bind_assoc {α β γ : Type} (g : α → KernelProg interface κ β)
theorem KernelWp.intact {q P} (granted : v.Intact S.linux pins)
theorem KernelWp.mono {K : Kernel interface κ} {pins v} :
theorem lend_bytes {size : Nat} (low : start.toNat ≤ taskSize) :
theorem pageFault_wp {la : U64} {acc : Access} {cause : PageFaultCause} {a : PAddr}
theorem paging_wp {c} (granted : v.Intact S.linux pins)
theorem perform_wp {call needs use locks raises fds} {k : U64 → M UserRegs} {a b c : U64} {more}
theorem processEnd_wp {status final} (root : v.kernel.isRoot = true) (alone : v.kernel.alone = true)
theorem refuses_held {kind} (h : PointsTo v.kernel.space f v.mem kind start.toNat bytes) :
theorem resume_wp (plain : v.kernel.Plain i) (granted : v.Intact S.linux pins)
theorem send_write {x : State} (low : start.toNat ≤ taskSize)
theorem State.Plain.calm {x : State} (plain : x.Plain i) : x.signalPending i = false := by
theorem State.Plain.idle {x : State} (plain : x.Plain i) : x.mustDeliver i = false :=
theorem State.Plain.post {x : State} {number more now} (plain : x.Plain i)
theorem State.Plain.quiet {x : State} (plain : x.Plain i) : x.pending.filter
theorem State.Plain.singleThreaded {x : State} (plain : x.Plain i) : x.singleThreaded = true := by
theorem State.Plain.stores {x : State} (plain : x.Plain i) :
theorem systemCall_wp {number : U64} (rax : u.gpr.get .rax = number)
theorem taken_wp {result g} (plain : v.kernel.Plain i) (doomed : v.kernel.Doomed i g)
theorem toWord_ofWord {result} : toWord (ofWord result) = .ret result := by
theorem toWord_wp {k : U64 → M UserRegs} : {m : M U64} → ∀ {pins v},
theorem Transfer.entered {g number} (t : Transfer g number fd start count) (rcx r11 : U64) :
theorem unseenEnd_wp {status} (alive : v.kernel.groupExit = none)
theorem unwatched_write {x : State} (f : x.Inherits i fd.toNat)
theorem World.Passive.of_still (still : ∀ w task a w', ¬ W.Moves w task a w')
theorem write_wp (t : Transfer u.gpr 1#64 fd start count) (plain : v.kernel.Plain i)
variable (W goal i) in
variable {fd start count : U64} {bytes : List Byte}
variable {Q : UserRegs → View interface State → Prop} {u : UserRegs} {v : View interface State}
variable {κ ω : Type} {f : Footprint} {W : World interface ω} {goal : TraceSpec interface} {i : Nat}
