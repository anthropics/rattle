










































































































        simp_all [settled, test]
        u.conditions.contains (.lengthIn [firstLength v]))) &&
      (b → s.head.modrm = some m ∨ cs.any (readsModrm false) → s'.head.modrm = some m) := by
      (E.contains .broadcast || (broadcastBytes v.tuple).isNone)) &&
      (E.contains .operand || v.conditions.any fun c => (regBits c).isSome && (rmBits c).isSome))
      (fun sib => { f.writing 0 w.d sib with dispUnit := dispScale w.h w.v.tuple }) f.rm).map
      (isBytes v.tuple || !E.contains .loose && (E.contains .length && v.encoding != .legacy ||
      (modrmBytes f.reg.number) := by
      (s.head.modrm = some m ∨ readsModrm false c → s'.head.modrm = some m) := by
      (v.conditions.findSome? regBits).isSome &&
      (·.resolve_right (by cases c <;> simp_all [readsModrm]))⟩
      0xC0 + 8 * digitOf v + ((rmOf v).getD (.reg (.plain 0))).register.number == n
      Bits.field (n := 11) (a ++ m) 0 3 = m.field 0 3 := by
      byLine s = .invalid ∧ ∀ m, byLine (withModrm s m) = .invalid := by
      cases c <;> cases reg
      cases q
      exact ⟨_, rfl, _, _, _, _, y.select fun r => z rfl (.inr r), e₃⟩
      f.rm = .reg (.plain n)) := by
      firstFit (linesAt s.head.opcodeKey s.head.encoding) (withModrm s m) := byLine_eq _
      firstFit cands { s with head.modrm := some m } := by
      flag_le fun x => by rcases t.modrm with m | m <;> simp_all
      fun _ => this⟩
      h.opcodeKey % 256 = h.opcode.toNat := by
      have := (k.kind (k.formed.1 m) l).2
      lengths.contains (firstLength v) && lengths.all ((firstLength v).code ≤ᵇ ·.code))
      Nat.le_trans room len⟩ e
      obtain ⟨_, e₃, _, _, q⟩ := e₂
      operandBytes (16 * 2 ^ w.h.ll.toNat) w.v.tuple := by
      Option.getD_some,
      recorded_fields, c, Option.map_some, modrmBytes, form, rm, digit, byte_fields]
      run x.2 s bs = some ((i, s'), bs') := by
      run_mayReject, -Bool.or_eq_true] at e₁
      simp [Form.head, k.encoding, e]
      simp [Form.writing, e, Bits.field, Bits.slice, Bits.zext, c, modrmBytes, flag]; omega
      simp only [Form.head, Bool.or_eq_true, List.any_eq_true]; exact .inr ⟨_, m, e⟩
      simp_all [lengthOf]
      split at m
      v.conditions.contains (.mandatory (prefixIn v.conditions))) &&
      · cases m
      · exact (List.mem_cons.1 m).elim (· ▸ ‹_›) (ih e)
      · exact absurd (k.formed.2 op) (k.fixed m).2.1
      · have := k.settles _ m; have := w.holds (.digit ‹_›); have := k.digit_eq
      ← Decidable.imp_iff_not_or] using g.1
      ∃ g : Byte → Choice, amdChoice s = .next fun m => .ret (g m, withModrm s m) := by
      ⟨d, h, .unscaled, none, h.setFields⟩ bs = some ((i, s'), bs') := by
      ⟨if w.v.conditions.any (readsModrm false) then .modrm else .start, 0⟩ s bs →
      ⟨if x.1.conditions.any (readsModrm false) then .modrm else .start, 0⟩ s bs ∧
    (!E.contains .isReg || u.conditions.contains .register)
    (!E.contains .memory ||
    (!E.contains .recorded || !E.contains .loose && !E.contains .reg &&
    (!E.contains .rep || v.encoding == .legacy && !v.conditions.any isPrefix) &&
    (!E.contains .rounding || E.contains .operand && !E.contains .loose) &&
    (!E.contains .split || !E.contains .rep &&
    (!E.contains .vexOnly || u.encoding != .evex) &&
    ((f.head w.d).prefix3E → w.h.prefix3E ∧ w.h.seg.getD .ds = .ds) := by
    ((f.head w.d).rep ≠ .none → w.h.rep ≠ .none) := by
    (.broadcast ∈ E ∨ broadcastBytes w.v.tuple = none)
    (.broadcast ∉ E → f.operands.broadcast = false) ∧
    (.length ∈ E → w.h.encoding ≠ .legacy → f.operands.length.isSome) := by
    (.notReg ∈ E → f.operands.rm.any (·.isMemory)) ∧
    (.operand ∈ E ∨ ∃ c ∈ f.variant.conditions, (regBits c).isSome ∧ (rmBits c).isSome)
    (.recorded ∉ E → f.operands.recorded = none) :=
    (.rep ∉ E → f.operands.rep = none) ∧ (.rounding ∉ E → f.operands.rounding = none) ∧
    (a.w → b.w) ∧ (a.evexB → b.evexB) ∧ (a.nd → b.nd)
    (broadcastBytes t).all scales.contains
    (d.is64Bit = false → h.v4 = 0) ∧ ∃ s' bs', run (firstFit (linesAt h.opcodeKey h.encoding))
    (e : decodeBytes d bs = some i) : ∃ f ∈ forms i, (f.bytes 0 d).isSome := by
    (e : List.find? (fun a => p (g a)) l = some x)
    (e : run (allHold cs) s bs = some ((b, s'), bs')) :
    (e : run (firstFit cands) s bs = some ((i, s'), bs')) :
    (e : run c.holds s bs = some ((b, s'), bs')) :
    (E.contains .operand || (rmOf v).isNone || u.conditions.any (readsModrm false)) &&
    (E.contains .operand || w.v.conditions.any (readsModrm false) → seen) →
    (f.head w.d).mandatory = w.h.mandatory := by
    (f.operands.rm.any (·.isMemory) → .memory ∈ E) ∧
    (f.rm = .inOpcode (.plain 0) ∨ rmOf f.variant = some f.rm ∧ ∃ n < 8,
    (h : ∀ w, Picks w first count us → Gets w E read fun i o => Done w E (forms i) o)
    (h.mandatory = .p66 → h.prefix66) ∧ h.mandatory.rep = h.rep := by
    (k : us.all (allows E)) : Covers forms ⟨first, count, us, read⟩ := by
    (m : b ∈ (l.map g).takeWhile (· != g x)) : p b = false := by
    (m : r.needsRex → f.reg.needsRex ∨ f.rm.register.needsRex) : r.fits w.d (f.head w.d) := by
    (m >>= k) s = (m s).bind fun x => k x.1 x.2 := rfl
    (ok : Ok w E o n) : Fits w E ⟨code, v, o⟩ n := by
    (prefixIn_mem _).elim (.inr <| k.pre ·) (.inl ·.1)
    (rmBytes w.d.is64Bit (f.operands.addressSize.getD w.d.mode.codeSize)
    (room : headLength w.h + flag seen + n ≤ maxLength) : (f.bytes 0 w.d).isSome := by
    (s : E.contains .operand || w.v.conditions.any (readsModrm false) → seen)
    (v.conditions.findSome? regBits).getD (.plain 0) = .plain (digitOf v) := by
    .lengthIn [firstLength f.variant] ∈ w.v.conditions)) ∧
    .mandatory (prefixIn cs) ∈ cs ∨ prefixIn cs = .np ∧ ∀ p, .mandatory p ∉ cs := by
    all_goals simp [a, rmBytes, modrmBytes, flag]; omega
    Allows w E ⟨if b then .modrm else .start, 0⟩ := by
    At d h m u ⟨if b then .modrm else .start, 0⟩ { s with tuple := u } bs := by
    At w.d w.h w.m w.v.tuple
    b = cs.all (test d h m) ∧ At d h m t ⟨.start, 0⟩ s' bs' ∧
    b = test d h m c ∧ At d h m t ⟨.start, 0⟩ s' bs' ∧
    Bits.field (n := 11) (a ++ m) 6 2 = m.field 6 2 ∧
    Bool.and_eq_true, List.all_eq_true, List.forall_mem_cons]
    byLine s = .next (fun m => byLine (withModrm s m)) ∨
    cases a : f.operands.noTrack <;> cases b : f.operands.seg <;> cases all <;> grind
    cases a : f.operands.rounding <;> cases b : f.operands.length <;> simp_all
    cases a : f.rm <;> simp_all [RmField.isMemory, RmField.isRegister]
    cases b
    cases b <;> simp_all [wAllows, setsW] <;> grind
    cases broadcastBytes w.v.tuple <;> simp
    cases f.rm <;> simp [RmField.bare, RmField.isMemory, RmField.isRegister]; omega
    cases k : test d h m c <;> simp only [k] at e₂
    cases q
    cases x : w.h.prefix66 <;> cases y : w.h.pp <;> cases z <;> simp_all [MandatoryPrefix.rep]
    cases x <;> simp_all [Need.never, Granted]
    dispScale (f.head w.d) f.variant.tuple = dispScale w.h w.v.tuple := by
    Done w E (entry rows o) o := by
    e.imp (t.legacy · |>.1) (t.map4 · |>.2)
    exact .inr ⟨rfl, fun _ => rfl⟩
    exact congrArg _ (Nat.mod_eq_of_lt lt)
    exact k.ok.addr s a (by simpa using b)
    exact ⟨(x _ e).fits, (x _ e).base, (x _ e).index, (x _ e).vector, rfl, rfl⟩
    exact ⟨by rw [test_free (m := m) (by simpa using r), x.1, x.2]; cases c <;> rfl, x,
    exact ⟨by rw [y.1, y.2]; cases c <;> rfl, ⟨y.1, y.2, y.3, fun _ => y.4 nofun, .inl this, y.6⟩,
    f.length = firstLength f.variant ∧ ¬(.length ∈ E ∧ w.h.encoding ≠ .legacy) := by
    f.rm.base = f.operands.rm.bind (·.base) ∧ f.rm.isMemory = f.operands.rm.any (·.isMemory) := by
    f.rm.isMemory ∧ w.h.evexB ∧ (broadcastBytes w.v.tuple).isSome := by
    f.rm.isRegister = (w.m.field 6 2 == 3) ∧ f.rm.isMemory = !(w.m.field 6 2 == 3) := by
    f.shownLength = firstLength f.variant ∧ ¬(.length ∈ E ∧ w.h.encoding ≠ .legacy) := by
    firstFit cands s = .next fun m =>
    flag_le (by grind)
    fun _ _ => by cases b <;> rfl, fun x => eq_of_beq (w.holds _ (a.2 (by simpa using x)))⟩
    fun e => w.holds .rex2 (by simpa [settled] using k.settles _ e)
    fun r x => k.regFits x.1 (by simp [x.2.2.2.2])
    fun x => ⟨(l x).1.1.1, (l x).1.2, (l x).2⟩, only, ok⟩
    generalize (w.d.allSegments || !w.d.is64Bit) = all at *
    grind
    grind
    grind
    have : lengthOf w.h w.m = w.h.ll.toNat := by
    have : setsW (.w b) → (f.head w.d).w := fun e => by
    have : w.h.encoding = .legacy → (f.head w.d).pp = .np := fun e => by
    have := k.length; have := w.holds (.lengthIn [firstLength f.variant])
    have := k.prefixes
    have := k.rounded
    have := k.seen; have := k.marks.1
    have := k.settles c m
    have := k.shown; have := k.encoding; have := @code_inj f.shownLength .v512; grind
    have := k.wide
    have := t.r; have := t.x; have := t.b; have := t.x4; have := t.v4
    have := t.room
    have := w.parsed.valid
    have := y.modrm.resolve_right nofun
    have digit : f.reg.number % 8 = w.m.field 3 3 := by
    headLength w.h + flag seen + n ≤ maxLength → ∃ f ∈ fs, (f.bytes 0 w.d).isSome
    if_true, if_false, Bool.false_eq_true]
    intro b z; have := ll b; apply BitVec.eq_of_toNat_eq; simp_all [Bits.toNat]
    intro e r; simp_all [headValid, escapeValid]
    intro r; cases r <;> simp_all [RegField.fits, RegField.needsRex]
    intro x m; have := k.ok.needs x m
    k.prefixes, ⟨k.seg.1, fun e => (k.seg.2 e).1⟩, ?_, ⟨k.vvvv.2.2.1, k.vvvv.2.2.2.1⟩, ?_, ?_⟩
    keep_eq (congrArg (·.recorded) e)⟩
    keep_eq (congrArg (·.rounding) e), keep_eq (congrArg (·.broadcast) e),
    List.contains_iff_mem] at sc
    mapOf h.opcodeKey = h.map ∧ byte h.opcodeKey = h.opcode ∧
    obtain ⟨-, -, r, a, b⟩ := k.fixed m
    obtain ⟨_, _, _, _, e₂⟩ := e₂; exact congrArg (·.1.1) (Option.some.inj e₂)
    obtain ⟨a, y, z⟩ := allHold_at x e₁
    obtain ⟨b, -, r, a, c⟩ := k.fixed m
    obtain ⟨rb, c, l, form, rm⟩ := (y _ a).exact (by simpa using loose) b
    obtain ⟨rfl, y, z⟩ := holds_at x e₁
    obtain ⟨rfl, y⟩ := x.read nofun e₃
    obtain ⟨s, a, b⟩ := (Option.any_eq_true ..).1 e
    obtain ⟨⟨⟨b, s₁⟩, bs₁⟩, e₁, e₂⟩ := Option.bind_eq_some_iff.1 ((run_bind ..).symm.trans e)
    obtain ⟨⟨⟨b, s₁⟩, bs₁⟩, e₁, e₂⟩ := Option.bind_eq_some_iff.1 ((run_bind ..).symm.trans e)
    omega
    omega
    ops.length + f.operands.imm.length ≤ flag (!f.rm.bare) + n := by
    Option.bind_eq_some_iff] at e
    Option.bind_eq_some_iff] at e
    Option.filter (· != usualSeg f.rm.base) _ = _ ∧ _
    pure_apply, head, state, Parser.bind, e, parse, Parser.byte, changeHead, change]
    rcases (k.scale m).1 with a | ⟨l, a⟩
    rcases m rfl with m | m <;> cases c : w.h.encoding <;> simp_all
    rcases rm_cases f with a | ⟨-, a | ⟨-, _, -, a⟩⟩
    rcases rm_cases f with a | ⟨-, a | ⟨a, -⟩⟩
    refine ⟨.plain r, by rw [Form.rm, k.absent.2.1 s.1.2]; exact congrArg (Option.getD · _) e, ?_⟩
    refine ⟨b, rb.rest, ?_, by omega⟩
    refine ⟨by rw [a]; rfl, [], ?_, by simp; omega⟩
    rintro ⟨x, m, e⟩; have := k.ok.needs x m
    run byLine s bs = some x := by
    run l.read s bs = some ((i, s'), bs') → ∃ f ∈ forms i, (f.bytes 0 w.d).isSome
    rw [k.digit_eq s.1.1.2, ← s.2, e]
    rw [k.mandatory ((prefixIn_mem _).resolve_right fun h => h.2 _ m)]; exact t s
    rw [List.all_cons, List.any_cons, Bool.or_eq_true, ← or_assoc]
    rw [List.any_eq_false]
    rw [List.any_eq_true]
    rw [List.find?_cons, ← a]
    rw [List.find?_cons] at e
    rw [List.isEmpty_iff.1 (show (linesAt 0x0F01 _).isEmpty by decide +kernel)]
    rw [ll (by simpa [b] using k.rounded)]
    s.head.opcodeKey = 0x0F01 ∧ s.head.evexB = false ∧ s.head.modrm = none ∧
    scaled_mem hd sc, _, first⟩ ⟨hv, key⟩ _ _ _ _ _ t (read ▸ e)
    simp [a, b, RmField.isMemory, RmField.register]
    simp [b, flag_true] at *
    simp [checkHighRegister, amdMayIgnore, run_bind, run_long, run_head, hi, run_pure,
    simp [Form.bytes, a, e, k.valid, length_headBytes, k.ok.recorded _ e, k.below.same]; omega
    simp [Form.bytes, a, e, k.valid, length_headBytes]; omega
    simp [Form.operandBytes, a, modrmBytes, c, ← b, byte]
    simp [test] at this
    simp only [Form.head, Within, upper, bit3, bit4] at *
    simp only [Form.head]
    simp only [Head.opcodeKey]; omega
    simp only [isMmx, Head.mandatory, en] at *
    simp only [k.operandBytes_eq b, Form.writing, e, k.ok.recorded x e, Option.map_some,
    simp only [n, test, Form.meets, wAllows] at *
    simp only [run_bind, run_pure, Option.bind_eq_some_iff] at e₂
    simp_all <;> omega
    simp_all [headValid]
    simpa [Form.head, e] using k.ok.mask
    simpa [isMmx, en, k.mandatory (k.split (by simpa using g.2)),
    simpa [lengthOf, b] using k.length_le
    simpa using Decidable.by_contra fun n => by simp [k.absent.2.2.2.2.1 n] at e)
    split at e
    split at e <;> simp_all [Granted, isMmx]
    split at e <;> simp_all [settled, test, wAllows]
    stands E key u code v
    try exact t s
    unfold Need.legacy at e
    unfold setsW at e
    v.conditions.all (settled E u.conditions v) && digitOf v <ᵇ 8 &&
    vv _ k.vvvv, nofun⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    w.h.evexB ∧ lengthOf w.h w.m = 2 ∧ f.rm.isRegister := by
    w.h.prefix66 :=
    w.h.seg = if w.d.allSegments || !w.d.is64Bit then some .ds else none := by
    Within f.rm.indexNumber (w.h.x + w.h.x4) ∧ (∀ r, f.rm.vectorIndex = some r → VvvvOk w r) ∧
    x.1.encoding = e ∧ x.2 = l.read ∧ l.first ≤ key ∧ key < l.first + l.count := by
    · cases e; simp at m
    · exact ih y e₂
    · exact let ⟨a, y, r⟩ := ih y e₂; ⟨a, y, fun b u => r b (u.imp_left z)⟩
    · obtain ⟨rb, c, l⟩ := (x _ a).short
    · revert a; cases w.v.tuple <;> simp [isBytes, operandBytes]
    · rw [a] at b; cases b
    · rw [List.map_cons, List.takeWhile_cons] at m
    · rw [run_pure] at e₂; cases e₂; exact ⟨rfl, y, nofun⟩
    · simp only [run_bind, run_change, run_pure, Option.bind_some, Option.bind_eq_some_iff] at e₂
    · simp_all
    · simp_all
    ∃ r, f.rm = .reg r ∧ 0xC0 + 8 * (f.reg.number % 8) + r.number % 8 = b := by
    ∃ rest, f.operandBytes 0 w.d = some (w.m :: rest) ∧ rest.length + f.operands.imm.length ≤ n := by
    ∃ x, cands.find? (·.1.conditions.all (test d h m)) = some x ∧ ∃ s bs s' bs', At d h m x.1.tuple
    ⟨rfl, rfl, rfl, fun _ => rfl, by cases hd.modrm <;> cases rest <;> simp [Spot.hasModrm],
  (!E.contains .length || u.conditions.any isLengthIn) &&
  (((linesAt key u.encoding).map (·.1.conditions)).takeWhile (· != u.conditions)).contains cs
  (List.range 4).all (fun n => scales.contains (operandBytes (16 * 2 ^ n) t)) &&
  (List.range' first count).all fun key => us.all fun u => rows.any fun (code, v) =>
  all : ∀ l ∈ ls, P l
  all_goals
  all_goals cases s
  all_goals rw [← this rfl]; rfl
  bits : a.r ≤ b.r ∧ a.x ≤ b.x ∧ a.b ≤ b.b ∧ a.x4 ≤ b.x4 ∧ a.v4 ≤ b.v4
  by_cases n : c = .w .size32
  by_cases w.h.map = 4 <;> cases e : w.h.encoding <;> cases r : w.h.rep <;>
  case digit => have := k.digit_eq; grind
  case either => exact Bool.or_eq_true_iff.2 (g.2.2.imp (k.lasts g.1) (k.lasts g.2.1))
  case encoding => simp [k.encoding, g]
  case fails => simp [steady g.1 g.2.1, g.2.2]
  case hasUnless512 =>
  case holds => exact k.lasts g.1 g.2
  case lengthIn => have := k.shown; have := k.encoding; have := @code_inj f.shownLength; grind
  case mandatory p =>
  case memory => have := k.kind; have := k.marks; have := k.rm; grind
  case mmx =>
  case modrm =>
  case noRep => simpa [eq_of_beq (t s)] using k.prefixes.2
  case noRex2 => have := k.rex.2; grind
  case noRounding => simpa [g] using k.ok.rounding
  case notEncoding => simp [k.encoding, g]
  case notMmx =>
  case register => have := k.kind; have := k.marks; have := k.formed; have := k.rm; grind
  case rex2 => simp [Form.head, k.encoding, (w.parsed.tidy.rex2 (t s)).2, m]
  case tracked => simpa [g] using k.seg.2
  case w b =>
  cases a : f.operands.seg <;> cases b : w.h.seg <;> simp_all [Option.filter, Decidable.em]
  cases a : f.rm.vectorIndex; rotate_left; · exact k.rm.2.2.2.1 _ a
  cases a : f.variant.conditions.findSome? shortest
  cases a : w.d.allSegments <;> cases b : w.d.is64Bit <;> cases c : w.h.seg <;>
  cases a : w.h.rex <;> cases b : w.h.rex2 <;> cases c : w.h.encoding <;>
  cases a <;> cases b <;> first | rfl | cases e
  cases b
  cases b : f.rm.bare
  cases bs; · cases e
  cases c <;> cases e
  cases c <;> cases e
  cases c <;> cases e <;> rfl
  cases c <;> simp [shortest, settled, test] at * <;> grind
  cases c <;> simp only [settled, Form.meets, test, List.contains_iff_mem] at * <;>
  cases e : broadcastBytes t <;> simp_all <;> split <;> simp_all
  cases e : f.operands.length
  cases e : f.operands.recorded
  cases e : f.operands.reg
  cases e : f.operands.vvvv; rotate_left; · exact k.ok.vvvv _ e
  cases e : f.variant.conditions.findSome? rmBits
  cases e : rmOf f.variant
  cases e : s.head.modrm <;> simp only [modrm, bind_apply, pure_apply, head, state, Parser.bind, e,
  cases e : v.conditions.findSome? regBits; · rfl
  cases e : w.h.encoding <;> grind
  cases e : w.h.encoding <;> simp [e] at * <;> grind
  cases f.operands.rm; rotate_left; · exact .inl rfl
  cases f.rm <;> intro b this
  cases h.rep <;> cases h.prefix66 <;> cases h.pp <;> decide
  cases hi : d.is64Bit || h.v4 == 0 <;>
  cases k : s.head.opcodeKey == 0x0F01; · exact .inl ⟨_, rfl⟩
  cases q : f.operands.rep <;> grind
  cases r <;> simp only [RegField.fits] at *
  cases s.head.encoding
  cases s.head.evexB; rotate_left; · exact .inl ⟨_, rfl⟩
  cases x <;> cases k <;> simp only [firstFit, allHold, When.holds, isRegister, modrm, bind_apply,
  cases x <;> simp only [Granted, Form.grants] at *
  clear nr
  code + key % align E == key && v.encoding == u.encoding && v.tuple == u.tuple &&
  congrArg (firstFit · s) (candidates_eq s.head)
  digit : digitOf f.variant < 8
  encoding : f.variant.encoding = w.h.encoding
  exact (h.all l hl).out ⟨d, hd, x.1, _, ps, high, en, List.all_eq_true.1 holds,
  exact Nat.mod_eq_of_lt k.digit
  exact t ▸ code_lt l
  exact ⟨_, List.mem_map_of_mem m, List.mem_singleton.1 h ▸ e⟩
  exact ⟨a, b, c, d, e, by simpa [or_assoc] using f, g, h, fun x => (i x).2, fun x => (j x).2,
  exact ⟨fun e => by simpa [e] using hi, _, _, (of_choice e₁ :)⟩
  exact ⟨l, hl, hv, eq_of_beq en, rfl, by simpa [spans, Nat.blt_eq] using b⟩
  exact ⟨rfl, Nat.zero_le _, fun _ => rfl, fun _ => Nat.succ_pos 7, rfl⟩
  flags : (a.lock → b.lock) ∧ (a.prefix67 → b.prefix67) ∧ (a.rex → b.rex) ∧ (a.rex2 → b.rex2) ∧
  generalize Option.any _ f.operands.size = z at *
  generalize q : run (amdChoice >>= _) = rest at e₁
  grind
  grind
  grind
  have : .rex2 ∈ f.variant.conditions → w.h.rex2 :=
  have : align E = 16 ∨ align E = 8 ∨ align E = 2 ∨ align E = 1 := by unfold align; grind
  have : flag (!f.rm.bare) ≤ flag seen := flag_le fun b => s <| by
  have : flag (a.prefix3E || a.seg.isSome) ≤ flag (w.h.prefix3E || w.h.seg.isSome) :=
  have : flag (a.rep != .none) ≤ flag (w.h.rep != .none) := flag_le (by simpa using rep)
  have : h.opcode.toNat < 256 := h.opcode.isLt
  have : h.opcodeKey / 256 = [0, 0x0F, 0x0F38, 0x0F3A].getD h.map h.map := by
  have : h.pp = .np ∨ h.prefix66 = (h.pp == .p66) ∧ h.rep = h.pp.rep :=
  have : MandatoryPrefix.np.rep = .none ∧ MandatoryPrefix.p66.rep = .none := ⟨rfl, rfl⟩
  have : w.h.encoding = .legacy → w.h.rex2 → w.h.map < 2 := by
  have : w.h.evexB = false → w.h.ll = 0#2 → a.ll = 0#2 := by
  have := (t.legacy · |>.1); have := t.map4; have := t.vector; have := k.narrow
  have := flag_le lock; have := flag_le p67; have := flag_le rex; have := flag_le p66
  have := flag_lt a.rex
  have := k.below.length
  have := k.marks.1.1 e
  have := k.marks.2.2.2
  have := k.ok.broadcast (by
  have := k.ok.noTrack e; have := w.parsed.prefix3E; have := w.parsed.valid
  have := k.ok.seg
  have := k.only.formed
  have := k.only.marked
  have := k.override; have := k.noTrack; have := k.ok.noTrack; have := w.parsed.ds
  have := k.reg.2; have := k.rm.2.1; have := k.rm.2.2.1
  have := k.rex.1
  have := k.scale_eq
  have := k.settles c m; have := w.holds c; have := k.encoding
  have := mandatory_parts w.parsed.tidy; have := k.narrow; have := k.ok.rep
  have := nr _ k.reg.1; have := nr _ k.rm.1
  have := sc.1 _ h.ll.isLt
  have := t.legacy; have := t.map4; have := t.x; have := k.wide
  have := t.rex2
  have := w.parsed.tidy.vector
  have := w.parsed.v4; have := w.high
  have a : prefixIn f.variant.conditions = .np ∨ w.h.mandatory = prefixIn f.variant.conditions :=
  have a := List.all_eq_true.1 k _ p.variant
  have al : a.allowsRex2 = w.h.allowsRex2 := by simp only [Head.allowsRex2, Head.opcodeKey, mp, op]
  have ar : Head.allowsRex2 { w.h with vvvv := 0, v4 := 0 } = w.h.allowsRex2 := rfl
  have b : (f.head w.d).evexB = f.operands.broadcast := by simp [Form.head, r]
  have e := k.only.within
  have en : (f.head w.d).encoding = w.h.encoding := k.encoding
  have g := k.ok.needs x m
  have holds := List.find?_some first
  have legacy : f.operands.needs.any Need.legacy → w.h.encoding = .legacy := by
  have low : h.opcodeKey % 256 = h.opcode.toNat := by simp only [Head.opcodeKey]; omega
  have m := k.marks.2.1 (k.rm.2.2.2.2.2 ▸ e)
  have never : f.operands.needs.any Need.never = false := by
  have nr : ∀ r : RegField, r.fits w.d w.h → r.needsRex → w.h.rex := by
  have other (m) : byLine (withModrm s m) =
  have r : .recorded ∈ E := Decidable.by_contra fun n => by simp [k.absent.2.2.2.2.2 n] at e
  have r : f.operands.rounding = none := by
  have r := k.rounding (Decidable.by_contra fun n => by simp [k.absent.2.2.2.1 n] at e)
  have rep := k.absent.2.2.1 fun r => by simpa [isPrefix] using k.rep r _ e
  have s := k.settles _ m
  have s := k.settles c m
  have sc := List.all_eq_true.1 (List.all_eq_true.1 lines_scaled l hl) _ hv
  have t := w.holds c
  have t := w.holds c m
  have t := w.parsed.tidy
  have t := w.parsed.tidy
  have t := w.parsed.tidy
  have v := w.parsed.valid
  have vv : ∀ r, VvvvOk w r → r.fits w.d (f.head w.d) :=
  have whole : operandBytes (16 * 2 ^ f.length.code) w.v.tuple =
  have x := k.key; have y := k.ok.low; have := (key_parts w.parsed.tidy.map).2.2
  induction cands generalizing s bs with
  induction cs generalizing s bs with
  induction cs with
  induction l with
  intro c m
  intro cs
  intro x m
  k.ok.size s a b
  key : f.opcode + w.h.opcodeKey % align E = w.h.opcodeKey
  key : first ≤ w.h.opcodeKey ∧ w.h.opcodeKey < first + count
  legacy : (a.prefix66 → b.prefix66) ∧ (a.rep ≠ .none → b.rep ≠ .none)
  let ⟨_, e⟩ := w.first
  let ⟨s, a, b⟩ := (Option.any_eq_true ..).1 e
  ll : b.evexB = false → a.ll.toNat ≤ b.ll.toNat
  mask : b.encoding ≠ .evex → a.aaa = 0#3 ∧ a.z = false
  match c with
  not_before (p := (List.all · _)) e (w.encoding ▸ List.contains_iff_mem.1 k)
  obtain b | ⟨-, b⟩ := byLine_group7 key m
  obtain rfl : j = i := by
  obtain ⟨_, -, x⟩ := k.ok.rm
  obtain ⟨_, a⟩ | ⟨key, -, m, _, a⟩ := amdChoice_cases s <;> rw [a] at e
  obtain ⟨_, h, e⟩ := (Done.one k).out n s a b c d
  obtain ⟨a, b⟩ := k.operand e
  obtain ⟨c, -, e⟩ := List.exists_of_findSome?_eq_some e
  obtain ⟨c, -, e⟩ := List.exists_of_findSome?_eq_some e
  obtain ⟨c, m, a⟩ := List.exists_of_findSome?_eq_some a
  obtain ⟨c, m, e⟩ := a.1.1 (by simpa using x)
  obtain ⟨e, len⟩ := e
  obtain ⟨high, _, _, e⟩ := byLine_of e
  obtain ⟨j, le, x⟩ := k.ok.rm
  obtain ⟨j, le, y⟩ := k.ok.rm
  obtain ⟨l, -, t⟩ := t
  obtain ⟨l, hl, hv, en, read, key⟩ := mem_linesAt (List.mem_of_find?_eq_some first)
  obtain ⟨l, ⟨hl, b⟩, _, ⟨hv, en⟩, rfl⟩ := m
  obtain ⟨loose, ⟨c, m, reg⟩, op | ⟨c, m, reg, rm⟩⟩ := k.recorded r
  obtain ⟨ps, room⟩ := parsed hp
  obtain ⟨q, t, o, n, done, only, ok, le, l⟩ := (h w p).out _ (.start a) _ _ _ _ _ t e
  obtain ⟨r, m, k⟩ := k _ p.key _ p.variant
  obtain ⟨x, first, _, _, _, _, t, e⟩ := firstFit_at (m := hd.modrm.getD (rest.head?.getD 0#8))
  obtain ⟨⟨en, mp, -⟩, ⟨lock, p67, rex, _, _, -⟩, ⟨p66, rep⟩, seg, _, -⟩ := k
  obtain ⟨⟨en, mp, op⟩, _, -, _, _, _, ll, _⟩ := k
  obtain ⟨⟨hd, rest⟩, hp, e⟩ := e
  obtain ⟨⟨⟨i, s'⟩, _⟩, e, ⟨⟩⟩ := e
  obtain ⟨⟨⟨j, s₁⟩, r₁⟩, e₁, e₂⟩ := Option.bind_eq_some_iff.1 ((run_bind ..).symm.trans e)
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩, h⟩, i⟩, j⟩, l⟩ := k
  ok : Ok w E f.operands n
  only : Only E f.operands
  out : ∀ n (seen : Bool), Only E o → Ok w E o n →
  out : ∀ w : Seen, Picks w l.first l.count l.variants → ∀ s bs i s' bs',
  rcases (k.scale m).2 with a | a
  rcases e with e | ⟨c, m, e⟩
  rcases k.length with e | ⟨e, n⟩; · omega
  rcases rm_cases f with a | ⟨a, -⟩ <;> simp_all
  rcases rm_cases f with e | ⟨e, a | ⟨-, n, lt, a⟩⟩ <;> rw [e]
  rcases this with a | a | a | a <;> rw [a] at x y <;> omega
  recorded : .recorded ∈ E → .loose ∉ E ∧ (∃ c ∈ f.variant.conditions, (regBits c).isSome) ∧
  refine .inr ⟨rfl, ?_⟩
  refine done.out n q.hasModrm only ok (fun x => l.seen ?_) ?_
  refine ⟨?_, BitVec.eq_of_toNat_eq (by simpa [byte] using low), low⟩
  refine ⟨by simpa [test] using w.holds _ s.1.1.1, s.1.2, ?_⟩
  refine ⟨fun n s a b c d => ?_⟩
  refine ⟨fun w p s bs i s' bs' t e => ?_⟩
  refine ⟨fun x => ?_, fun x => a.1.2 (by simpa using x), fun _ => by cases b <;> nofun,
  refine ⟨⟨k.encoding, k.map, k.opcode⟩, ⟨k.ok.lock, ?_, k.rex.1, k.rex.2, k.wide, ?_, k.ok.nd⟩,
  refine ⟨⟨⟨⟨⟨⟨⟨k.below.valid, k.meets⟩, k.grants⟩, k.regFits k.reg.1 .inl, k.regFits k.rm.1 .inr,
  rename_i x _ _ _ _
  rep : .rep ∈ E → ∀ c ∈ f.variant.conditions, isPrefix c = false
  replace e : (byLine (withModrm s _)).feed _ = _ := Parser.feed_of_orLenient e
  replace e := (Parser.run_upTo ..).1 e
  replace e₁ : run _ _ _ = _ := Parser.feed_of_orLenient e₁
  revert a m; decide +kernel
  revert b; cases f.rm <;> simp [RmField.bare, RmField.isRegister, RmField.isMemory]
  revert m; decide +kernel
  revert m; generalize h.map = n; revert n; decide
  revert this
  revert this b
  rounding : .rounding ∈ E → .operand ∈ E ∧ .loose ∉ E
  rw [(x _ a).kind (by simpa using l) b]
  rw [b, c] at g
  rw [e]
  rw [Form.reg, k.absent.1 e, Option.none_or, regBits_plain]
  rw [k.rm.2.2.2.2.1]
  rw [mapOf, this]
  rw [run, bind_apply] at e
  rw [run_bind] at e₁
  rw [run_holds] at e
  rw [← candidates_eq]
  same : a.encoding = b.encoding ∧ a.map = b.map ∧ a.opcode = b.opcode
  scale : .memory ∈ E → (isBytes w.v.tuple ∨ .loose ∉ E ∧ (.length ∈ E ∧ w.h.encoding ≠ .legacy ∨
  seen : .operand ∈ E ∨ rmOf f.variant = none ∨ w.v.conditions.any (readsModrm false)
  seg : (a.seg = none ∨ a.seg = b.seg) ∧ (a.prefix3E → b.prefix3E)
  settles : ∀ c ∈ f.variant.conditions, settled E w.v.conditions f.variant c
  show Option.filter (· != usualSeg f.rm.base) _ = _ ∨
  simp [allows, ← Decidable.imp_iff_not_or, w.encoding] at a
  simp [lengthOf, k.kind r.1 r.2, k.ok.rounding e]
  simp [settled] at s
  simp [stands, w.encoding, ← Decidable.imp_iff_not_or] at k
  simp [test] at t
  simp [wellFormed, implies] at this
  simp only [amdChoice, bind_apply, pure_apply, head, state, Parser.bind]
  simp only [byLine_eq s, other, key]
  simp only [covers, List.all_eq_true, List.any_eq_true, List.mem_range'_1] at k
  simp only [dispScale, ll r, k.tuple, whole, b]
  simp only [Form.head, Bool.or_eq_true, List.any_eq_true] at e
  simp only [Form.head, Form.lengthBits, e]; cases f.length <;> rfl
  simp only [Form.head, k.map, k.encoding, rep, ← k.pre e, Head.mandatory] at *
  simp only [Form.head, k.map, k.encoding, Within, bit3, bit4] at *
  simp only [Form.head, k.map, k.encoding] at *
  simp only [Form.head]
  simp only [Form.valid, Form.segmentFits, Form.broadcastFits, Form.roundingFits,
  simp only [headLength, prefixCount, en, mp]
  simp only [headValid, escapeValid, noEvexFields, en, mp, al, ar] at *
  simp only [linesAt, rowsAt_eq, List.mem_flatMap, List.mem_filter, List.mem_map] at m
  simp only [never, marked, ← List.contains_iff_mem] at *
  simp only [Parser.feed_bind, Parser.feed_unlessOmitted, Parser.feed_ret,
  simp only [Parser.run_iff, Parser.feed_bind, Parser.feed_unlessOmitted,
  simp only [scaled, Bool.and_eq_true, List.all_eq_true, List.mem_range,
  simp_all [keep]
  simpa [e, k.rm.2.2.2.2.2] using this
  simpa [test] using w.holds (.mandatory p) (by simpa [settled] using k.settles _ e)
  split
  split : .split ∈ E → .mandatory (prefixIn f.variant.conditions) ∈ f.variant.conditions
  split at e <;> rename_i r
  split at e; · cases bs <;> cases e
  split at k; rotate_left; · cases k
  split at l <;> first | rfl | simp_all
  subst q
  tuple : f.variant.tuple = w.v.tuple
  unfold afterHead at e
  unfold digitOf
  unfold dispScale
  unfold Form.length
  unfold Form.opcodeKey
  unfold Form.operandBytes
  unfold Form.reg
  unfold Form.rm
  unfold Form.shownLength
  unfold Form.vvvv
  unfold Head.mandatory
  unfold lasting at l
  unfold startsWithModrm at k
  variant : w.v ∈ us
  vvvv : (b.encoding = .legacy → a.vvvv = 0) ∧ (d.is64Bit = false → a.vvvv < 8)
  { s with head.modrm := some m }
  {bs bs' : List Byte}
  | (⟨_, c :: _, _⟩, _) :: _ => readsModrm false c
  | .bytes _ => true
  | .digit n => !E.contains .reg && digitOf v == n && (known.contains c || !E.contains .recorded)
  | .hasUnless512 _ => known.contains c && E.contains .length && v.encoding != .legacy
  | .lengthIn _ => true
  | .lengthIn lengths => known.contains c && (E.contains .length && v.encoding != .legacy ||
  | .mandatory _ | .noRep => true
  | .memory => E.contains .notReg || known.contains c && E.contains .operand && !E.contains .loose
  | .modrm n => known.contains c && !E.contains .reg && !E.contains .rm &&
  | .register => !E.contains .memory || known.contains c && !E.contains .loose
  | .rexB | .locked => false
  | _ => false
  | _ => false
  | _ => false
  | _ => false
  | _ => known.contains c
  | cons a l ih =>
  | cons c cs ih =>
  | cons c cs ih => cases c <;> simp_all [prefixIn]
  | cons v rest ih =>
  | nil => cases e
  | nil => rw [allHold, run_pure] at e; cases e; exact ⟨rfl, x, by simp⟩
  | nil => simp [firstFit, run_invalid] at e
  | nil => simp [prefixIn]
  · cases b
  · cases c <;> cases reg <;> cases rm
  · cases e
  · cases List.findSome?_eq_none_iff.1 e _ m
  · exact (Option.all_eq_true ..).2 fun r e => vv r (k.rm.2.2.2.1 r e)
  · exact .inl (firstFit_next group7 e)
  · exact .inl (k.ok.length _ e)
  · exact .inl (k.rounded ‹_›).2.1.symm
  · exact .inl rfl
  · exact .inl ⟨_, rfl⟩
  · exact .inr ⟨e, rmOf_eq e⟩
  · exact .inr ⟨eq_of_beq k, trivial, trivial, _, rfl⟩
  · exact .inr ⟨rfl, by simp_all⟩
  · exact e
  · exact fun e => (Bool.or_eq_true_iff.1 e).elim (k.broadcast · |>.2.1) (k.rounded · |>.1)
  · exact k.length
  · exact k.ok.reg _ e
  · exact k.ok.wide e
  · exact Parser.feed_of_orLenient e
  · exact ⟨0, by decide, rfl⟩
  · exact ⟨_, Nat.mod_lt _ (by decide), rfl⟩
  · exact ⟨x.1, x.2, rfl, fun _ => x.4 nofun, .inl (e rfl), x.6⟩
  · exact ⟨x.1, x.2, rfl, x.4, x.5, x.6⟩
  · have : flag q.hasModrm ≤ flag s'.head.modrm.isSome :=
  · have := k.broadcast; rw [k.tuple]; grind
  · have := k.noTrack; have := k.override; have := k.ok.seg
  · have := k.reg.2; have := k.rm.2.1; have := k.rm.2.2.1; have := k.vvvv.2.1
  · have := k.rounded; have := k.ok.length; have := @code_inj (b := .v512)
  · have := k.wide
  · have := w.holds c
  · intro b
  · intro e
  · intro e
  · obtain ⟨_, -, x⟩ := k.ok.rm
  · obtain ⟨a, b⟩ := k.operand op
  · obtain ⟨b, rest, a, l⟩ := k.recorded_exact e
  · obtain ⟨ops, a, l⟩ := k.unrecorded e
  · obtain ⟨r, lt, rfl⟩ := rmOf_eq e
  · obtain ⟨⟨⟨a, s₂⟩, bs₂⟩, e₃, q⟩ := Option.map_eq_some_iff.1 e
  · revert b; unfold Form.operandBytes
  · revert x; cases w.v.conditions.any (readsModrm false) <;> simp [Spot.hasModrm]
  · rfl
  · rw [a]; exact ⟨rfl, within_low (by decide) _, within_low (by decide) _, nofun, rfl, rfl⟩
  · rw [a]; exact ⟨rfl, within_low lt _, within_low (Nat.succ_pos 7) _, nofun, rfl, rfl⟩
  · rw [b] at e; cases ‹List Byte› <;> cases e
  · rw [k.ok.broadcast (by simpa using a), ← k.rm.2.2.2.2.2, e]
  · rw [k.operandBytes_eq b]
  · rw [Option.none_or, regBits_plain]; exact ⟨rfl, within_low k.digit _⟩
  · rwa [run, b]
  · rwa [show (f.head w.d).encoding = _ from k.encoding]
  · rwa [steady l n]
  · simp [a]
  · simp [firstLength, a]
  · simp only [Form.head, k.map, k.encoding]
  · simp_all
  ⟨fun _ _ _ _ _ _ => List.any_eq_true.1 (h _)⟩
  ⟨fun _ _ only ok seen room => ⟨_, .head _, (Fits.of k only ok).written seen room⟩⟩
  ⟨fun n s a b c d => let ⟨f, m, e⟩ := h.out n s a b c d; ⟨f, List.mem_append_left _ m, e⟩⟩
  ⟨fun n s a b c d => let ⟨f, m, e⟩ := h.out n s a b c d; ⟨f, List.mem_append_right _ m, e⟩⟩
  ⟨keep_eq (congrArg (·.reg) e), keep_eq (congrArg (·.rm) e), keep_eq (congrArg (·.rep) e),
  ⟨List.forall_mem_append.2 ⟨x.all, y.all⟩⟩
  ⟨List.forall_mem_cons.2 ⟨x, y.all⟩⟩
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! From what a line yields to a form that can be written. -/
/-- A condition of the form follows from those that held. -/
/-- A head whose prefixes the other has too. -/
/-- Among the lines for the opcode, one with conditions `cs` comes before any with those of `u`. -/
/-- An opcode and a variant. -/
/-- One of the forms can be written, given the room that reading left. -/
/-- Some row stands for each opcode and variant of the line. -/
/-- The choice is known at once, or after the ModRM byte of `0F 01`. -/
/-- The form with this opcode can stand for what variant `u` of opcode `key` read. -/
/-- The segment when 3E is among the prefixes. -/
/-- What `stands`, `Only` and `Ok` say of a form. -/
/-- Whatever the line reads can be written. -/
/-- Whether a line of `0F 01` fits is known once ModRM is read. -/
@[expose] public section
abbrev Row := Nat × Variant
abbrev withModrm (s : DecodeState) (m : Byte) : DecodeState :=
def allows (E : Slots) (u : Variant) : Bool :=
def covers (E : Slots) (first count : Nat) (us : List Variant) (rows : List Row) : Bool :=
def digitOf (v : Variant) : Nat := ((v.conditions.findSome? regBits).getD (.plain 0)).number
def entry (rows : List Row) (o : Operands) : List Form := rows.map fun r => ⟨r.1, r.2, o⟩
def firstLength (v : Variant) : Length := (v.conditions.findSome? shortest).getD .v128
def isBytes : TupleType → Bool
def isLengthIn : When → Bool
def isPrefix : When → Bool
def precedes (cs : List When) (key : Nat) (u : Variant) : Bool :=
def rmOf (v : Variant) : Option RmField := v.conditions.findSome? rmBits
def scaled (t : TupleType) : Bool :=
def settled (E : Slots) (known : List When) (v : Variant) (c : When) : Bool :=
def stands (E : Slots) (key : Nat) (u : Variant) (code : Nat) (v : Variant) : Bool :=
def startsWithModrm : List (Variant × DecodeM Instr) → Bool
end
end Fits
end X86.Encode
include k
module
namespace Fits
namespace X86.Encode
omit k in
omit k in
omit k in
open Insn Decode DecodeM
public import X86.Proofs.Encode.Yields
section
structure Below (d : Dialect) (a b : Head) : Prop where
structure Covers (forms : Instr → List Form) (l : Line) : Prop where
structure Done (w : Seen) (E : Slots) (fs : List Form) (o : Operands) : Prop where
structure Every (P : Line → Prop) (ls : List Line) : Prop where
structure Fits (w : Seen) (E : Slots) (f : Form) (n : Nat) : Prop where
structure Picks (w : Seen) (first count : Nat) (us : List Variant) : Prop where
theorem absent : (.reg ∉ E → f.operands.reg = none) ∧ (.rm ∉ E → f.operands.rm = none) ∧
theorem allHold_at {cs : List When} {b} (x : At d h m t ⟨.start, 0⟩ s bs)
theorem Allows.start {b : Bool} (a : allows E w.v) :
theorem amdChoice_cases (s) : (∃ c, amdChoice s = .ret (c, s)) ∨
theorem At.select {b : Bool} {u} (x : At d h m t ⟨.start, 0⟩ s bs) (e : b → s.head.modrm = some m) :
theorem below : Below w.d (f.head w.d) w.h := by
theorem Below.length {a} (k : Below w.d a w.h) : headLength a ≤ headLength w.h := by
theorem Below.valid {a} (k : Below w.d a w.h) : headValid w.d a := by
theorem bind_apply {α β} (m : DecodeM α) (k : α → DecodeM β) (s) :
theorem broadcast (e : f.operands.broadcast) :
theorem byLine_eq (s) : byLine s = firstFit (linesAt s.head.opcodeKey s.head.encoding) s :=
theorem byLine_group7 {s} (key : s.head.opcodeKey = 0x0F01) (e : s.head.modrm = none) :
theorem byLine_of {i} (e : (afterHead d h).feed bs = some (i, bs')) :
theorem byte_fields (m : Byte) : byte (64 * m.field 6 2 + 8 * m.field 3 3 + m.field 0 3) = m := by
theorem code_inj {a b : Length} (e : a.code = b.code) : a = b := by
theorem code_lt (l : Length) : l.code < 3 := by cases l <;> decide
theorem complete_of {forms d bs i} (h : Every (Covers forms) lines)
theorem Covers.gets {forms read}
theorem digit_eq (e : .reg ∉ E) : f.reg.number % 8 = digitOf f.variant := by
theorem Done.always (h : ∀ d, fs.any fun f => (f.bytes 0 d).isSome) : Done w E fs o :=
theorem Done.entry {rows} (p : Picks w first count us) (k : covers E first count us rows) :
theorem Done.left (h : Done w E fs o) : Done w E (fs ++ gs) o :=
theorem Done.one {code v} (k : stands E w.h.opcodeKey w.v code v) : Done w E [⟨code, v, o⟩] o :=
theorem Done.right (h : Done w E gs o) : Done w E (fs ++ gs) o :=
theorem Every.append {P a b} (x : Every P a) (y : Every P b) : Every P (a ++ b) :=
theorem Every.cons {P l ls} (x : P l) (y : Every P ls) : Every P (l :: ls) :=
theorem Every.nil {P} : Every P [] := ⟨fun _ h => nomatch h⟩
theorem firstFit_at {cands i} (x : At d h m t ⟨.start, 0⟩ s bs)
theorem firstFit_next {cands s} (k : startsWithModrm cands) (e : s.head.modrm = none) :
theorem Fits.of {code v n} (k : stands E w.h.opcodeKey w.v code v) (only : Only E o)
theorem fixed {b} (m : .modrm b ∈ f.variant.conditions) : w.m.toNat = b ∧ .rm ∉ E ∧
theorem flag_le : ∀ {a b : Bool}, (a → b) → flag a ≤ flag b := by decide
theorem formed : (.memory ∈ E → .operand ∈ E) ∧ (.operand ∈ E → .rm ∈ E) := by
theorem grants : ∀ x ∈ f.operands.needs, f.grants w.d x := by
theorem group7 : startsWithModrm (linesAt 0x0F01 .legacy) := by decide +kernel
theorem holds_at {c : When} {b} (x : At d h m t ⟨.start, 0⟩ s bs)
theorem keep_eq {α s} {x empty : α} (e : keep E s x empty = x) (n : s ∉ E) : x = empty := by
theorem key_eq : f.opcodeKey = w.h.opcodeKey := by
theorem key_parts {h : Head} (m : h.map < 8) :
theorem kind (e : .operand ∈ E) (l : .loose ∉ E) :
theorem lasts {c} (l : lasting c) (t : test w.d w.h w.m c) : f.meets w.d c := by
theorem length : f.length.code = lengthOf w.h w.m ∨
theorem length_le : f.length.code ≤ lengthOf w.h w.m := by
theorem lines_scaled : lines.all (·.variants.all (scaled ·.tuple)) := by decide +kernel
theorem ll {d} (e : f.operands.rounding = none) : (f.head d).ll.toNat = f.length.code := by
theorem mandatory (e : .mandatory (prefixIn f.variant.conditions) ∈ f.variant.conditions) :
theorem mandatory_parts {h} (t : Tidy h) (e : h.encoding = .legacy ∨ h.map = 4) :
theorem map : mapOf f.opcodeKey = w.h.map := k.key_eq ▸ (key_parts w.parsed.tidy.map).1
theorem marks : (.operand ∈ E ↔ f.operands.rm.any (!·.bare)) ∧
theorem meets : ∀ c ∈ f.variant.conditions, f.meets w.d c := by
theorem mem_linesAt {key e x} (m : x ∈ linesAt key e) : ∃ l ∈ lines, x.1 ∈ l.variants ∧
theorem narrow (e : f.operands.size.any fun s => (s == .b16) != (w.d.mode.codeSize == .b16)) :
theorem not_before {α β} [BEq β] [LawfulBEq β] {p : β → Bool} {g : α → β} {l x b}
theorem noTrack (e : f.operands.noTrack) :
theorem of_choice {x} (e : run (amdChoice >>= (orLenient · byLine onSomeAmd)) s bs = some x) :
theorem opcode : byte f.opcodeKey = w.h.opcode := k.key_eq ▸ (key_parts w.parsed.tidy.map).2.1
theorem operand (e : .operand ∈ E) : f.operands.rm = some f.rm ∧ f.rm.bare = false := by
theorem operandBytes_eq (b : f.rm.bare = false) : f.operandBytes 0 w.d =
theorem override : f.segOverride = none ∨ f.segOverride = w.h.seg ∧ f.operands.seg = w.h.seg := by
theorem pre {p} (e : .mandatory p ∈ f.variant.conditions) : w.h.mandatory = p := by
theorem prefixes : ((f.head w.d).prefix66 → w.h.prefix66) ∧
theorem prefixIn_mem : (cs : List When) →
theorem pure_apply {α} (a : α) (s) : (pure a : DecodeM α) s = .ret (a, s) := rfl
theorem recorded_exact {x} (e : f.operands.recorded = some x) : f.rm.bare = false ∧
theorem recorded_fields (a : Bits 3) (m : Byte) :
theorem reg : RegOk w f.reg := by
theorem regBits_plain (v : Variant) :
theorem regFits {r : RegField} (e : r.fits w.d w.h)
theorem rex : ((f.head w.d).rex → w.h.rex) ∧ ((f.head w.d).rex2 → w.h.rex2) := by
theorem rm : f.rm.register.fits w.d w.h ∧ Within f.rm.baseNumber w.h.b ∧
theorem rm_cases (f : Form) : f.operands.rm = some f.rm ∨ f.operands.rm = none ∧
theorem rmOf_eq {v x} (e : rmOf v = some x) : ∃ n < 8, x = .reg (.plain n) := by
theorem rounded (e : f.operands.rounding.isSome) :
theorem scale_eq (e : f.rm.isMemory) :
theorem scaled_mem {t} (h : Head) (sc : scaled t) : dispScale h t ∈ scales := by
theorem Seen.earlier {cs} (k : precedes cs w.h.opcodeKey w.v) : cs.all (test w.d w.h w.m) = false :=
theorem seg : ((f.head w.d).seg = none ∨ (f.head w.d).seg = w.h.seg) ∧
theorem shown : f.shownLength.code = lengthOf w.h w.m ∨
theorem steady {c} (l : lasting c) (n : c ≠ .w .size32) : f.meets w.d c = test w.d w.h w.m c := by
theorem unrecorded (e : f.operands.recorded = none) : ∃ ops, f.operandBytes 0 w.d = some ops ∧
theorem valid : f.valid w.d := by
theorem vvvv : VvvvOk w f.vvvv := by
theorem wide (e : (f.head w.d).w) : w.h.w := by
theorem written {seen : Bool}
variable {d : Dialect} {h : Head} {m : Byte} {t : TupleType} {s s' : DecodeState}
variable {f : Form} {n : Nat} (k : Fits w E f n)
variable {w : Seen} {E : Slots} {o : Operands} {fs gs : List Form} {first count us}
