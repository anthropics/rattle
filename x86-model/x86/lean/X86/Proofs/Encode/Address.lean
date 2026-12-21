












































































          A.scale, A.disp⟩ := by
        ((x.1 * Bits.ofNat 64 (dispScale s.head s.tuple), s), x.2)
        ((x.1, s), x.2) := by
        (how.least = m.field 6 2) (m.field 6 2) (m.field 0 3) := by
        (m.field 6 2) (m.field 0 3) := by
        [6, 7, 6, 7][m.field 0 3]?, .x1, A.disp⟩ := by
        A = ⟨false, baseFrom noBase (b.field 0 3 + s.head.b), some (b.field 3 3 + s.head.x),
        A.disp⟩ := by
        bs rest (Exact m how) (m.field 6 2) (m.field 0 3) := by
        else [Gpr.rbx, .rbx, .rbp, .rbp, .rsi, .rdi, .rbp, .rbx][m.field 0 3]?,
        fun k => ⟨⟨k.1, by simp [k.2, n]⟩, n.symm⟩
        Spells d h how.dispUnit (addressParser size) rb.rest A := by
        ⟨false, base, some (index % 8 + h.x), scale, disp⟩ := by
      ((indexOf (originOf 0 A)).map Gpr.number).getD 0 < 8 ∧ ∀ how, Modest s m how →
      (b :: bs) rest (how.least = m.field 6 2 ∧ how.sib) (m.field 6 2) 4 := by
      (baseless_complete hm (by decide) nb.1 e 6 []).weaken (Nat.le_refl _) fun _ => ⟨trivial, rfl⟩⟩
      (by decide) e
      (by simp_all)
      (form = m.field 6 2) (m.field 6 2) rm := by
      (how.least = m.field 6 2 ∧ how.sib) (m.field 6 2) 4 := by
      (how.least = m.field 6 2) (m.field 6 2) (m.field 0 3) := by
      (how.least = m.field 6 2) (m.field 6 2) 4 := by
      (Nat.le_refl _) fun _ => ⟨trivial, nb.2.symm⟩
      [Gpr.rbx, .rbx, .rbp, .rbp, .rsi, .rdi, .rbp, .rbx][n]? = some base := by
      A = ⟨false, if noBase then none
      A = ⟨noBase && s.dialect.is64Bit, baseFrom noBase (m.field 0 3 + s.head.b), none, A.scale,
      A.base = baseOf origin ∧ A.disp = disp ∧
      A.disp = disp ∧ Spells d h how.dispUnit modrmAddress16 rb.rest A := by
      A.index.getD 0 < 16 ∧ Within (A.index.getD 0) s.head.x ∧
      based_complete hm r sc width32 ok nb e (m.field 0 3) []
      by simp [originOf, Nat.add_assoc, x, indexOf, ofNumber_low, c], rfl, rfl, r⟩
      by simp [originOf, Nat.add_assoc, x, indexOf, rsp], rfl, rfl, r⟩
      by simp [originOf, Nat.add_assoc, x, indexOf, rsp], rfl, rfl, r⟩
      cases (m.field 6 2 == 0 && m.field 0 3 == 5) <;> cases s.dialect.is64Bit <;>
      else ((Parser.signed (if noBase || m.field 6 2 == 2 then bits else 0)).feed bs).map fun x =>
      first | rfl | exact Nat.succ_pos 7
      fun _ => ⟨trivial, rfl⟩
      fun how ok => (w how ok).weaken (Nat.le_refl _) fun k => ⟨k.1, rfl⟩⟩
      if m.field 6 2 = 1 then ((Parser.signed 8).feed bs).map fun x =>
      let noBase := m.field 6 2 == 0 && b.field 0 3 == 5
      Nat.div_div_eq_div_mul, Nat.mul_succ 8 j, Nat.pow_add]
      originOf 0 ⟨false, some base, [6, 7, 6, 7][n]?, .x1, disp⟩ = .regs (some base) index ∧
      Parser.feed_byte, sib_fields scale index (low := 5), scale_code, hm, this, rm, m0, rest, sc]
      Parser.feed_byte, sib_fields scale index (Nat.mod_lt (Gpr.number base) (by decide)),
      rest (how.least = m.field 6 2) (m.field 6 2) rm := by
      run (displacement noBase 32) s tail = some ((A.disp, s'), rest) ∧
      scale_code, hm, this, rm, nb, b, ofNumber_low, rest, sc]
      show i < 64 by omega]
      simp [Bits.lane, Bits.slice, Bits.zext, Nat.shiftRight_eq_div_pow]
      simp [signedBytes] at a; rcases w with rfl | rfl | rfl | rfl <;> simp [← a.2, Bits.toBytes]
      Spells d h how.dispUnit modrmAddress32 rb.rest
      Spells d h how.dispUnit modrmAddress32 rb.rest A := by
      Spells d h how.dispUnit modrmAddress32 rb.rest ⟨d.is64Bit, none, none, .x1, disp⟩ := by
      this, rm, nb, base, rest]
      Within (((indexOf (originOf s.head.x4 A)).map Gpr.number).getD 0) (s.head.x + s.head.x4) := by
      Within ((A.base.map Gpr.number).getD 0) s.head.b ∧
      Within (Gpr.number (Gpr.ofNumber (low + up))) up := by
      Within (RmField.mem origin A.disp sib).baseNumber s.head.b ∧
      Within (RmField.mem origin A.disp sib).indexNumber (s.head.x + s.head.x4) ∧
      Written (address16 how A.disp (originOf 0 A)) bs rest (how.least = m.field 6 2)
      ∀ how, Modest s m how → Written (addressBytes s.dialect.is64Bit size how A.disp origin)
      ∀ how, Modest s m how → Written (withSib how scale index A.disp A.base) bs rest
      ∃ A, originOf h.x4 A = origin ∧ A.base = baseOf origin ∧ A.disp = disp ∧
      ⟨false, base, some (index % 16), scale, disp⟩ := by
      ⟨false, some base, none, byTwoBits m 6 .x1 .x2 .x4 .x8, disp⟩ := by
    (A : ModrmAddress) : Prop :=
    (b : h.b = upper (((baseOf origin).map Gpr.number).getD 0))
    (b : h.b = upper ((base.map Gpr.number).getD 0)) :
    (b : h.b = upper (Gpr.number base)) :
    (b : h.b = upper (RmField.mem origin disp sib).baseNumber)
    (b : h.b = upper (RmField.vsib base index scale disp).baseNumber) (x : h.x = 8 * bit3 index) :
    (by have := Parser.feed_bytes_length e; simp only at this; omega))
    (disp : Bits 64) : Prop :=
    (e : (Parser.signed bits).feed bs = some x) :
    (e : addressBytes d.is64Bit size how disp origin = some rb)
    (e : baseless rm sib bits disp = some rb) :
    (e : displaced low [] (max how.least (flag (low == 5))) how.dispUnit 32 disp = some rb)
    (e : displaced rm sib form scale bits disp = some rb) :
    (e : rm16 base (index.map (·.reg)) = some n) :
    (e : run (addressParser size) s bs = some ((A, s'), rest)) (scale index) :
    (e : run (addressParser size) s bs = some ((A, s'), rest)) (sib) :
    (e : run (displacement false bits) s bs = some ((disp, s'), rest)) (rm sib) :
    (e : run (displacement false bits) s bs = some ((disp, s'), rest)) (rm sib) :
    (e : run (displacement noBase 32) s bs = some ((disp, s'), rest)) (scale index) :
    (e : run (displacement noBase 32) s bs = some ((disp, s'), rest)) :
    (e : run (displacement noBase bits) s bs = some x) : x.1.2 = s := by
    (e : run (displacement true bits) s bs = some ((disp, s'), rest)) (rm sib) :
    (e : run modrmAddress32 s bs = some ((A, s'), rest)) :
    (e : run modrmAddress32 s bs = some ((A, s'), rest)) :
    (e : signedBytes bits v = some xs) :
    (e : withSib how scale index disp base = some rb)
    (exact → rb.modBits = form ∧ rb.rm = rm)
    (f == 0 && low == k) = false := by
    (form ≠ 0 → rb.modBits ≠ 0) ∧ Displaces scale bits false rb rm sib disp := by
    (le : bs.length ≤ bs'.length) (pq : q → p ∧ rm = rm') : Written o bs' rest q form rm' :=
    (nb : (m.field 6 2 == 0 && b.field 0 3 == 5) = noBase)
    (nb : (m.field 6 2 == 0 && b.field 0 3 == 5) = noBase)
    (nb : (m.field 6 2 == 0 && low == k) = false)
    (one : ¬index.any fun i => Scale.shift i.scale != 0)
    (Parser.unsigned n).feed (v.toBytes ++ bs) = some (v.zext 64, bs) := by
    (q := how.least = m.field 6 2 ∧ how.sib) (Nat.le_refl _) fun k => ⟨k.1, rfl⟩
    (x : h.x + h.x4 = upper (((indexOf origin).map Gpr.number).getD 0)) :
    (x : h.x = 8 * bit3 (RmField.mem origin disp sib).indexNumber)
    (x.1.zext n).zext 64 = x.1 ∧ bs.length = (x.1.zext n).toBytes.length + x.2.length := by
    (x4 : h.x4 = 16 * bit4 (((indexOf origin).map Gpr.number).getD 0)) :
    (x4 : h.x4 = 16 * bit4 (RmField.mem origin disp sib).indexNumber) :
    b.field 0 3 = low ∧ b.field 3 3 = index % 8 ∧ b.field 6 2 = Scale.shift c := by
    baseOf (originOf 0 A) = A.base ∧ (A.base.map Gpr.number).getD 0 < 8 ∧
    Bits.ofBytes m x.toBytes = x.zext m := by
    Bool.and_true] at e
    by_cases n : m.field 0 3 = 4
    byte (Bits.toNat (Bits.sext 64 (byte n) * Bits.ofNat 64 c) / c) == byte n := by
    byte (Bits.toNat (Bits.sext 64 b * Bits.ofNat 64 c) / c) = b := by
    cases (signed8 _).symm.trans e
    cases s.dialect.is64Bit <;> simpa [originOf, baseFrom, address32, sib] using this
    exact (based_complete hm r sc width32 ok nb e _ []).weaken (Nat.le_succ _) (by simp_all)
    exact (withSib_complete hm r sc t ok rfl e ..).weaken (Nat.le_refl _) fun k => ⟨k.1, rfl⟩
    exact based_complete hm r sc width32 ok nb e 4 [_]
    exact ⟨by omega, lt, by simp [c], _, by simp [originOf, c], rfl, rfl, r⟩
    exact ⟨by omega, lt, by simp [c], _, by simp [originOf, c], rfl, rfl, r⟩
    exact ⟨by omega, lt, by simp [c], _, rfl, rfl, rfl, r⟩
    exact ⟨by omega, lt, fun _ => rm, _,
    exact ⟨by omega, lt, fun _ => rm, _,
    exact ⟨by omega, lt, fun _ => rm, _,
    exact ⟨displacement_state hm (read16 hm e).1, trivial, within_low b _, within_low x _,
    exact ⟨rfl, Nat.succ_pos 7, Nat.succ_pos 7, fun _ _ =>
    exact ⟨rm, lt, by simp_all, by rwa [if_pos c]⟩
    exact ⟨rm, lt, fun _ => sib, by rwa [if_neg c]⟩
    ext i hi
    fun _ => ⟨by omega, rfl⟩
    fun how ok => withSib_complete hm r sc t ok rfl e ..⟩ <;>
    generalize m.field 0 3 = n at *
    Gpr.number (Gpr.ofNumber (low + up)) % 8 = low ∧
    have : (x.lane 8 j).toNat = x.toNat / 2 ^ (8 * j) % 2 ^ 8 := by
    have : 0 < xs.length := by
    have : form <ᵇ 2 := by simp; omega
    have : x.toNat < 256 := x.isLt
    have := (baseless_complete hm (by decide) nb.1 e 5 []).weaken (q := how.least = m.field 6 2)
    have := mod (by omega) (by omega)
    have := mod (by omega) (by omega)
    have := mod (by omega) (by omega)
    have := mod (by omega) (by omega)
    have lt := field_lt m 0
    have nb := has_base m0
    have nb := has_base m0
    if Gpr.ofNumber (n + x4) == .rsp then none else some (Index.mk (Gpr.ofNumber (n + x4)) m.scale))
    let b := byte (64 * Scale.shift c + 8 * (index % 8) + low)
    let noBase := m.field 6 2 == 0 && m.field 0 3 == 5
    let noBase := m.field 6 2 == 0 && m.field 0 3 == 6
    let origin := originOf s.head.x4 A
    List.all_eq_true.1 (List.all_eq_true.1 short_back c hc) b.toNat (List.mem_range.2 b.isLt)
    m.field 6 2 = rb.modBits → dispScale s.head s.tuple = scale →
    match n with
    n < 8 ∧ bit4 (((index.map (·.reg)).map Gpr.number).getD 0) = 0 ∧
    nb, hb, rest, sc, n]
    obtain ⟨m0, rm, lt, tail, rest, run⟩ := baseless_sound (scale := how.dispUnit) width32 e
    obtain ⟨m0, rm, lt, tail, rest, run⟩ := displaced_sound width16 e
    obtain ⟨m0, rm, lt, tail, rest, run⟩ := displaced_sound width32 e
    obtain ⟨n, hn, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨n8, low, origin, base⟩ := rm16_sound (disp := disp) ‹_› hn
    obtain ⟨y, a, b⟩ := signed_sound (bs := bs) w e'
    ofBytes_one]
    Option ((α × DecodeState) × List Byte) :=
    Option.bind_eq_some_iff] at e
    Option.bind_some, Parser.feed_pure, ofBytes_toBytes w]
    Parser.feed_pure]
    rb.modBits = 0 ∧ Displaces scale bits true rb rm sib disp := by
    rb.rm < 8 ∧ rb.modBits < 3 ∧ (how.sib → rb.rm = 4) ∧ ∃ A, originOf h.x4 A = origin ∧
    rb.rm < 8 ∧ rb.modBits < 3 ∧ (size ≠ .b16 → how.sib → rb.rm = 4) ∧
    rb.rm < 8 ∧ rb.modBits < 3 ∧ ∃ A, originOf h.x4 A = origin ∧ A.base = baseOf origin ∧
    rb.rm = 4 ∧ rb.modBits < 3 ∧
    rb.rm = 4 ∧ rb.modBits < 3 ∧ Spells d h how.dispUnit (addressParser size) rb.rest
    rb.rm = 5 ∧ rb.modBits < 3 ∧
    rb.rm = low ∧ rb.modBits < 3 ∧ Spells d h how.dispUnit modrmAddress32 rb.rest
    refine ⟨by omega, lt, _, origin, rfl, rfl, fun t o u bs sc => ?_⟩
    refine ⟨by omega, lt, ⟨false, none, none, .x1, disp⟩, rfl, rfl, rfl, fun t o u bs sc => ?_⟩
    refine ⟨by simp, rfl, by simp, _, rfl, fun s m bs e f _ => ?_⟩
    refine ⟨by simp, rfl, by simp, _, rfl, fun s m bs e f _ => ?_⟩
    refine ⟨by simp_all, rfl, by simp, [], by simp, fun s m bs e f _ => ?_⟩
    refine ⟨displacement_state hm e, ?_, base_within _ (field_lt ..) t.b, within_low ?_ _⟩ <;>
    refine ⟨displacement_state hm e, rfl, base_within _ (field_lt ..) t.b, ?_⟩
    refine ⟨q, base, base ▸ b, x, fun how ok => ?_⟩
    refine ⟨rm, lt, fun t o u bs sc => ?_⟩
    refine ⟨rm, lt, fun t o u bs sc => ?_⟩
    replace e := Option.map_eq_some_iff.1 e <;> obtain ⟨x, e, q⟩ := e <;> cases q
    RmField.indexNumber] at e ⊢
    run (DecodeM.require b) s bs = if b then some (((), s), bs) else none := by
    run (displacement noBase 16) s bs = some ((A.disp, s'), rest) ∧
    run (displacement noBase 32) s bs = some ((A.disp, s'), rest) ∧
    run (displacement noBase bits) s (tail ++ bs) = some ((disp, s), bs)
    run (displacement noBase bits) s bs =
    run (if c then p else q) s bs = if c then run p s bs else run q s bs := by split <;> rfl
    run (m >>= f) s bs = (run m s bs).bind fun x => run (f x.1.1) x.1.2 x.2 := Parser.feed_bind ..
    run (parse p) s bs = (p.feed bs).map fun x => ((x.1, s), x.2) := by
    run DecodeM.addressSize s bs = some ((addressSizeOf s.dialect s.head.prefix67, s), bs) := by
    run p ⟨d, h, t, o, u⟩ (xs ++ bs) = some ((A, ⟨d, h, t, o, u⟩), bs)
    run_long, run_pure, Option.bind_eq_some_iff, Bool.not_true, Bool.and_false] at e
    run_pure, Bool.false_eq_true, if_false, Option.bind_eq_some_iff, Bool.not_false,
    rw [if_neg c]
    rw [ih, this, Nat.mul_succ 8 k, Nat.add_comm (8 * k), Nat.pow_add, Nat.mod_mul,
    rw [Nat.pow_add]; omega
    rw [nb.2]
    rw [q]
    rw [q]
    rw [x4, indexOf, low]
    s' = s ∧ baseOf (originOf s.head.x4 A) = A.base ∧
    s' = s ∧ baseOf origin = A.base ∧
    s' = s ∧ Within (RmField.vsib A.base index scale A.disp).baseNumber s.head.b ∧
    show (x.lane 8 j).toNat + 2 ^ 8 * valueOf ((List.range' (j + 1) k).map _) = _
    show x.toNat + 256 * valueOf xs < 2 ^ (8 * xs.length + 8)
    simp [Bits.zext, Bits.sext, BitVec.getElem_signExtend, hi, show i < n by omega,
    simp [modrmAddress16, run_bind, run_modrm, run_pure, run _ m, *]
    simp [modrmAddress32, run_bind, run_modrm, run_pure, run_head, run_long, run _ m, run_parse,
    simp [modrmAddress32, run_bind, run_modrm, run_pure, run_head, run_long, run _ m, run_parse,
    simp [run_pure, run _ m, hm, this, sc]
    simp [Written, displaced, Nat.le_zero.1 le]
    simp [zext_self] at a l
    simp only [field_eq] at r ⊢; omega
    simp only [modrmAddress16, run_bind, run_modrm (s := ⟨d, h, t, o, u⟩) hm, Option.bind_some,
    simp only [originOf, Bool.false_eq_true, if_false, Option.bind_some, Nat.add_assoc]
    simp only [Within, bit3, bit4, Option.getD_some] <;> omega
    simp only [Written, displaced, a]
    simp only [Written, displaced, short_fits sc, this]
    simp only [x4 (by simpa using c), base, if_pos c]
    simp_all [run_displacement e, signed0]
    simp_all [run_displacement e, signed8]
    simp_all [run_displacement e, zext_self]
    simpa using nb
    split
    split <;> rename_i c
    split <;> simp_all <;> omega
    split <;> simp_all <;> omega
    split at e <;> cases e <;> cases ‹Option.map _ _ = _› <;> exact ⟨by decide, rfl, rfl, rfl⟩
    split; · simp_all
    valueOf ((List.range' j k).map (x.lane 8)) = x.toNat / 2 ^ (8 * j) % 2 ^ (8 * k) := by
    Within (((baseFrom noBase (low + up)).map Gpr.number).getD 0) up := by
    Written (address32 long how disp (.regs (baseFrom noBase (b.field 0 3 + s.head.b)) none))
    Written (address32 s.dialect.is64Bit how A.disp (originOf s.head.x4 A)) bs rest
    Written (address32 s.dialect.is64Bit how A.disp (originOf s.head.x4 A)) bs rest
    Written (baseless rm sib bits disp) (sib ++ bs) rest True (m.field 6 2) rm := by
    Written (displaced rm sib (max how.least (flag (low == k))) how.dispUnit bits disp) (sib ++ bs)
    Written (displaced rm sib form (dispScale s.head s.tuple) bits disp) (sib ++ bs) rest
    Written (withSib how scale index disp (baseFrom noBase (b.field 0 3 + s.head.b))) (b :: bs) rest
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => exact ⟨rfl, of_decide_eq_true rfl, of_decide_eq_true rfl, k⟩
    · exact (gpr_parts (field_lt ..) (by have := t.x; have := t.x4; omega)).2
    · exact (noSib_complete hm r sc t n ok e).weaken (Nat.le_refl _) fun k => ⟨k.1, rfl⟩
    · exact (sib_complete hm r sc t n ok e).weaken (Nat.le_refl _)
    · exact within_low (Nat.succ_pos 7) _
    ∃ b tail, bs = b :: tail ∧
    ∃ xs, signedBytes bits (x.1.zext n) = some xs ∧ bs.length = xs.length + x.2.length := by
    ∃ y, (Parser.signed bits).feed (xs ++ bs) = some (y, bs) ∧ y.zext n = v := by
  (hm : h.modrm = some m) (mod : Holds m rb)
  (m s).feed bs
  by_cases n : m.field 0 3 = 4
  cases b <;> cases bs <;> rfl
  cases base with
  cases e : low == k <;> simp_all [flag]
  cases nb : (m.field 6 2 == 0 && m.field 0 3 == 5) <;> rw [nb] at e
  cases nb : (m.field 6 2 == 0 && m.field 0 3 == 6) <;> rw [nb] at e
  cases noBase
  cases noBase
  cases noBase <;> simp only [baseFrom, address32, Bool.false_eq_true, if_false, if_true] <;>
  cases q
  cases q
  cases q
  cases r <;> rfl
  cases s.head.prefix67 <;> cases s.dialect.mode.codeSize <;> exact run_pure ..
  decide +kernel
  exact (displaced_complete hm r sc w (by omega) e rm sib).weaken (Nat.le_refl _)
  exact withSib_sound hm mod e b
  exact ⟨_, _, rfl, e, rfl⟩
  exact ⟨e, rfl⟩
  exact ⟨e, rfl⟩
  ext i hi
  form : how.least ≤ m.field 6 2
  have : ((Bits.sext 64 (Bits.ofBytes bits a)).zext n).zext bits = Bits.ofBytes bits a := by
  have : bits / 8 = xs.length := by simp [← e.2, Bits.toBytes]
  have : BitVec.toNat (Bits.ofBytes 64 a) = valueOf a % 2 ^ 64 := BitVec.toNat_ofNat ..
  have : flag (low == k) ≤ m.field 6 2 := by cases c : low == k <;> simp_all [flag]; omega
  have : index % 16 = index % 8 + h.x := by simp only [x, bit3]; omega
  have : m.field 6 2 = 0 ∨ m.field 6 2 = 1 ∨ m.field 6 2 = 2 := by
  have := mod (by omega) (by omega)
  have := mod (by omega) (by omega)
  have := ok.form
  have := scale_lt c
  have := t.x; have := field_lt b 3
  have hb : Gpr.ofNumber (low + h.b) = base := by rw [l, b, ofNumber_low]
  have k := (withSib_complete hm r sc t ok nb e .x1 4).weaken
  have lt : valueOf a < 2 ^ n := Nat.lt_of_lt_of_le (valueOf_lt a) (Nat.pow_le_pow_right (by decide)
  have n : (m.field 0 3 == 4) = false := by simpa using n
  have n : (m.field 0 3 == 4) = true := by simpa using n
  have nb := has_base m0
  have rsp : Gpr.ofNumber (4 + upper 0) = .rsp := rfl
  have sib : how.sib = false := by simpa [n] using ok.sib
  how.least = m.field 6 2 ∧ how.sib = (m.field 0 3 == 4)
  if m.ripRelative then .rip else .regs m.base (m.index.bind fun n =>
  if noBase then none else some (Gpr.ofNumber n)
  if p67 then (if d.mode.codeSize == .b32 then .b16 else .b32) else d.mode.codeSize
  if sz == .b16 then modrmAddress16 else modrmAddress32
  induction k generalizing j with
  induction xs with
  let ⟨rb, e, l, x⟩ := w
  obtain ⟨_, e, rfl, -⟩ := e
  obtain ⟨a, b, e, rfl⟩ := e
  obtain ⟨a, b, e, rfl⟩ := e
  obtain ⟨b, tail, rfl, e, q⟩ := readSib hm n e
  obtain ⟨b, tail, rfl, e, q⟩ := readSib hm n e
  obtain ⟨e, q⟩ := read16 hm e
  obtain ⟨e, q⟩ := read32 hm n e
  obtain ⟨m0, rm, lt, tail, rest, run⟩ := baseless_sound (scale := how.dispUnit) width32 e
  obtain ⟨m0, rm, lt, tail, rest, run⟩ := displaced_sound width32 e
  obtain ⟨x, e, q⟩ := e
  obtain ⟨x, e, q⟩ := e
  obtain ⟨x, e, q⟩ := e
  obtain ⟨xs, a, l⟩ := signed_complete (n := 64) w (by decide) e
  obtain ⟨xs, e', rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨y, a, b⟩ := signed_sound (bs := bs) w e'
  rb.modBits < 4 → rb.rm < 8 → m.field 6 2 = rb.modBits ∧ m.field 0 3 = rb.rm
  rb.rm = rm ∧ rb.modBits < 3 ∧ ∃ tail, rb.rest = sib ++ tail ∧ ∀ s m bs, s.head.modrm = some m →
  rcases bs with _ | ⟨b, bs⟩; · cases e
  rcases index with _ | ⟨i, _ | _ | _ | _⟩ <;> simp [Scale.shift] at one <;>
  rcases this with f | f | f <;> rw [f] at le e ⊢ <;>
  refine ⟨_, ?_, e.1⟩
  refine ⟨BitVec.eq_of_toNat_eq ?_, by rw [length_toBytes]; exact Parser.feed_bytes_eq e⟩
  refine ⟨displacement_state hm e, base_within _ (field_lt ..) t.b, ?_, ?_,
  refine ⟨rfl, rfl, by simp, _, rfl, fun s m bs e f _ => ?_⟩
  refine ⟨rm, lt, fun t o u bs sc => ?_⟩
  refine ⟨rm, lt, fun t o u bs sc => ?_⟩
  revert e; simp only [addressSizeOf, Dialect.is64Bit]; cases d.mode <;> cases p <;> decide
  revert e; simp only [addressSizeOf, Dialect.is64Bit]; cases d.mode <;> cases p <;> decide
  rw [addressParser, if_neg (by simpa using wide)] at e
  rw [Bits.toBytes, List.range_eq_range', valueOf_lanes, show 8 * (n / 8) = n by omega]
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le ..) lt), Nat.mod_mod]
  rw [number_ofNumber _ (by omega)]
  rw [ok.scale]
  rw [q, n]
  rw [q]
  rw [q]
  rw [q]
  rw [run_displacement hm] at e
  rw [run_displacement hm] at e
  rw [this, addressParser, if_neg (by simpa using wide)]
  rw [valueOf_toBytes w]; exact BitVec.ofNat_toNat ..
  rw [← e.2, ofBytes_toBytes (by unfold Width at w; omega), zext_self]
  scale : how.dispUnit = dispScale s.head s.tuple
  show Bits.ofNat m (valueOf _) = _
  sib : how.sib → m.field 0 3 = 4
  simp
  simp [Bits.zext, show i < 64 by omega, hi]
  simp [displacement, run_bind, run_state, run_modrm e, run_ite, run_parse, run_pure, dispScale]
  simp [modrm, run_bind, run_head, e, run_pure]
  simp [modrmAddress32, run_bind, run_modrm, run_pure, run_head, run_long, run _ m, *]
  simp [modrmAddress32, run_bind, run_modrm, run_pure, run_head, run_long, run _ m, hm, this, rm,
  simp [Parser.signed, Parser.bytes, Parser.feed_bind', Parser.feed_pure, Parser.feed_byte,
  simp [Parser.signed, Parser.bytes, Parser.feed_bind', Parser.feed_pure]; rfl
  simp [Parser.signed, Parser.feed_bind', Parser.feed_pure, Option.bind_eq_some_iff] at e
  simp [Parser.unsigned, Parser.feed_bind', Parser.feed_pure, Option.bind_eq_some_iff] at e
  simp [run_displacement hm, f] at e
  simp [signedBytes, this, Bits.toBytes, Parser.feed_bytes_eq e]
  simp [signedBytes] at e
  simp [Written, baseless, a, f]; omega
  simp only [address16] at e
  simp only [address32] at e
  simp only [addressBytes, addressParser, RmField.baseNumber, RmField.base,
  simp only [addressBytes, addressParser] at e ⊢
  simp only [Bits.zext, BitVec.toNat_setWidth, this]
  simp only [DecodeM.addressSize, run_bind, run_head, run_dialect, Option.bind_some, addressSizeOf]
  simp only [displaced] at e
  simp only [field_byte]; omega
  simp only [modrmAddress16, run_bind, run_modrm hm, Option.bind_some, run_pure,
  simp only [modrmAddress32, run_bind, run_modrm hm, run_head, Option.bind_some, n, if_true] at e
  simp only [modrmAddress32, run_bind, run_modrm hm, run_head, Option.bind_some, n, run_long,
  simp only [originOf, Bool.false_eq_true, if_false, Option.bind_some]
  simp only [Parser.signed, Parser.feed_bind', this, Parser.feed_bytes, Option.bind_some,
  simp only [Parser.unsigned, Parser.feed_bind', ← length_toBytes v, Parser.feed_bytes,
  simp only [run, parse, Parser.feed_bind, Parser.feed_ret]; cases p.feed bs <;> rfl
  simp only [run_parse, Parser.feed_byte, Option.map_some, Option.bind_some, run_modrm hm,
  simp only [Within, bit3, bit4]; omega
  simp only [zext_self] at a l
  simp_all [run_displacement e, zext_self]
  simpa [byte] using
  simpa using nb
  split
  split <;> rename_i c
  split at e
  split at e
  split at e
  split at e <;> obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e <;> rfl
  split at e <;> rename_i c
  split at e <;> rename_i c
  split at e <;> split at e <;> rename_i c <;> simp at c
  unfold rm16 at e
  {how : Writing} (hm : s.head.modrm = some m)
  | cons x xs ih =>
  | nil => decide
  | none =>
  | some base =>
  | succ k ih =>
  | zero => exact (Nat.mod_one _).symm
  · cases (Parser.signed 8).feed bs <;> rfl
  · cases bs; · cases e
  · cases e
  · cases e
  · cases e
  · cases e
  · cases e
  · cases signed0.symm.trans e
  · exact (baseless_complete hm (by decide) (by simp_all) e 4 [_]).weaken (Nat.le_refl _)
  · exact (baseless_complete hm (by decide) (by simp_all) e 5 []).weaken (Nat.le_succ _)
  · exact (gpr_parts l u).2
  · exact k
  · exact k
  · exact noIndex_complete hm r sc t ok rfl e
  · exact within_low (Nat.succ_pos 7) _
  · have k := fun how ok => based_complete (how := how) hm r sc width16 ok nb e (m.field 0 3) []
  · obtain ⟨b, tail, rfl, e, q⟩ := readSib hm n e
  · obtain ⟨base, b, x, w⟩ := address16_complete hm r sc e
  · obtain ⟨e, q⟩ := read32 hm n e
  · obtain ⟨m0, rm, lt, tail, rest, run⟩ := baseless_sound (scale := how.dispUnit) width16 e
  · obtain ⟨q, base, b, x⟩ := address32_within hm t e
  · obtain ⟨rm, lt, r⟩ := absolute_sound (d := d) (how := how) hm mod e
  · obtain ⟨rm, lt, r⟩ := absolute_sound (d := d) (how := how) hm mod e
  · obtain ⟨rm, lt, r⟩ := address16_sound (d := d) hm mod e x4
  · obtain ⟨rm, lt, r⟩ := based_sound (d := d) hm mod rfl c.1 e b
  · obtain ⟨rm, lt, r⟩ := withSib_sound (d := d) hm mod e b
  · obtain ⟨rm, lt, r⟩ := withSib_sound (d := d) hm mod e b
  · obtain ⟨rm, lt, r⟩ := withSib_sound (d := d) hm mod e b
  · obtain ⟨rm, lt, sib, r⟩ := address32_sound hm mod e b (by rw [x, x4]; rfl)
  · obtain ⟨xs, a, l⟩ := signed_complete (n := 64) (bits := bits) (by unfold Width at w; omega)
  · obtain ⟨xs, e', rfl⟩ := Option.map_eq_some_iff.1 e
  · rfl
  · rw [(gpr_parts (field_lt b 0) t.b).1]
  · simp at nb
  · simp at nb
  · simp only [address32, c, Bool.false_eq_true, if_false]
  · simp only [baseFrom, withSib, Bool.false_eq_true, if_false, (gpr_parts (field_lt b 0) t.b).1]
  · simpa [originOf, baseFrom, address32, (gpr_parts (field_lt m 0) t.b).1, n, sib] using
  · split at e; · cases e
  ∀ t o u bs, dispScale h t = scale →
  ∃ rb, o = some rb ∧ rb.rest.length + rest.length ≤ bs.length ∧
  ⟨rb, e, Nat.le_trans l le, fun k => (pq k).2 ▸ x (pq k).1⟩
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Constants and addresses, written and read. -/
/-- A way to write that needs no more than the ModRM byte `m` gave. -/
/-- The ModRM byte holds the fields, if they fit. -/
/-- The upper bits of register number `n` are among those of `m`. -/
/-- These bytes read as the address. -/
/-- What a written displacement reads as. -/
/-- Writing takes no more bytes than reading took from `bs`, and gives these fields if `exact`. -/
@[expose] public section
def addressParser (sz : Size16Up) : DecodeM ModrmAddress :=
def addressSizeOf (d : Dialect) (p67 : Bool) : Size16Up :=
def baseFrom (noBase : Bool) (n : Nat) : Option Gpr :=
def Displaces (scale bits : Nat) (noBase : Bool) (rb : RmBytes) (rm : Nat) (sib : List Byte)
def Exact (m : Byte) (how : Writing) : Prop :=
def Holds (m : Byte) (rb : RmBytes) : Prop :=
def originOf (x4 : Nat) (m : ModrmAddress) : AddrOrigin :=
def run (m : DecodeM α) (s : DecodeState) (bs : List Byte) :
def scales : List Nat := [1, 2, 4, 8, 16, 32, 64, 128]
def Spells (d : Dialect) (h : Head) (scale : Nat) (p : DecodeM ModrmAddress) (xs : List Byte)
def valueOf (xs : List Byte) : Nat := xs.foldr (fun x v => x.toNat + 2 ^ 8 * v) 0
def Width (n : Nat) : Prop := n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64
def Within (n m : Nat) : Prop := n < 32 ∧ bit3 n ≤ bit3 m ∧ bit4 n ≤ bit4 m
def Written (o : Option RmBytes) (bs rest : List Byte) (exact : Prop) (form rm : Nat) : Prop :=
end
end
end X86.Encode
include hm
include hm mod
include r sc
module
namespace X86.Encode
omit hm mod in
omit r sc in
open Insn Decode DecodeM
public import X86.Proofs.Encode.Head
section
section
structure Modest (s : DecodeState) (m : Byte) (how : Writing) : Prop where
theorem absolute_sound (e : baseless 5 [] 32 disp = some rb) :
theorem address16_complete (e : run modrmAddress16 s bs = some ((A, s'), rest)) :
theorem address16_sound {origin} (e : address16 how disp origin = some rb)
theorem address32_sound {origin} (e : address32 d.is64Bit how disp origin = some rb)
theorem address32_within (t : Tidy s.head) (e : run modrmAddress32 s bs = some ((A, s'), rest)) :
theorem address_complete {size} (t : Tidy s.head) (x4 : size = .b16 → s.head.x4 = 0)
theorem address_sound {size origin sib}
theorem base_within (noBase) {low up} (l : low < 8) (u : up % 8 = 0 ∧ up < 32) :
theorem based_complete {bits low k : Nat} (w : Width bits) (ok : Modest s m how)
theorem based_sound {base low} (l : low = Gpr.number base % 8) (n : low ≠ 4)
theorem baseless_complete {bits} (w : bits ≤ 64) (f : m.field 6 2 = 0)
theorem baseless_sound {rm sib scale bits disp rb} (w : Width bits)
theorem displaced_complete {bits form} (w : Width bits) (le : form ≤ m.field 6 2)
theorem displaced_sound {rm sib form scale bits disp rb} (w : Width bits)
theorem displacement_state {m noBase bits x} (hm : s.head.modrm = some m)
theorem field_lt (b : Byte) (i) : b.field i 3 < 8 := by rw [field_eq]; omega
theorem gpr_lt (r) : Gpr.number r < 32 := by cases r <;> decide
theorem gpr_parts {low up} (_ : low < 8) (_ : up % 8 = 0 ∧ up < 32) :
theorem has_base {form low k f : Nat} (n : max form (flag (low == k)) ≠ 0 → f ≠ 0) :
theorem length_toBytes {n} (x : Bits n) : x.toBytes.length = n / 8 := by simp [Bits.toBytes]
theorem long_of_b64 {d p} (e : addressSizeOf d p = .b64) : d.is64Bit = true := by
theorem noIndex_complete {b : Byte} {noBase long} (t : Tidy s.head) (ok : Modest s m how)
theorem noSib_complete (t : Tidy s.head) (n : m.field 0 3 ≠ 4) (ok : Modest s m how)
theorem number_ofNumber : ∀ n < 32, Gpr.number (Gpr.ofNumber n) = n := by decide
theorem ofBytes_one (b : Byte) : Bits.ofBytes 8 [b] = b := by simp [Bits.ofBytes, Bits.ofList]
theorem ofBytes_toBytes {n} (w : n % 8 = 0) (m) (x : Bits n) :
theorem ofNumber_low (r) : Gpr.ofNumber (Gpr.number r % 8 + upper (Gpr.number r)) = r := by
theorem ofNumber_number (r) : Gpr.ofNumber (Gpr.number r) = r := by cases r <;> rfl
theorem read16 (e : run modrmAddress16 s bs = some ((A, s'), rest)) :
theorem read32 (n : m.field 0 3 ≠ 4) (e : run modrmAddress32 s bs = some ((A, s'), rest)) :
theorem readSib (n : m.field 0 3 = 4) (e : run modrmAddress32 s bs = some ((A, s'), rest)) :
theorem rm16_sound {base n} {index : Option Index}
theorem run_addressSize :
theorem run_bind (m : DecodeM α) (f : α → DecodeM β) :
theorem run_change (f) : run (change f) s bs = some (((), f s), bs) := Parser.feed_ret ..
theorem run_dialect : run dialect s bs = some ((s.dialect, s), bs) := Parser.feed_ret ..
theorem run_displacement {m} (e : s.head.modrm = some m) (noBase bits) :
theorem run_head : run head s bs = some ((s.head, s), bs) := Parser.feed_ret ..
theorem run_invalid : run (DecodeM.invalid : DecodeM α) s bs = none := by cases bs <;> rfl
theorem run_ite (c : Prop) [Decidable c] (p q : DecodeM α) :
theorem run_long : run in64BitMode s bs = some ((s.dialect.is64Bit, s), bs) := Parser.feed_ret ..
theorem run_mayReject (c) : run (mayReject c) s bs = none := by cases bs <;> rfl
theorem run_modrm {m} (e : s.head.modrm = some m) : run modrm s bs = some ((m, s), bs) := by
theorem run_parse (p : Parser α) :
theorem run_pure (a : α) : run (pure a) s bs = some ((a, s), bs) := Parser.feed_ret ..
theorem run_require (b) :
theorem run_state : run state s bs = some ((s, s), bs) := Parser.feed_ret ..
theorem scale_code (c) : [Scale.x1, .x2, .x4][Scale.shift c]?.getD .x8 = c := by cases c <;> rfl
theorem scale_lt (c) : Scale.shift c < 4 := by cases c <;> decide
theorem short_back : scales.all fun c => (List.range 256).all fun n =>
theorem short_fits {c} (hc : c ∈ scales) (b : Byte) :
theorem short_of_b16 {d p} (e : addressSizeOf d p = .b16) : d.is64Bit = false := by
theorem sib_complete (t : Tidy s.head) (n : m.field 0 3 = 4) (ok : Modest s m how)
theorem sib_fields (c) (index) {low} (_ : low < 8) :
theorem signed0 : (Parser.signed 0).feed bs = some (0#64, bs) := by
theorem signed8 (b) : (Parser.signed 8).feed (b :: bs) = some (Bits.sext 64 b, bs) := by
theorem signed_complete {n bits x} (le : bits ≤ n) (le' : n ≤ 64)
theorem signed_sound {n bits} {v : Bits n} {xs} (w : Width bits)
theorem unsigned_complete {n x} (e : (Parser.unsigned n).feed bs = some x) :
theorem unsigned_sound {n} (w : n % 8 = 0) (v : Bits n) :
theorem valueOf_lanes {n} (x : Bits n) (k j) :
theorem valueOf_lt (xs) : valueOf xs < 2 ^ (8 * xs.length) := by
theorem valueOf_toBytes {n} (w : n % 8 = 0) (x : Bits n) : valueOf x.toBytes = x.toNat := by
theorem vsib_complete {size} (t : Tidy s.head) (wide : size ≠ .b16) (n : m.field 0 3 = 4)
theorem vsib_sound {size scale index base} (wide : size ≠ .b16)
theorem width16 : Width 16 := by simp [Width]
theorem width32 : Width 32 := by simp [Width]
theorem within_low {n} (_ : n < 8) (k) : Within n k := by simp only [Within, bit3, bit4]; omega
theorem withSib_complete {b : Byte} {noBase} (t : Tidy s.head) (ok : Modest s m how)
theorem withSib_sound {scale index base} (e : withSib how scale index disp base = some rb)
theorem Written.weaken {o bs' rest form rm rm'} {p q : Prop} (w : Written o bs rest p form rm)
theorem zext_self {n} (x : Bits n) : x.zext n = x := BitVec.setWidth_eq x
theorem zext_zext {n} (le : n ≤ 64) (v : Bits n) : (v.zext 64).zext n = v := by
variable (r : m.field 6 2 ≠ 3) (sc : dispScale s.head s.tuple ∈ scales)
variable {d : Dialect} {h : Head} {m : Byte} {how : Writing} {disp : Bits 64} {rb : RmBytes}
variable {m : Byte} {disp : Bits 64} {s' : DecodeState} {rest : List Byte} {A : ModrmAddress}
variable {α β : Type} {s : DecodeState} {bs : List Byte}
