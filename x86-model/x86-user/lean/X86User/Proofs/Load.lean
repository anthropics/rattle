





















































































































































          (processImage p l boot launch x).stackTop - 9 - launch.path.length :=
          ≤ stackTop launch x) ∧
        ((stack p l boot launch x).bytes (stackTop launch x))) := by
        ((stack p l boot launch x).fullAuxv (stackTop launch x)).filter (·.1 == 33#64) = [] := by
        (c.space_below (a := vdso p l boot launch x + i) (by omega)).trans (if_pos inside)
        (fun found => (mappingAt_found found).2) fun found => ?_))
        (imageSpan i).count).one
        (program boot launch x f e) boot launch x) boot launch x := by
        (Stack.cStrings (launch.args ++ launch.env)).length =
        (vdsoPages p l boot launch x) 0 := by
        => Option.some.inj same ▸ interpreter_fits good own found ?_,
        a ≤ max (max t.stop up) u.stop) := by
        else place boot launch x [p] ((i.elf.stop - i.elf.start) / 4096) - i.elf.start := by
        if_neg (by rw [c.program.span_iff]; omega), if_pos inside, pages, page, found]
        Image.place, Elf.Kind.lowest, kind, named, maxShift, ARCH_MMAP_RND_BITS_MAX] <;> omega
        Image.place, Elf.Kind.lowest, kind, named, pageBytes] <;> omega
        Image.start, Image.stop,
        launch.auxvOn boot.fsgsbase := by
        p.stop + (i.stop - i.start) + 2 ^ 31 ≤ 117281240292690 ∨
        some ⟨a / pageBytes, true, false, false, .normal⟩
        spared_bounds (by simpa [fixed] using fits : e.sparedBy f i.elf launch.interpreter)⟩
        wanted boot launch x e + (e.stop - e.start) / 4096 * 4096 = mmapBase boot launch * 4096 ∨
        wanted boot launch x e = legacyBase launch x * 4096 := by
        wanted boot launch x e ≤ ELF_ET_DYN_BASE + 2 ^ 40 := by
        ≤ max i.start (vdso p l boot launch x) := by
        ⟨vdso p l boot launch x / pageBytes, pagesFor v.image.size⟩ := by
      ((stack p l boot launch x).bytes (stackTop launch x)) :=
      ((stack p l boot launch x).bytes (stackTop launch x)) := by
      ((stack p l boot launch x).layout (stackTop launch x)).randomAddr = launch.fixedRandom := by
      ((stack p l boot launch x).layout (stackTop launch x)).randomAndPlatform.length = 23 := rfl
      (1 + n ≤ min down t.first → min down t.first ≤ a + n ∧ a + n ≤ down) ∧
      (1 ≤ a ∧ a + n ≤ down ∨ up ≤ a ∧ a ≤ max t.stop up + n + u.count ∧
      (by simpa [movable] using fits : e.fitsWith i.elf.needs ∧ e.leavesRoom i.elf)
      (fun covered => absurd (c.program.covers_within covered) (by unfold pageBytes; omega)) ?_
      (i.elf.kind = .dyn → i.start = place boot launch x [p] (imageSpan i).count) := by
      (k + boot.guard + launch.stackPages boot.settings) * 4096 < stackTop launch x) := by
      (mmapBase boot launch + launch.stackPages boot.settings) * 4096 + boot.guard * 4096
      (Option.any_eq_true _ _).1 ((Bool.or_eq_true_iff.1 ok.1).resolve_left (by simp [named]))
      (p := program boot launch x f e) (x := x) ok.1 :)
      (q.layout top).stringsAddr ∧
      (segments.map (·.pageStart)).headD 0 % 4096 = 0 := by
      (spare + (p.elf.maxAlignment + p.elf.skew p.file) / 4096 - 1) = true := by
      (t.stop + n < down → a + n = down) := by
      (top - 8 - (cStrings q.strings).length) / 16 * 16 - 23 := rfl
      (vdso p l boot launch x + (vdsoPages p l boot launch x).count * 4096) ∧
      (vdsoPages p l boot launch x).first = vdso p l boot launch x / 4096) := by
      + (Stack.cStrings (launch.args ++ launch.env)).length
      + 8 * (launch.args ++ launch.env).length
      + launch.path.length + 16 * (stack p l boot launch x).auxv.length + 160 :=
      0 < boot.lowestPage ∧ 2 ^ 23 ≤ boot.stackRoom := by
      0 < i.start ∧ min p.stop i.stop ≤ max p.start i.start ∧ i.stop + 2 ^ 31 ≤ 117281240292690
      0x655555554000 + e.stop ≤ i.start + e.start) := by
      1 + count ≤ᵇ stop && stop ≤ᵇ down && taken.all (·.disjoint ⟨stop - count, count⟩)) 0
      a < vdso p l boot launch x + (vdsoPages p l boot launch x).count * 4096 := by
      all_goals simp <;> omega
      by simp [processImage, found, page]⟩
      by simp [processImage, pages],
      c.mapped_interpreter found, fun a above _ => ?_, c.linked i found⟩
      cases kind : e.kind <;> cases i.elf.kind <;> simp [program, minBrk, ELF_ET_DYN_BASE,
      cases kind : e.kind <;> simp [program, minBrk, ELF_ET_DYN_BASE, Image.start, Image.stop,
      clear valid
      Elf.parseInterpreter launch.interpreter = some i.elf ∧
      else (mappingAt p (a / 4096)).or (l.bind (mappingAt · (a / 4096))) := by
      else none)
      exact (mappingAt_found there).2
      exact absurd below (Nat.not_lt.2 above)
      exact congrArg (_ :: ·) unused
      exact ih (Nat.lt_of_succ_lt_succ within)
      exact ih order member
      exact Nat.le_trans above (Nat.le_trans first.start_le_stop (ih order member))
      exact unused
      exact ⟨(mappingAt_found found).1, by omega⟩
      exact ⟨(mappingAt_found found).1, by omega⟩
      fun _ same => Option.some.inj same ▸ ?_, fun _ _ => ?_, ?_, ok.2, pid, good⟩
      fun h => ⟨h.2.2, h.2.1⟩
      fun s _ h => ?_⟩
      fun s m u d f => absurd ⟨⟨u, d⟩, f⟩ (none s m)⟩
      good⟩
      have := c.interpreter_apart rfl
      have := c.keys y member
      have := high _ (.tail _ (List.mem_map_of_mem m)); omega, high _ (.head _)⟩)
      have := size h (.head _)
      have inside := (c.interpreter i rfl).1.covers_within (mappingAt_found found).2
      have inside := (Segment.covers_iff.1 covered).1
      have later := ordered_member order member
      have mapped :=
      have ⟨k, member, same⟩ := List.mem_map.1 member
      i.base = if i.elf.kind == .exec then 0
      i.elf.stop ≤ 6 * 2 ^ 40 ∧ (i.elf.stop < p.start ∨ p.stop ≤ 6 * 2 ^ 40)) :
      i.stop + e.maxAlignment + e.skew f ≤ 0x555555554000 ∨
      if (vdsoPages p l boot launch x).contains (a / pageBytes) then
      if a.toNat <ᵇ stackTop launch x then (processImage p l boot launch x).byteAt a.toNat
      k * 4096 < vdso p l boot launch x + (vdsoPages p l boot launch x).count * 4096 :=
      k.segment.memSize ≠ 0 := by
      Launch.stackPages, 
      Launch.strings]
      leb_iff, List.all_eq_true] at m own high
      min i.stop (vdso p l boot launch x + (vdsoPages p l boot launch x).count * 4096)
      mmapBase boot launch < 1 + (e.stop - e.start) / 4096 ∧
      Nat.add_comm]
      Nat.add_lt_add_left this.1 _, fun _ => base, nofun⟩
      Nat.le_add_right ..
      obtain ⟨i, rfl, there⟩ := Option.bind_eq_some_iff.1 found.2
      obtain ⟨m, mapped⟩ := Option.isSome_iff_exists.1 mapped
      omega
      omega
      omega
      omega
      omega
      omega
      omega)))
      over_reaches (same ▸ size k (.tail _ member)) (.inr past)
      PageRange.disjoint, Bool.and_eq_true, leb_iff, List.all_eq_true] at none own low
      pagesFor, taskSize, pageBytes]
      refine (List.all_eq_true (l := launch.auxvOn boot.fsgsbase)).2 fun y member => ?_
      refine .inl (Bool.or_eq_true_iff.2 ((Option.or_eq_some_iff.1 mapped).imp
      refine .inr ⟨?_, .inl rfl⟩
      refine ⟨⟨_, mapped⟩, ?_⟩
      repeat' split
      revert fits
      revert fits more spared
      rw [byteAt_eq mapped, c.stored_below (by omega), image, imageWith, Table.get_ofFn,
      rw [List.find?_cons_of_neg (by rw [Segment.covers_iff]; omega)]
      rw [page]
      rw [stack, found]
      rw [← Nat.add_assoc, Nat.add_right_comm]
      s ≤ a + count ∧ a + count ≤ down
      simp [File.get, within]
      simp [processImage, PageRange.contains, pageBytes] at inside ⊢
      simp [vdsoPages, found]
      simp only [Launch.baseBelow, minStackRoom,
      simp only [pages, pagesFor, pageBytes]
      simp only [Segment.parts, Segment.pageStart, Segment.pageEnd, pageBytes, beq_iff_eq] at *
      simp only [wanted, named, Option.isSome_some, if_true]
      simp_all [loaderAuxKeys]
      some (byteAfter a ((image p l boot launch x).get a)
      some ⟨(i.base + a) / 4096, g.readable, g.writable, g.executable, .normal⟩ := by
      some ⟨a / pageBytes, true, true, p.elf.executableStack, .normal⟩ := by
      some ⟨a / pageBytes, true, writable, executable, .normal⟩) :
      split <;> omega
      Stack.Args.path_eq c.positive
      top t.stop (.tail _ (List.mem_filter.2 ⟨List.mem_map_of_mem m, decide_eq_true le⟩))
      unfold Elf.needs hugePage
      unfold pageBytes
      unfold Segment.pageEnd pageBytes
      up ≤ᵇ first && taken.all (·.disjoint ⟨first, count⟩)) ((taken.map (·.stop)).foldl max up)
      ∀ c ∈ up :: taken.map (·.stop), up ≤ c → Free taken c count → a ≤ c) ∧
      ⟨by simp [processImage, pages], .inl ?_⟩, fun _ above below => ?_,
      ⟨by simpa [fixed] using base, by simpa [fixed, Elf.Kind.lowest] using Elf.lowest_le other,
      ⟨rfl, rfl, rfl⟩, rfl⟩
    ((i.elf.stop - i.elf.start) / 4096) * 4096 := by
    ((i.elf.stop - i.elf.start) / 4096)).one.2
    ((imageSpan i).first + (imageSpan i).count) * 4096 = i.stop := by
    ((regs p l boot launch x).gpr.get .rsp) launch.path launch.args launch.env
    ((rest.filter (!·.segment.isEmpty)).map (·.segment)) (fun old s => s.over old)
    ((stack p l boot launch x).fullAuxv (stackTop launch x)) := by
    ((stack p l boot launch x).fullAuxv (stackTop launch x)).filter (!loaderAuxKeys.contains ·.1) =
    ((vdsoPages p l boot launch x).count = 0 ∨
    (1 ≤ a ∧ a + count ≤ down ∨ up ≤ a ∧
    (alone : e.interpreter = none) : e.skew f ≤ 4096 := by
    (alone : e.interpreter = none) : ∀ g ∈ e.segments, firstAddr f / 4096 * 4096 ≤ g.addr := by
    (argBlock a args env auxv).length = 8 * ((args ++ env).length + 2 * auxv.length + 5) := by
    (below : a < stackTop launch x) :
    (covered : g.contains a = true) : segments.find? (·.contains a) = some g := by
    (cStrings (first ++ second)).length = (cStrings first).length + (cStrings second).length := by
    (cStrings (q.args ++ q.env)).length = top - 9 - q.path.length := by
    (e : y.pageIn k q = some m) : k = 0 ∧ y.pages.get q = some m := by
    (e.kind = .dyn → e.start + e.totalSize + e.maxAlignment ≤ 6 * 2 ^ 40) ∧
    (e.kind = .exec → i.stop ≤ e.start ∨ e.stop ≤ i.start) ∧ (e.kind = .dyn → i.stop = 0 ∨
    (each : ∀ a ∈ numbers, P a) : P (numbers.foldl max low) := by
    (each : ∀ g ∈ old, a ≤ g.addr) : ∀ g ∈ s.over old, a ≤ g.addr := fun g member => by
    (findRoom_found [imageSpan p] (mmapBase boot launch) (legacyBase launch x)
    (found : Found (taken.map imageSpan) y.mmapBase y.legacyBase q.count q.first) :
    (found : interpreter p boot launch x = some i)
    (found : load boot f launch x = some s) : Loaded s boot f launch := by
    (fun _ => rfl) auxv
    (fun a =>
    (i.elf.kind = .dyn → i.start = place boot launch x [p] (imageSpan i).count)
    (l : List α) : (l.flatMap f).length = k * l.length := by
    (launch.auxvOn boot.fsgsbase).filter (·.1 == key) = [] :=
    (legacyBase launch x) (vdsoCount boot)
    (links : launch.InterpreterFor p.elf l) :
    (low : 0 < boot.lowestPage)
    (low : i.elf.kind = .dyn → i.elf.start = 0 ∨
    (mapped : (pages p l boot launch x).get (a / pageBytes) =
    (mapped : y.pages.get (a / pageBytes) = some ⟨frame, true, writable, executable, .normal⟩)
    (min t.stop (a + n) ≤ max t.first a ∧ min u.stop (a + n) ≤ max u.first a) ∧
    (mmapBase boot launch = 0 ∨ 0x155555556 ≤ mmapBase boot launch ∧
    (motive := fun old : List Segment => ∃ g ∈ old, g.memSize ≠ 0 ∧ h.segment.addr < g.pageEnd)
    (ok : (p.elf.interpreter.isNone || (Elf.parseInterpreter launch.interpreter).any fits)) :
    (over_reaches (old := []) (size h (.head _)) (.inl (by
    (pages p l boot launch x).get (a / pageBytes) =
    (pages p l boot launch x).get (a / pageBytes) =
    (past : a < s.pageEnd ∨ ∃ g ∈ old, g.memSize ≠ 0 ∧ a < g.pageEnd) :
    (pid : isTaskId x.pid = true) (good : boot.settings.valid) :
    (place : frame * 4096 + a % 4096 = b) : y.byteAt a = some (y.contents.get b) := by
    (pointers a strings).length = strings.length + 1 := by
    (processImage p l boot launch x).byteAt a =
    (processImage p l boot launch x).contents.get a = 0#8 := by
    (processImage p l boot launch x).Fixed boot launch := by
    (processImage p l boot launch x).foundAt boot (p :: l.toList)
    (processImage p l boot launch x).foundAt boot [] (imageSpan p)
    (processImage p l boot launch x).foundAt boot [p] (imageSpan i) spare = true := by
    (processImage p l boot launch x).SegmentsMapped i := by
    (processImage p l boot launch x).Valid boot p.file launch where
    (q.count + spare)) := high s m (by omega) d fun t m => by have := f t m; omega
    (q.layout top).randomAddr + (q.layout top).randomAndPlatform.length ≤
    (q.layout top).stringsAddr + (cStrings q.strings).length ≤ top := by
    (regs p l boot launch x).gpr.get .rsp = .ofNat 64 (rsp p l boot launch x) :=
    (segments.map (·.pageStart)).headD 0 ≤ g.pageStart := by
    (segments.map (·.pageStart)).headD 0 ≤ highest 0 segments ∧
    (stack p l boot launch x).top_le (stackTop launch x)
    (try split) <;> omega
    (vdsoPages p l boot launch x).count = vdsoCount boot ∧
    (x : LoaderChoices) (low high : Nat) : Prop :=
    (x : LoaderChoices) : Prop where
    (∃ kind headers, ofHeaders f kind headers = some e) ∧ e.fitsWith 0 := by
    + (cStrings (q.args ++ q.env)).length + 8 * (q.args ++ q.env).length + q.path.length
    + 16 * q.auxv.length + 160 := by
    0 < i.base + a ∧ i.start ≤ i.base + a ∧ i.base + a < i.stop := by
    0 < mmapBase boot launch ∧
    0x2AAAAAAAB ≤ legacyBase launch x ∧ legacyBase launch x < 0x2AAAAAAAB + 2 ^ 32 := by
    2 ^ 47 ≤ stackTop launch x + 2 ^ 34 ∧ stackTop launch x + 4096 ≤ 2 ^ 47 := by
    < stackTop launch x) :
    < stackTop launch x) {b} :
    a / e.maxAlignment * e.maxAlignment ≤ a ∧
    a < a / e.maxAlignment * e.maxAlignment + e.maxAlignment := by
    absurd (c.covers_within (mappingAt_found found).2) (by omega)
    all_goals
    all_goals
    all_goals
    Apart p boot launch x (vdso p l boot launch x)
    Bool.not_eq_true', Bool.eq_false_iff, ne_eq, leb_iff]
    Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, leb_iff,
    by simp only [processImage, pageBytes]; omega⟩
    by simp only [processImage, pageBytes]; omega⟩
    byteAfter a ((image p l boot launch x).get a)
    byteAfter a b ((stack p l boot launch x).bytes (stackTop launch x)) = b :=
    byteAfter a b (q.bytes top) = b := by
    byteAfter b ((image p l boot launch x).get b)
    byteAfter x b ((List.range' a bytes.length).zip bytes) = b := by
    byteAfter x b (first ++ second) = byteAfter x (byteAfter x b first) second := List.foldl_append
    byteAt_eq (space_stack (p := p) (l := l) above below)]
    byteOf i (i.base + a) = g.byte i.file a := by
    cases (alone : l = none)
    cases boot.vdsoFile
    cases boot.vdsoFile <;> exact congrArg (_ :: ·) (c.unused (by decide))
    cases boot.vdsoFile <;> exact congrArg (_ :: ·) (c.unused (by decide))
    cases boot.vdsoFile <;> simp [Launch.auxvOn]
    cases i with
    cases mapped
    cases mapped
    cases member with
    cases member with
    cases other.symm.trans same
    Checked (program boot launch x f e) (interpreter
    clear base
    e.stop + more + 2 ^ 31 ≤ 117281240292690 := by
    ELF_ET_DYN_BASE < p.place + p.elf.maxAlignment ∧ p.place < ELF_ET_DYN_BASE + maxShift
    exact (c.interpreter i rfl).1.byteOf_zero (by omega)
    exact .inl (by omega)
    exact absurd ((c.interpreter i found).1.covers_within covered) (by unfold pageBytes; omega)
    exact absurd (c.within member covered) (by omega)
    exact Bool.eq_false_iff.2 fun covered => absurd (c.program.covers_within covered) (by omega)
    exact c.found_alone movable links
    exact c.rsp_eq
    exact List.filter_eq_nil_iff.1 none y member (beq_iff_eq.2 same)
    exact Nat.le_trans first.start_le_stop (ordered_member (ordered_cons.1 order).2 member)
    exact ⟨by omega, ⟨by omega, by omega, by omega⟩, fun _ same => by cases same; omega⟩
    exact ⟨by omega, ⟨by omega, by omega, by omega⟩, nofun⟩
    exact ⟨free, .inl (by omega), fun s m u d f => by have := high s (.inr ⟨m, ⟨u, d⟩, f⟩); omega⟩
    exact ⟨g, by simp [*]⟩
    exact ⟨Nat.le_trans g.start_le_stop (stop_le_highest (.head _)), Nat.mul_mod_left ..⟩
    exact ⟨rfl, by omega⟩
    exact ⟨rfl, by omega⟩
    exact ⟨this.1, .inr ⟨this.2, fun c m u f => low c (.inr ⟨m, u, f⟩)⟩,
    exact ⟨valid.1.2, (Bool.and_true _).trans valid.1.1.1.2⟩
    false_implies, implies_true, and_true] at found ⊢
    false_implies, implies_true, and_true] at found ⊢
    Fits i ∧ i.start < i.stop ∧ (i.elf.kind = .exec → i.base = 0) ∧
    fits.byteOf_eq member covered]
    fits.mappingAt_eq member covered] at mapped
    Found taken down up count (findRoom taken down up count) := by
    fun _ each s member => over_above ?_ each
    fun _ past _ member =>
    g.contains (a / pageBytes * pageBytes) = true := by
    generalize List.foldl max 0 _ = b at *
    generalize List.foldl max up _ = b at *
    generalize List.foldl min b _ = a at *
    have : Free taken a count ∧ up ≤ a := own.elim (fun e => e ▸ ⟨fun t m => by
    have : i.elf.start + i.elf.totalSize < Elf.needs i.elf := by
    have := (base_bounds c.settings launch x).2
    have := (c.beside i rfl).imp (·.2) (·.2.2)
    have := (mem_mappings (g := h) (found ▸ List.mem_cons_self)).1
    have := And.intro (c.interpreter i rfl).1.span found.two
    have := And.intro (c.space_mapped mapped) (places launch x)
    have := And.intro (c.space_mapped mapped).1 (c.space_mapped mapped').1
    have := And.intro (c.vdsoPages_within inside) c.vdso_apart.2.1
    have := And.intro i.elf.span_le i.elf.bounds.1
    have := c.aligned
    have := c.interpreter_apart rfl
    have := c.low_bounds
    have := c.low_bounds
    have := c.span
    have := c.vdso_apart.2.2 i found
    have := found.one
    have := fun le =>
    have := h.2 t m
    have := high s (.tail _ m)
    have := List.all_eq_true.1 valid k member
    have := wanted_alone boot launch x named
    have apart := And.intro c.vdso_apart.1 (And.intro c.vdso_apart.2.1 c.low_bounds)
    have bounds : v.image.size < 2 ^ 30 := v.size.isLt
    have bounds := And.intro (c.space_mapped mapped) (places launch x)
    have bounds := And.intro (c.space_mapped mapped) (places launch x)
    have bounds := And.intro (slide_bounds x) c.heap
    have bounds := And.intro c.low_bounds (And.intro c.room (places launch x))
    have bounds := And.intro c.low_bounds (places launch x)
    have bounds := And.intro c.room (places launch x)
    have fits := fits_bounds parsed.made.2
    have fresh : 2 ^ 35 ≤ ((processImage p l boot launch x).machine boot launch).kernel.nextFrame :=
    have more (movable : i.elf.kind = .dyn) := And.imp_left fits_bounds
    have named : e.interpreter = none := (found ▸ links (boot := boot)
    have none :
    have order := And.intro (c.vdsoPages_within inside) c.vdso_apart.2.1
    have order := c.interpreter_apart found
    have order := places launch x
    have own : Fits (program boot launch x f e) := ⟨Elf.parse_ordered parsed, ?_, ?_⟩
    have page : vdso p l boot launch x / pageBytes * pageBytes = vdso p l boot launch x := by
    have pages : vdsoPages p l boot launch x =
    have path : ((stack p l boot launch x).layout (stackTop launch x)).stringsAddr +
    have place := c.space_mapped (State.pageIn_lone rfl mapped).2
    have size : v.image.size ≤ (vdsoPages p l boot launch x).count * 4096 := by
    have spared (fixed : i.elf.kind = .exec) : i.base = 0 ∧ 4096 ≤ i.elf.start ∧ _ :=
    have want : ELF_ET_DYN_BASE ≤ wanted boot launch x e ∧
    have ⟨_, _, free⟩ := own.resolve_left (by omega)
    have ⟨_, mapped'⟩ := State.pageIn_lone rfl mapped'
    have ⟨_, mapped⟩ := State.pageIn_lone rfl mapped
    have ⟨_, member, covered⟩ := segmentAt_found found
    have ⟨_, order⟩ := ordered_cons.1 order
    have ⟨_, same, fits⟩ :=
    have ⟨_, u, there, q⟩ := each t inside
    have ⟨above, order⟩ := ordered_cons.1 order
    have ⟨fits, bounds⟩ := c.interpreter i found
    have ⟨i, found, covered⟩ := (Option.any_eq_true _ _).1 covered
    have ⟨named, _, other, base⟩ := interpreter_found found
    have ⟨own, high⟩ := largest ((down :: taken.map (·.first)).filter fun stop =>
    have ⟨own, low⟩ := least ((up :: taken.map (·.stop)).filter fun first =>
    have ⟨path, named⟩ : ∃ path, e.interpreter = some path := Option.isSome_iff_exists.1 named
    have ⟨s, m⟩ := List.isEmpty_eq_false_iff_exists_mem.1 (Bool.eq_false_iff.2 some)
    have ⟨top, high⟩ := largest (taken.map (·.stop)) up
    high + launch.stackPages boot.settings * 4096 + boot.guard * 4096 ≤ stackTop launch x
    highest_induction (P := (· % 4096 = 0)) rfl fun _ _ => Nat.mul_mod_left _ _⟩
    i.base ≤ a ∧ g ∈ i.elf.segments ∧ g.contains (a - i.base) = true := by
    i.elf.kind = .dyn ∧ i.stop - i.start ≤ 6 * 2 ^ 40 ∧
    if_neg (by rw [c.program.span_iff]; omega), if_neg (by rw [c.vdsoPages_iff]; omega)]
    if_neg (by rw [c.program.span_iff]; omega), if_neg other, Option.map_some,
    if_pos (c.program.span_iff.2 (by omega)), c.program.byteOf_eq member covered]
    if_pos fixed, by simp [processImage, legacyBase, fixed]⟩
    intro covered
    l = none ∧ p.stop ≤ mmapBase boot launch * 4096 ∧ 2 ^ 31 ≤ p.start
    l.foldl max a ∈ a :: l ∧ ∀ b ∈ a :: l, b ≤ l.foldl max a :=
    launch.InterpreterFor p.elf (interpreter p boot launch x) := by
    launch.stackPages boot.settings * 4096 + boot.guard * 4096 + 2 ^ 34 ≤ 23456248058538 := by
    launch.stackPages boot.settings * 4096 + boot.guard * 4096 + 2 ^ 34 ≤ 23456248058538 ∧
    leb_iff]
    List.all_eq_true]
    List.any_nil, List.all_nil, Bool.or_false, Bool.and_true, Bool.or_eq_true, Bool.and_eq_true,
    List.filter_eq_self.2 fun y member => by simpa using c.keys y member
    List.foldlRecOn (motive := (· ≤ e.start)) _ _ .refl fun _ _ _ _ => by omega
    List.forall_mem_cons]
    low ≤ g.pageStart := by
    m.frame = k ∧ 0 < k ∧ k * 4096 < stackTop launch x ∧ (stackLow p l boot launch x ≤ k ∨
    m.frame = page ∧ i.contains (page * 4096) = true := by
    mappingAt i ((i.base + a) / 4096) =
    mappingAt i page = none :=
    min t.stop (a + n) ≤ max t.first a ∧ (1 ≤ a ∧ a + n ≤ down ∨ up ≤ a ∧ a ≤ max t.stop up) ∧
    Nat.lt_div_mul_add positive⟩
    next =>
    next =>
    next => exact .inl rfl
    next inside =>
    next inside => exact .inr (.inl inside)
    nofun (fun _ each _ own => mem_over own each) g member
    obtain found | ⟨_, found⟩ := Option.or_eq_some_iff.1 mapped
    obtain ⟨_, mapped⟩ := Option.isSome_iff_exists.1 mapped
    obtain ⟨_, mapped⟩ := Option.isSome_iff_exists.1 mapped
    omega
    omega
    omega
    omega
    omega
    omega
    omega
    omega
    omega
    omega
    omega
    omega
    omega
    omega
    omega
    omega
    omega, c.zeros⟩
    Option.bind_eq_some_iff, Option.filter_eq_some_iff] at parsed
    Option.filter_eq_some_iff, Option.some.injEq, Bool.and_eq_true] at parsed
    Option.filter_eq_some_iff, Option.some.injEq, Bool.and_eq_true] at parsed
    Option.some_or] at mapped
    ordered low (g :: segments) = true ↔ low ≤ g.pageStart ∧ ordered g.pageEnd segments = true := by
    P (highest low segments) := by
    p.elf.interpreter.isSome = true ∧ i.file = launch.interpreter ∧
    p.place = wanted boot launch x p.elf / p.elf.maxAlignment * p.elf.maxAlignment
    pagesFor, taskSize, pageBytes, TASK_UNMAPPED_BASE] at room ⊢
    PartOf (s.above limit) s := by
    q.rsp top + (q.argBlock top).length ≤ (q.layout top).randomAddr ∧
    refine Bool.eq_false_iff.2 fun covered => (Bool.or_eq_true_iff.1 covered).elim
    refine ih (low := max low first) ?_ fun a member => each a (.tail _ member)
    refine ih (low := max low first.pageEnd) ?_ fun g member => each g (.tail _ member)
    refine Nat.lt_of_lt_of_le (?_ : h.pageStart < h.pageEnd) (stop_le_highest (.head _))
    refine ⟨?_, rfl, by simp⟩
    refine ⟨fun y member same => ?_, by simp [processImage, vdsoPages, found]⟩
    refine ⟨own, ?_, ?_, ?_, ?_, fun _ same
    refine ⟨vdso p l boot launch x / pageBytes, ?_, fun i within => ?_,
    refine ⟨⟨Elf.parse_ordered parsed, ?_, ?_⟩, ?_, ?_, ?_, ?_, nofun, nofun, nofun, ?_, ok.2, pid,
    refine ⟨⟨fits.aligned, bounds.2.1⟩, fun movable => .inr (c.found_interpreter found movable),
    repeat' split at mapped
    replace fits := And.intro (fits_bounds parsed.made.2).2 (fits_bounds other.made.2).2.2
    replace other : Elf.Parsed .. := .inr other
    rw [c.vdsoPages_iff]
    rw [List.flatMap_cons, List.length_append, each, ih, List.length_cons, Nat.mul_succ,
    rw [List.length_cons, List.range'_succ, List.zip_cons_cons, written_cons]
    rw [Nat.max_def]
    rw [Nat.max_def]
    rw [processImage, pages, pagesWith, Table.get_ofFn] at mapped
    rw [Stack.Args.strings, List.all_append, Bool.and_eq_true]
    rw [← path, processImage, stack]
    segmentAt i (i.base + a) = some g := by
    simp [PageRange.contains, pageBytes] at inside
    simp [PageRange.contains, PageRange.stop, pageBytes] at above ⊢; omega)]
    simp [Stack.cStrings]
    simp [vdsoPages, vdsoCount, found, pagesFor, pageBytes]
    simp only [Elf.leavesRoom, Bool.or_eq_true, beq_iff_eq, leb_iff, taskSize, pageBytes] at more
    simp only [leb_iff, Segment.pageEnd, pageBytes] at *
    simp only [List.isEmpty_iff, List.filter_eq_nil_iff, List.mem_cons (b := b), List.mem_filter,
    simp only [List.mem_cons (b := 0), List.mem_filter, PageRange.disjoint, Bool.and_eq_true,
    simp only [List.mem_cons, List.mem_filter, decide_eq_true_eq] at own
    simp only [PageRange.stop, reduceCtorEq, false_and, or_false] at room this
    simp only [PageRange.stop, true_and] at room this
    simp only [PageRange.valid, PageRange.stop, maxPages, Bool.and_eq_true, ltb_iff]
    simp only [processImage, pageBytes, brkShift]
    simp only [processImage, pageBytes] at below ⊢
    simp only [processImage, TASK_UNMAPPED_BASE, maxShift, ARCH_MMAP_RND_BITS_MAX, pageBytes]
    simp only [processImage, taskSize, pageBytes, stackShift]
    simp only [ProcessImage.highestBase, processImage, mmapBase, stackTop]
    simp only [ProcessImage.rsp, processImage, c.rsp_eq, stackLow, pageBytes] at bounds ⊢
    simp only [Segment.above, leb_iff]
    simp only [Segment.pageEnd, pageBytes] at *
    simp only [Segment.pageStart, Segment.pageEnd, pageBytes]
    simp only [Stack.Args.layout, Stack.Args.strings, stack, top, Launch.fixedRandom,
    simp only [userPages]
    simp_all [Segment.valid]
    simpa [pageBytes] using (List.mem_filter.1 member).2
    simpa [processImage, wanted, links.1, fixed] using c.movable movable
    some (byteAfter (a + i) b ((List.range' a bytes.length).zip bytes)) = bytes[i]? := by
    some (byteAfter (p.1 + i) b (q.bytes top)) = p.2[i]? := by
    split
    split
    split
    split <;> omega
    split <;> simp only [Segment.pageEnd, pageBytes] at * <;> omega
    stackTop launch x ≤ (stackLow p l boot launch x + launch.stackPages boot.settings) * 4096 ∧
    stackTop launch x ≤ rsp p l boot launch x + launch.aboveRsp := by
    stackTop launch x ≤ rsp p l boot launch x + launch.stackPages boot.settings * 4096 ∧
    stackTop launch x ≤ stackLow p l boot launch x * 4096 + 2 ^ 23 := by
    STK_LIM.toNat = 2 ^ 23 ∧ taskSize = 2 ^ 47 - 4096 := by decide
    true ↔ g.pageStart ≤ a ∧ a < g.pageEnd := by simp [contains]
    unfold ELF_ET_DYN_BASE at want
    unfold Image.start Image.stop at *; omega] at place
    unfold pageBytes
    unfold PageRange.stop at *
    unfold PageRange.stop at found
    unfold Segment.pageStart Segment.pageEnd pageBytes
    unfold stack
    vdso p l boot launch x ≤ a ∧
    vdso p l boot launch x ≤ k * 4096 ∧
    y.foundAt boot taken q spare = true := by
    {s : UserMachine interface State}
    | head => exact above
    | head => exact List.find?_cons_of_pos covered
    | succ i =>
    | tail _ member =>
    | tail _ member =>
    | zero => simp [written_apart]
    · exact each first (.head _)
    · exact each first (.head _)
    · exact start
    · exact start
    · have := And.intro (c.program.covers_within (mappingAt_found found).2) c.program_below
    · have inside := (c.vdsoPages_iff (a := vdso p l boot launch x + i)).2 (by omega)
    · obtain ⟨i, rfl, found⟩ := Option.bind_eq_some_iff.1 found
    · rw [page, processImage, stack, found]
    · rw [processImage, pages] at above
    · simp only [processImage, pages, pageBytes, PageRange.stop] at apart ⊢
    ∀ g ∈ s.over old, From segments g := fun g member => by
    ∀ i, l = some i →
    ∀ p ∈ q.pieces top, q.rsp top ≤ p.1 ∧ p.1 + p.2.length ≤ top := by
    ∀ s ∈ down :: taken.map (·.first), 1 + count ≤ s → s ≤ down → Free taken (s - count) count →
    ∃ g ∈ s.over old, g.memSize ≠ 0 ∧ a < g.pageEnd := by
    ≤ stackTop launch x := by
    ⟨by simp only [nullDataSegments, processImage, regs]; decide, rfl, rfl⟩, ⟨rfl, rfl⟩,
    ⟨c.zeros a (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_add_right ..)) above), fun _ => rfl⟩
    ⟨size, u, there, Nat.le_trans p.1 q.1, p.2.1.trans q.2.1, p.2.2 ∘ q.2.2⟩
  (image p l boot launch x).get_write ((stack p l boot launch x).bytes (stackTop launch x)) a
  (q.pieces top).flatMap fun p => (List.range' p.1 p.2.length).zip p.2
  (Table.get_set' _ _ _ _).trans (if_pos rfl)
  0 < low ∧ min p.stop high ≤ max p.start low ∧
  aligned : i.base % 4096 = 0
  aligned movable := (congrArg (· % _) (c.movable movable)).trans (Nat.mul_mod_left ..)
  all_goals
  all_goals exact ⟨⟨_, _, made⟩, fits⟩
  all_goals grind [Segment.below, Segment.above, Segment.parts, Segment.pageStart, Segment.pageEnd,
  argBlock := c.vectors
  beside : ∀ i, l = some i →
  by unfold totalSize; omega
  by_cases down : 1 ≤ q.first ∧ q.first + q.count ≤ y.mmapBase
  by_cases own : a < s.pageEnd
  c.vdsoPages_iff.1 (by rwa [pageBytes, Nat.mul_div_cancel _ (by decide)])
  case inr => omega
  cases boot.vdsoFile <;> constructor <;> exact congrArg (_ :: ·) (c.unused (by decide))
  cases boot.vdsoFile <;> exact all
  cases found : e.segments <;> simp [found] at * <;> omega
  cases found : e.segments <;> simp_all [ordered]
  cases k <;> simp_all [State.pageIn, State.spaces]
  cases kept with
  cases kind : i.elf.kind <;> simp only [kind, beq_iff_eq, reduceCtorEq, reduceIte] at base
  cases l with
  cases l with
  cases member with
  cases movable
  cases segments with
  clear found
  clear found
  clear other
  clear other
  constructor <;> intro kind <;> simp only [kind, reduceCtorEq, reduceIte] at spared <;> omega
  describes := c.describes
  exact byteAt_clear mapped (Nat.div_add_mod' a 4096)
  exact checks.1.1.1.1.2
  exact Elf.ordered_find c.ordered member covered
  exact findRoom_found ..
  exact findRoom_found ..
  exact Nat.lt_of_lt_of_le past.2 (stop_le_highest member)
  exact Stack.Args.written_piece c.positive y member i _ within
  exact ⟨_, c.valid ok parsed (Load.links linkable), rfl, c.wellFormed⟩
  exact ⟨_, ⟨.inr ⟨g, member, rfl⟩, this.1⟩, this⟩
  exact ⟨by rw [Nat.mul_mod, pages, Nat.mul_zero], Nat.div_mul_le_self ..,
  exact ⟨by simpa [Option.isSome_iff_ne_none] using named, rfl, parsed, rfl⟩
  exact ⟨fits, by omega, nofun, fun _ => by omega⟩
  exact ⟨found.1, List.mem_of_find?_eq_some found.2, covered⟩
  exact ⟨free, by clear high; omega, by clear side; omega, by clear side; omega⟩
  exact ⟨rfl, Bool.and_eq_true_iff.2 ⟨leb_iff.2 above, List.any_eq_true.2 ⟨g, member, covered⟩⟩⟩
  fits : p.stop + 2 ^ 31 ≤ 117281240292690 ∨
  fixed : p.elf.kind = .exec → p.base = 0
  fixed := c.fixedPlaces links
  found movable alone := by
  Free taken a count ∧
  g.memSize ≠ 0 ∧ ∃ s ∈ segments, PartOf g s
  g.pageEnd ≤ s.pageEnd ∧ g.executable = s.executable ∧ (s.readable → g.readable)
  generalize 4096 = size
  generalize a % 4096 = k
  generalize e : taken.map imageSpan = spans at *
  generalize findRoom .. = v at found
  generalize found : mappings _ = kept at first ⊢
  generalize List.filter ProgramHeader.isLoad _ = all at *
  generalize List.filter ProgramHeader.isLoad _ = all at *
  generalize List.foldl max y.legacyBase _ = c at own top
  givenAuxv := c.told
  grind
  have : (g.above s.pageEnd).memSize ≠ 0 ∧ a < (g.above s.pageEnd).pageEnd := by
  have : 8 + launch.strings ≤ launch.aboveRsp := by unfold Launch.aboveRsp; omega
  have : ELF_ET_DYN_BASE = 0x555555554000 ∧ maxShift = 2 ^ 44 := by decide
  have : i.elf.start < findRoom [imageSpan p] (mmapBase boot launch) (legacyBase launch x)
  have : launch.argRoom ≤ 3 * 2 ^ 21 := by simp only [Launch.argRoom]; split <;> omega
  have : launch.argRoom ≤ 3 * 2 ^ 21 := by simp only [Launch.argRoom]; split <;> omega
  have : loaderAuxKeys.length = 11 := rfl
  have : stackShift = 2 ^ 34 - 4096 ∧ stackJitter = 8192 ∧ brkShift = 2 ^ 30 ∧
  have : STK_LIM.toNat = 2 ^ 23 ∧ ARG_MAX = 2 ^ 17 := ⟨rfl, rfl⟩
  have : STK_LIM.toNat = 2 ^ 23 ∧ ARG_MAX = 2 ^ 17 := ⟨rfl, rfl⟩
  have : taskSize = 2 ^ 47 - 4096 ∧ maxShift = 2 ^ 44 ∧ vdsoRoom = 2 ^ 31 := by decide
  have : x.random.toNat < 2 ^ 128 := x.random.isLt
  have := (roomy c.settings launch).2.1
  have := And.intro (Elf.parse_nonempty parsed) (And.intro (base_bounds good launch x) i.elf.bounds)
  have := And.intro (first_le parsed movable alone) (parse_nonempty (.inl parsed))
  have := And.intro (first_lt parsed) e.bounds
  have := And.intro (leb_iff.1 above) (c.within member covered)
  have := And.intro (parse_ordered parsed) (parse_nonempty parsed)
  have := And.intro (vdsoPages_bounds p l boot launch x) c.vdso_apart.1
  have := And.intro c.aligned i.elf.bounds
  have := And.intro c.fits (And.intro c.size (base_bounds c.settings launch x).1)
  have := And.intro c.room (places launch x)
  have := And.intro c.room.2 (And.intro (places launch x).2 (base_bounds c.settings launch x))
  have := And.intro c.room.2 (And.intro (places launch x).2 (base_bounds c.settings launch x))
  have := And.intro c.room.2 (places launch x).2
  have := And.intro fits.span c.program.span
  have := c.span
  have := c.vdsoPages_within inside
  have := e.bounds
  have := findRoom_found [] (mmapBase boot launch) (legacyBase launch x) ((e.stop - e.start) / 4096)
  have := fits.span
  have := fits.span
  have := Launch.aboveRsp_lt c.launch
  have := Launch.aboveRsp_lt c.launch
  have := low c ((List.cons_subset_cons _ List.filter_sublist.subset) own) this fun t m => by
  have := order room
  have := order room
  have := order room
  have := order room
  have := p.elf.skew_pages p.file
  have := places launch x
  have := places launch x
  have := slide_bounds x
  have := top _ (.head _)
  have above : stackLow p l boot launch x * 4096 ≤ y.1 + i := by
  have address : (Bits.ofNat 64 (y.1 + i)).toNat = y.1 + i := toNat_word (by omega)
  have all : (launch.auxvOn boot.fsgsbase).filter (!loaderAuxKeys.contains ·.1) = _ :=
  have apart := And.intro (c.vdso_apart.2.2 i found) (And.intro c.low_bounds c.program.span)
  have apart := And.intro c.vdso_apart.2.1 c.low_bounds
  have auxv : (q.fullAuxv top).length = q.auxv.length + 3 := rfl
  have auxv : (stack p l boot launch x).auxv.length ≤ launch.auxv.length + 10 := by
  have below : c ≤ s - (q.count + spare) := by
  have below : y.1 + i < stackTop launch x := by omega
  have between : rsp p l boot launch x ≤ _ ∧ _ := Stack.Args.piece_between c.positive y member
  have bounds := And.intro (above p l boot launch x) (And.intro c.room (places launch x))
  have bounds := And.intro (c.program.within member covered) c.program_below
  have bounds := And.intro (fits.within member covered) (c.interpreter_apart found)
  have bounds := And.intro (slide_bounds x) (And.intro e.bounds (base_bounds good launch x))
  have bounds := And.intro c.heap (And.intro c.room (And.intro c.rsp_lt (places launch x)))
  have bounds := And.intro c.low_bounds (places launch x)
  have c := Load.checked parsed ok pid good
  have covered := List.find?_some found.2
  have cut {t} (inside : t ∈ old) (p : PartOf g t) : From segments g :=
  have extras :
  have extras : (q.layout top).randomAndPlatform.length = 23 := rfl
  have first : (q.layout top).stringsAddr = top - 8 - (cStrings q.strings).length := rfl
  have fits : Fits i := ⟨Elf.parse_ordered parsed, by omega, by omega⟩
  have fits := (c.interpreter i found).1
  have found := (findRoom_found [imageSpan p] (mmapBase boot launch) (legacyBase launch x)
  have found := findRoom_found ((p :: l.toList).map imageSpan) (mmapBase boot launch)
  have high (s m) (u : 1 + (q.count + spare) ≤ s) (d) (f : Free spans (s - (q.count + spare))
  have high : e.stop ≤ e.emptySegments.foldl (fun a g => max a g.pageEnd) e.stop := le_highest
  have highest : g.pageEnd ≤ i.elf.stop := Elf.stop_le_highest member
  have inside := Elf.Segment.covers_iff.1 covered
  have least : i.elf.start ≤ g.pageStart := Elf.ordered_first c.ordered member
  have low : e.emptySegments.foldl (fun a g => min a g.pageStart) e.start ≤ e.start :=
  have lowest := And.intro c.positive (Elf.ordered_member c.ordered member)
  have mapped := c.space_below (a := i.base + a) (by omega)
  have mapped := c.space_below (a := p.base + a) (by omega)
  have more : s.fileSize < s.memSize := Nat.lt_of_not_le fun le => by simp_all
  have order := And.intro (places launch x) (And.intro c.program_below c.vdso_apart.2.1)
  have order := Stack.Args.order c.positive
  have other : ¬(vdsoPages p l boot launch x).contains ((i.base + a) / pageBytes) = true := by
  have page : (i.base + a) / 4096 * pageBytes = i.base + a / pageBytes * pageBytes := by
  have pages := (roomy good launch).1
  have pairs := length_flatMap (f := fun x : U64 × U64 => [x.1, x.2]) (k := 2)
  have path : (cStrings [q.path]).length = q.path.length + 1 := by simp [cStrings]
  have path : (cStrings [q.path]).length = q.path.length + 1 := by simp [cStrings]
  have path : (Stack.cStrings [launch.path]).length = launch.path.length + 1 := by
  have positive := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mod_eq_zero power) (by decide)
  have random :
  have random : (q.layout top).randomAddr =
  have random : (q.layout top).randomAddr = (q.layout top).stringsAddr / 16 * 16 - 23 := rfl
  have room := (roomy valid launch).1
  have room := And.intro c.fits c.program.span
  have size (k : ProgramHeader) (member : k ∈ h :: rest.filter (!·.segment.isEmpty)) :
  have size : g.memSize ≠ 0 := by simpa using size
  have size : stackTop launch x ≤ rsp p l boot launch x
  have size := above p l boot launch x
  have skew := And.intro (e.skew_pages f) (Elf.skew_le parsed)
  have small := top_small launch x
  have start := And.intro (lowered e (wanted boot launch x e)) (Elf.parse_nonempty parsed)
  have strings : (cStrings q.strings).length = _ := packed_append (q.args ++ q.env) [q.path]
  have strings : (cStrings q.strings).length = _ := packed_append (q.args ++ q.env) [q.path]
  have strings : (q.layout top).stringsAddr = top - 8 - (cStrings q.strings).length := rfl
  have top : stackTop launch x = taskSize := if_pos fixed
  have top := And.intro (places launch x) e.span_le
  have unused := c.unused (key := 33#64) (by decide)
  have valid := c.launch
  have valid := c.launch
  have valid := c.launch
  have valid := c.launch
  have vectors : (q.argBlock top).length = _ := length_vectors _ q.args q.env (q.fullAuxv top)
  have ⟨_, _, _⟩ := roomy c.settings launch
  have ⟨_, _, made⟩ := parsed.made.1
  have ⟨_, _, made⟩ := parsed.made.1
  have ⟨_, _, parsed, base⟩ := interpreter_found found
  have ⟨_, count, first⟩ := vdsoPages_bounds p l boot launch x
  have ⟨_, start⟩ := lowered p.elf (wanted boot launch x p.elf)
  have ⟨above, found⟩ := Bool.and_eq_true_iff.1 covered
  have ⟨above, member, covered⟩ := segmentAt_found segment
  have ⟨e, parsed, _⟩ := (Option.any_eq_true _ _).1 (Bool.and_eq_true_iff.1 ok).1
  have ⟨first, stop⟩ := c.program.span
  have ⟨fits, _, _, place⟩ := c.interpreter i found
  have ⟨fits, _, _, place⟩ := c.interpreter i found
  have ⟨free, side, other⟩ :=
  have ⟨g, member, _⟩ := past.resolve_left own
  have ⟨g, member, covered⟩ := List.any_eq_true.1 found
  have ⟨g, member, past⟩ := List.foldlRecOn
  have ⟨k, pages⟩ := Nat.dvd_of_mod_eq_zero p.elf.alignment_divides.2
  have ⟨linkable, _⟩ := Bool.and_eq_true_iff.1 ok
  have ⟨own, top⟩ := largest ((spans.map (·.stop)).filter (· ≤ s - (q.count + spare))) y.legacyBase
  have ⟨part, size⟩ := List.mem_filter.1 member
  have ⟨place, _⟩ := And.intro (wanted_alone boot launch x alone) c.size
  have ⟨power, pages⟩ := e.alignment_divides
  have ⟨room, _, _⟩ := roomy c.settings launch
  have ⟨small, count, other⟩ := vdsoPages_bounds p l boot launch x
  have ⟨up, low⟩ := place.resolve_left down
  heap : minBrk p % 4096 = 0
  heap := by
  induction bytes generalizing a b i with
  induction l with
  induction member generalizing low with
  induction numbers generalizing low with
  induction segments generalizing low with
  induction segments generalizing low with
  induction segments generalizing low with
  induction segments generalizing low with
  induction strings generalizing a with
  interpreter : ∀ i, l = some i → Fits i ∧ i.start < i.stop ∧ (i.elf.kind = .exec → i.base = 0) ∧
  interpreter := links
  intro _ h _ f launch id w (good : h.boot.settings.valid) ok task initial
  intro _ member
  intro g a member covered
  intro g a member covered
  largest_induction (P := fun a => 2 ^ 63 % a = 0 ∧ a % 4096 = 0) ⟨rfl, rfl⟩ fun _ member => by
  launch : launch.valid = true
  legacyBase := by
  let p := Load.program h.boot launch x f e
  let x : LoaderChoices := ⟨0#128, id⟩
  let y := Load.processImage p (Load.interpreter p h.boot launch x) h.boot launch x
  linked : ∀ i, l = some i → p.elf.kind = .dyn →
  linked i found := by
  List.filter_eq_nil_iff.2 fun y member same => c.keys y member (beq_iff_eq.1 same ▸ taken)
  List.foldlRecOn (motive := fun old => ∀ g ∈ old, From segments g) segments _ (b := [])
  List.max?_eq_some_iff.1 rfl
  List.min?_eq_some_iff.1 rfl
  loads := ok
  low _ mapped := by
  match found : boot.vdsoFile with
  match found : boot.vdsoFile with
  match found : interpreter (program boot launch x f e) boot launch x with
  match found : interpreter p boot launch x with
  match found : segmentAt i a with
  mmapBase := by
  movable : p.elf.kind = .dyn →
  next =>
  next inside =>
  next inside =>
  next none =>
  next some =>
  obtain (⟨t, inside, rfl⟩ | part) | ⟨t, inside, rfl⟩ := member.1
  obtain (⟨t, inside, rfl⟩ | part) | ⟨t, inside, rfl⟩ := part
  obtain _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ := member
  obtain _ | ⟨h, rest⟩ := all
  obtain _ | ⟨h, rest⟩ := all
  obtain ⟨_, _, _, ⟨_, _, made⟩, fits⟩ | ⟨_, _, _, ⟨_, _, made⟩, fits⟩ := parsed
  obtain ⟨_, _, _, ⟨_, table, ⟨⟨⟨⟨_, first⟩, _⟩, _⟩, _⟩, rfl⟩, _⟩ := parsed
  obtain ⟨_, _, _, ⟨_, table, ⟨⟨⟨⟨⟨valid, _⟩, first⟩, _⟩, _⟩, _⟩, rfl⟩, _⟩ := parsed
  obtain ⟨_, place, high⟩ := found
  obtain ⟨checks, rfl⟩ := made
  obtain ⟨e, parsed, rfl⟩ := Option.map_eq_some_iff.1 found
  obtain ⟨free, side, high⟩ := found
  obtain ⟨g, segment, rfl⟩ := Option.map_eq_some_iff.1 found
  obtain ⟨movable, room⟩ | _ := c.beside i found
  obtain ⟨named, _, parsed, rfl⟩ := found
  obtain ⟨y, given, rfl⟩ := List.mem_map.1 member
  obtain ⟨⟨⟨_, first⟩, _⟩, rfl⟩ := made
  obtain ⟨⟨⟨ok, good⟩, pid⟩, found⟩ := found
  omega
  omega
  omega
  omega
  omega
  omega
  omega
  omega
  omega
  omega
  omega
  omega
  omega
  omega
  omega
  omega
  omega
  omega
  omega
  omega
  omega
  omega
  omega
  omega
  omega
  omega
  omega
  omega
  omega
  omega
  omega
  only k mapped := by
  Option.eq_none_iff_forall_ne_some.2 fun _ found =>
  ordered : Elf.ordered i.elf.kind.lowest i.elf.segments = true
  pages space k m mapped := by
  parsed := ⟨rfl, parsed⟩
  path := by
  pid : isTaskId x.pid = true
  pid := c.pid
  placed := ⟨c.program.aligned, c.fixed⟩
  positive : 0 < i.base + i.elf.kind.lowest
  privateApart space other k q m m' mapped mapped' same := by
  program : Fits p
  refine (stack p l boot launch x).initial (stackTop launch x) c.stack_valid fun y member => ?_
  refine (stored_eq (p := p) (l := l) (boot := boot) (launch := launch) (x := x) rfl).trans ?_
  refine .inr ⟨⟨by omega, fun s m h => by have := high s m (by omega) h.1.2 h.2; omega⟩,
  refine Found.at (by omega) (roomy c.settings launch).2.1 ?_
  refine Found.at (by omega) (roomy c.settings launch).2.1 ?_
  refine List.foldlRecOn (motive := fun old : List Segment => ∀ g ∈ old, _ ≤ g.addr) _ _ nofun
  refine written_outside ?_
  refine ⟨?_, room⟩
  refine ⟨_, mapped, (stored_eq (Nat.div_add_mod' _ 4096)).trans ?_,
  refine ⟨_, mapped, (stored_eq (Nat.div_add_mod' _ 4096)).trans ?_,
  refine ⟨by omega, fun i within => ?_⟩
  refine ⟨by omega, fun movable => ?_, by omega⟩
  refine ⟨found.1, found.2.1.imp_right fun ⟨up, first, second, third⟩ => ⟨up, ?_⟩⟩
  refine ⟨fun i b within => ?_, fun i b within => ?_, fun i b => written_within, nofun⟩
  refine ⟨top, ?_, ?_, fun movable linked => ?_, by simp [processImage, fixed], 
  refine ⟨⟨y.machine h.boot launch, w, []⟩, ⟨load_loaded (x := x) ?_, initial, rfl⟩, rfl⟩
  refine ⟨⟨⟨?_, ?_⟩, c.positive⟩, top_small launch x⟩
  regs := ⟨rfl, fun g other => (Table.get_set' _ _ g _).trans (if_neg other), rfl, rfl, rfl, rfl,
  repeat' split at mapped
  replace low := low kind
  replace parsed : Elf.Parsed .. := .inl parsed
  replace parsed : Elf.Parsed .. := .inr parsed
  replace place := place movable
  rfl
  rfl
  rfl
  rfl
  rfl
  rw [argBlock, length_flatMap (k := 8) fun _ => rfl]
  rw [byteOf, c.segmentAt_eq member covered, Nat.add_sub_cancel_left]
  rw [Bytes.loc, List.map_fst_zip (Nat.le_of_eq List.length_range'), List.mem_range'_1]
  rw [c.stored_below (by omega), image, imageWith, Table.get_ofFn,
  rw [c.stored_below (by omega), image, imageWith, Table.get_ofFn,
  rw [count] at small ⊢
  rw [covers_iff] at covered ⊢
  rw [cStrings, List.flatMap_append, List.length_append, cStrings, cStrings]
  rw [first.resolve_left (by omega), count, vdso, place, Nat.mul_div_cancel _ (by decide)]
  rw [firstAddr, table, Option.bind_some, ← List.head?_filter (p := ProgramHeader.isLoad)]
  rw [firstAddr, table, Option.bind_some, ← List.head?_filter]
  rw [if_neg (by rw [c.vdsoPages_iff]; omega), c.program.mappingAt_eq member covered,
  rw [if_neg other, c.program.mappingAt_none (by omega), Option.none_or, Option.bind_some,
  rw [if_pos movable] at fits
  rw [load, ok, parsed, if_pos (by simp [x, task, good])]
  rw [mappingAt, page, c.segmentAt_eq member (g.covers_page covered)]
  rw [Nat.eq_of_mul_eq_mul_right (by decide) (this.1.trans (place movable))]
  rw [pages, pagesWith, Table.get_ofFn, if_neg (by simp [PageRange.contains, pageBytes]; omega)]
  rw [pages, pagesWith, Table.get_ofFn, if_pos (by
  rw [pages, pagesWith, Table.get_ofFn] at mapped
  rw [parsed] at linkable
  rw [ProcessImage.byteAt, AddressSpace.lookup, Table.get_ofFn, mapped, ← place, pageBytes]
  rw [rsp_regs, toNat_word (Nat.lt_trans c.rsp_lt (top_small launch x))]
  rw [rsp_regs]
  rw [segmentAt, if_pos (leb_iff.2 (Nat.le_add_right ..)), Nat.add_sub_cancel_left]
  rw [show (imageSpan i).count = (i.elf.stop - i.elf.start) / 4096 by omega]
  rw [show (p.elf.stop - p.elf.start) / 4096 = (imageSpan p).count by
  rw [Stack.Args.written_other c.positive (by omega), image, imageWith, Table.get_ofFn,
  rw [written_apart (by omega), written_apart (by omega), written_apart (by omega)]
  rw [← c.movable movable, Image.place, ← first, pages] at start
  rw [← contents_get, place, processImage]
  rw [← contents_get]
  segments := c.mapped_program
  segments.foldl (fun a g => max a g.pageEnd) low
  settings : boot.settings.valid
  settings := c.settings
  simp [firstSegmentOk, Option.map_eq_none_iff.1 alone, Segment.pageStart, pageBytes] at *
  simp [ordered]
  simp [wanted, alone, place, Found, Free, pageBytes] at this ⊢
  simp only [aboveRsp, stackJitter, addedArgs, auxvEntries] at valid ⊢
  simp only [address, ltb_iff, below, if_true,
  simp only [auxWords, List.length_cons, List.length_append, List.length_nil, length_pointers]
  simp only [bytes, pieces, List.flatMap_cons, List.flatMap_nil, List.append_nil, written_append,
  simp only [bytes, pieces, List.flatMap_cons, List.flatMap_nil, List.append_nil, written_append]
  simp only [Elf.fitsWith, Elf.needs, Bool.and_eq_true, leb_iff, beq_iff_eq] at fits
  simp only [Elf.sparedBy, Bool.and_eq_true, Bool.or_eq_true, leb_iff, beq_iff_eq] at spared
  simp only [findRoom]
  simp only [Found, Free, PageRange.stop, List.map, List.forall_mem_cons, List.not_mem_nil,
  simp only [Found, Free, PageRange.stop, List.map, List.forall_mem_cons, List.not_mem_nil,
  simp only [imageSpan, PageRange.between, pagesFor, pageBytes, Image.start, Image.stop]
  simp only [interpreter, Option.ite_none_left_eq_some, Option.map_eq_some_iff] at found
  simp only [Launch.aboveRsp, Launch.strings, Stack.packed_append _ [_], stackJitter]
  simp only [Launch.valid, argsFit, Bool.and_eq_true, leb_iff, ltb_iff] at valid
  simp only [Launch.valid, Bool.and_eq_true, List.all_eq_true] at valid
  simp only [Launch.valid, Bool.and_eq_true, ltb_iff] at valid
  simp only [Launch.valid, Bool.and_eq_true] at valid
  simp only [Launch.valid, Bool.and_eq_true] at valid
  simp only [List.mem_append, List.mem_map] at part
  simp only [load, Option.ite_none_right_eq_some, Bool.and_eq_true] at found
  simp only [Load.place, pageBytes, PageRange.stop, List.map] at place free side
  simp only [loadable, parsed, Option.any_some, Bool.and_eq_true] at ok
  simp only [mmapBase, legacyBase, stackTop, Launch.baseBelow, minStackRoom,
  simp only [ofHeaders, Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true] at made
  simp only [ofHeaders, Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true] at made
  simp only [PageRange.contains, PageRange.stop, pageBytes, Bool.and_eq_true, leb_iff, ltb_iff]
  simp only [PageRange.contains, PageRange.stop, pageBytes, Bool.and_eq_true, leb_iff, ltb_iff]
  simp only [parse, ofHeaders, Option.ite_none_right_eq_some, Option.bind_eq_some_iff,
  simp only [parse, ofHeaders, Option.ite_none_right_eq_some, Option.bind_eq_some_iff,
  simp only [Parsed, parse, parseInterpreter, Option.ite_none_right_eq_some,
  simp only [pieces, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  simp only [place, pageBytes, List.map] at base ⊢
  simp only [ProcessImage.foundAt, roomAmong, e, PageRange.disjoint, PageRange.stop,
  simp only [ProcessImage.foundAt, roomAmong, processImage, PageRange.stop, List.map, List.any_cons,
  simp only [Segment.over, List.mem_filter, List.mem_append, List.mem_map, bne_iff_ne]
  simp only [Segment.over, List.mem_filter, List.mem_append, List.mem_map] at member
  simp only [Segment.parts, Bool.or_eq_true, leb_iff] at member
  simp only [segmentAt, Option.ite_none_right_eq_some, leb_iff] at found
  simp only [Settings.valid, Bool.and_eq_true, leb_iff, ltb_iff] at valid
  simp only [skew, pageBytes]
  simp only [skew, pageBytes]
  simp only [skew, start, stop, Segment.pageStart, pageBytes] at *
  simp only [Stack.Args.valid, Bool.and_eq_true, ltb_iff]
  simp only [stackLow, Launch.mappedPages, Launch.stackPages, pagesFor, pageBytes, stackExpand] at *
  simp only [valid]
  simp only [vdso, place, pageBytes]
  simpa using valid.2 y given
  size : p.start < p.stop
  split
  split
  split <;> omega
  split <;> omega
  split at member
  split at size <;> simp only [*, if_true, if_false, Bool.false_eq_true]
  stack a above below := ⟨_, space_stack above below⟩
  Stack.Args.written_other c.positive (.inl (by have := c.room; unfold rsp at this; omega))
  stackAbove := by simpa only [ProcessImage.rsp, processImage, c.rsp_eq] using above ..
  stackHigh := by
  stackRoom _ mapped below := by
  stackSize := by
  subst found
  unfold Image.start Image.stop
  unfold Image.start Image.stop at *
  unfold Launch.stackPages pageBytes at *
  unfold Launch.stackPages Settings.stackRoom pageBytes at *
  unfold pageStart pageEnd pageBytes
  unfold pageStart pageEnd pageBytes at *
  unfold rsp
  unfold rsp
  unfold rsp at *
  unfold Segment.above at *
  unfold Segment.below
  unfold slide pageBytes
  unfold stack
  unfold stack
  unfold stackTop taskSize pageBytes
  unfold start stop
  unfold start stop at *
  unused := ⟨fun _ _ mapped => show _ < 2 ^ 35 by
  vdso := c.hasVdso
  vdsoApart k inside := by
  vdsoFound _ inside _ := c.found_vdso inside
  xsaveSize := ⟨.refl, by simp [processImage], c.frames⟩
  zeros a above :=
  {g : Elf.Segment}
  {x : LoaderChoices}
  | cons a l ih =>
  | cons first bytes ih =>
  | cons first rest ih =>
  | cons first rest ih =>
  | cons first rest ih =>
  | cons first rest ih =>
  | cons first rest ih => exact Nat.le_trans (Nat.le_max_left low first.pageEnd) ih
  | cons g _ =>
  | cons h rest =>
  | cons s rest ih => rw [pointers, List.length_cons, ih, List.length_cons]
  | head => exact .refl
  | head => exact Nat.le_trans (Nat.le_max_right low g.pageEnd) le_highest
  | nil => cases first
  | nil => cases member
  | nil => cases member
  | nil => cases within
  | nil => exact Nat.le_refl low
  | nil => exact start
  | nil => exact start
  | nil => exact ⟨.refl, rfl⟩
  | nil => rfl
  | nil => rfl
  | none =>
  | none =>
  | none =>
  | none => rfl
  | none => rw [byteOf, found]; rfl
  | none => simp [vdsoPages, vdsoCount, found, nowhere]
  | none => simp_all [interpreter, Launch.InterpreterFor]; grind
  | some g =>
  | some i =>
  | some i =>
  | some i =>
  | some i => exact (interpreter_found found).imp_right (.imp_right And.left)
  | some v =>
  | some v =>
  | tail _ _ ih => exact ih
  | tail first member =>
  · cases first
  · cases first
  · exact .inl ⟨down.2, fun s m h => by have := high s m (by omega) h.1.2 h.2; omega⟩
  · exact cut inside (above_part _ _ size)
  · exact cut inside (below_part ..)
  · exact List.mem_singleton.1 member ▸ ⟨.refl, rfl, id⟩
  · exact ⟨.refl, rfl, id⟩
  · exact ⟨.refl, rfl, id⟩
  · exact ⟨size, s, own, parts_part part⟩
  · exact ⟨⟨Elf.parse_ordered parsed, by omega, by simp [kind, Elf.Kind.lowest, pageBytes]⟩,
  · have ⟨g, member, _⟩ : ∃ g ∈ s.parts, g.memSize ≠ 0 ∧ a < g.pageEnd := by
  · obtain ⟨i, rfl⟩ := Option.isSome_iff_exists.1 linked
  · refine ⟨?_, rfl, id⟩
  · refine ⟨?_, rfl, id⟩
  · rw [List.not_any_eq_all_not] at valid
  · rw [written_apart (by omega), written_apart (by omega), written_within within]
  · rw [written_apart (by omega), written_within within]
  · rw [← random, processImage, stack]
  · rw [← random, Stack.length_vectors, ← Stack.length_vectors]
  · unfold stack
  ∀ t ∈ taken, min t.stop (first + count) ≤ max t.first first
  ⟨(first_bounds e.segments).1, (first_bounds e.segments).2,
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## Consecutive bytes -/
/-! ## Segments -/
/-! ## The process -/
/-! ## The size of the stack -/
/-! The process that `load` builds is a loaded process. -/
/-- As a program or as an interpreter. -/
/-- Below the stack and its gap. -/
/-- Bytes that are apart from page zero, the program and the stack. -/
/-- The pieces lie in order between the stack pointer and `top`. -/
/-- What `findRoom` finds. -/
/-- What the proofs need of each image. -/
/-- What the proofs need of the files, the launch and the number of the process. -/
@[expose] public section
abbrev _root_.X86.User.Linux.Load.Apart (p : Image) (boot : Boot) (launch : Launch) 
abbrev Found (taken : List PageRange) (down up count a : Nat) : Prop :=
abbrev Free (taken : List PageRange) (first count : Nat) : Prop :=
abbrev From (segments : List Segment) (g : Segment) : Prop :=
abbrev Parsed (f : File) (e : Elf) : Prop := parse f = some e ∨ parseInterpreter f = some e
abbrev PartOf (g s : Segment) : Prop :=
attribute [local simp] Linux.PageRange.stop
def bytes (q : Args) (top : Nat) : Bytes :=
def highest (low : Nat) (segments : List Segment) : Nat :=
end
end Args
end Checked
end Elf
end Fits
end Linux
end Linux.Stack
end Load
end X86.User
include c
include c
module
namespace Args
namespace Checked
namespace Elf
namespace Fits
namespace Linux
namespace Linux.Stack
namespace Load
namespace X86.User
omit c in
omit c in
omit c in
public import X86.Proofs.Bytes
public import X86User.Exec.Load
public import X86User.Proofs.Stack
public import X86User.Theorems
section
structure Checked (p : Image) (l : Option Image) (boot : Boot) (launch : Launch)
structure Fits (i : Image) : Prop where
theorem _root_.X86.User.Linux.State.pageIn_lone {y : State} {k q m} (lone : y.otherSpaces = [])
theorem above (p l boot launch x) :
theorem above_part (s : Segment) (limit : Nat) (size : (s.above limit).memSize ≠ 0) :
theorem alignment_divides (e : Elf) : 2 ^ 63 % e.maxAlignment = 0 ∧ e.maxAlignment % 4096 = 0 :=
theorem base_bounds (valid : boot.settings.valid) (launch : Launch) (x : LoaderChoices) :
theorem below_part (s : Segment) (limit : Nat) : PartOf (s.below limit) s := by
theorem bounds (e : Elf) : e.start ≤ e.stop ∧ e.start % 4096 = 0 ∧ e.stop % 4096 = 0 :=
theorem byteAt_clear {y : ProcessImage} {frame b writable executable}
theorem byteAt_eq {writable executable}
theorem byteOf_eq (member : g ∈ i.elf.segments) (covered : g.contains a = true) :
theorem byteOf_zero (above : i.stop ≤ a) : byteOf i a = 0#8 := by
theorem checked (parsed : Elf.parse f = some e) (ok : loadable f launch)
theorem contents_get : (contents p l boot launch x).get a =
theorem covers_within (covered : i.contains a = true) : 0 < a ∧ i.start ≤ a ∧ a < i.stop := by
theorem describes : ((stack p l boot launch x).fullAuxv (stackTop launch x)).Describes p l := by
theorem findRoom_found (taken down up count) :
theorem first_bounds (segments : List Segment) :
theorem first_le {f e} (parsed : parse f = some e) (movable : e.kind = .dyn)
theorem first_lt {f e} (parsed : parse f = some e) : firstAddr f < e.stop := by
theorem fits_bounds {more} (fits : Elf.fitsWith e more) : more ≤ 6 * 2 ^ 40 ∧
theorem fixedPlaces (links : launch.InterpreterFor p.elf l) (fixed : launch.fixedLayout = true) :
theorem Found.at {y : ProcessImage} {taken : List Image} {q spare} (some : 0 < q.count)
theorem Found.one {t down up n} (found : Found [t] down up n a) :
theorem Found.two {t u down up n} (found : Found [t, u] down up n a) :
theorem found_alone {spare} (movable : p.elf.kind = .dyn) (alone : p.elf.interpreter = none) :
theorem found_interpreter {spare} (found : l = some i) (movable : i.elf.kind = .dyn) :
theorem found_vdso {k} (inside : (vdsoPages p l boot launch x).contains k = true) :
theorem frames : launch.minSigstackFits 512 = true := by
theorem hasVdso : (processImage p l boot launch x).HasVdso boot boot.vdsoFile := by
theorem highest_induction {P : Nat → Prop} (start : P low) (each : ∀ g ∈ segments, P g.pageEnd) :
theorem interpreter_apart (found : l = some i) : Apart p boot launch x i.start i.stop := by
theorem interpreter_fits (good : boot.settings.valid) (c : Fits p)
theorem interpreter_found (found : interpreter p boot launch x = some i) :
theorem keys : ∀ y ∈ launch.auxvOn boot.fsgsbase, y.1 ∉ loaderAuxKeys := by
theorem largest (l : List Nat) (a : Nat) :
theorem largest_induction {P : Nat → Prop} {numbers : List Nat} (start : P low)
theorem Launch.aboveRsp_lt {l : Launch} (valid : l.valid) : l.aboveRsp < l.argRoom + 3 * 4096 := by
theorem le_highest : low ≤ highest low segments := by
theorem least (l : List Nat) (a : Nat) : l.foldl min a ∈ a :: l ∧ ∀ b ∈ a :: l, l.foldl min a ≤ b :=
theorem length_flatMap {α β : Type} {f : α → List β} {k : Nat} (each : ∀ a, (f a).length = k)
theorem length_pointers (a : Nat) (strings : List (List Byte)) :
theorem length_vectors (a : Nat) (args env : List (List Byte)) (auxv : Auxv) :
theorem links {fits}
theorem load_loaded {boot : Boot} {f : File} {launch : Launch} {x : LoaderChoices}
theorem low_bounds : stackLow p l boot launch x * 4096 ≤ rsp p l boot launch x ∧
theorem lowered (e : Elf) (a : Nat) : a / e.maxAlignment * e.maxAlignment % 4096 = 0 ∧
theorem lowest_le {f e} (parsed : Parsed f e) : e.kind.lowest ≤ e.start := by
theorem mapped_interpreter (found : l = some i) :
theorem mapped_program : (processImage p l boot launch x).SegmentsMapped p := by
theorem mappingAt_eq (member : g ∈ i.elf.segments) (covered : g.contains a = true) :
theorem mappingAt_found {page m} (found : mappingAt i page = some m) :
theorem mappingAt_none {page} (apart : page * 4096 < i.start ∨ i.stop ≤ page * 4096) :
theorem mem_mappings (member : g ∈ mappings segments) : From segments g :=
theorem mem_over {s old} (own : s ∈ segments) (each : ∀ g ∈ old, From segments g) :
theorem order (room : 0 < q.rsp top) :
theorem ordered_cons :
theorem ordered_find (order : ordered low segments = true) (member : g ∈ segments)
theorem ordered_first (order : ordered low segments = true) (member : g ∈ segments) :
theorem ordered_member (order : ordered low segments = true) (member : g ∈ segments) :
theorem over_above {s : Segment} {old : List Segment} (own : a ≤ s.pageStart)
theorem over_reaches {s : Segment} {old : List Segment} (size : s.memSize ≠ 0)
theorem packed_append (first second : List (List Byte)) :
theorem parse_nonempty {f e} (parsed : Parsed f e) : e.start < e.stop := by
theorem parse_ordered {f e} (parsed : Parsed f e) : ordered e.kind.lowest e.segments = true := by
theorem Parsed.made {f e} (parsed : Parsed f e) :
theorem parts_part {s : Segment} (member : g ∈ s.parts) : PartOf g s := by
theorem path_eq (room : 0 < q.rsp top) : (q.layout top).stringsAddr +
theorem piece_between (room : 0 < q.rsp top) :
theorem places (launch : Launch) (x : LoaderChoices) : stackTop launch x % 4096 = 0 ∧
theorem positive : 0 < rsp p l boot launch x := by
theorem program_below : p.stop + launch.stackPages boot.settings * 4096 + boot.guard * 4096
theorem room :
theorem roomy (valid : boot.settings.valid) (launch : Launch) :
theorem rsp_eq : ((regs p l boot launch x).gpr.get .rsp).toNat = rsp p l boot launch x := by
theorem rsp_lt : rsp p l boot launch x < stackTop launch x := by
theorem rsp_regs :
theorem Segment.covers_iff : g.contains a =
theorem Segment.covers_page (covered : g.contains a = true) :
theorem Segment.start_le_stop (g : Segment) : g.pageStart ≤ g.pageEnd := by
theorem segmentAt_eq (member : g ∈ i.elf.segments) (covered : g.contains a = true) :
theorem segmentAt_found (found : segmentAt i a = some g) :
theorem skew_alone {f e} (parsed : parse f = some e) (movable : e.kind = .dyn)
theorem skew_le {f e} (parsed : parse f = some e) : e.skew f ≤ e.stop - e.start := by
theorem skew_pages (e : Elf) (f) : e.skew f % 4096 = 0 := by
theorem slide_bounds (x : LoaderChoices) : slide x % 4096 = 0 ∧ slide x < 2 ^ 34 := by
theorem space_below (below : a + launch.stackPages boot.settings * 4096 + boot.guard * 4096
theorem space_mapped {k : Nat} {m : UserPage} (mapped : (pages p l boot launch x).get k = some m) :
theorem space_stack (above : stackLow p l boot launch x * 4096 ≤ a)
theorem span : (imageSpan i).first * 4096 = i.start ∧
theorem span_iff : (imageSpan i).contains (a / pageBytes) = true ↔ i.start ≤ a ∧ a < i.stop := by
theorem span_le (e : Elf) : e.stop - e.start ≤ e.totalSize :=
theorem spared_bounds {i g} (spared : Elf.sparedBy e f i g) :
theorem stack_valid : (stack p l boot launch x).valid (stackTop launch x) = true := by
theorem startExists : Theorems.StartExists := by
theorem stop_le_highest (member : g ∈ segments) : g.pageEnd ≤ highest low segments := by
theorem stored_below (below : a + launch.stackPages boot.settings * 4096 + boot.guard * 4096
theorem stored_eq {b} (place : a = b) : (processImage p l boot launch x).contents.get a =
theorem told :
theorem toNat_word (small : a < 2 ^ 64) : (Bits.ofNat 64 a).toNat = a := Nat.mod_eq_of_lt small
theorem top_le (q : Args) (top : Nat) : top ≤ q.rsp top
theorem top_small (launch : Launch) (x : LoaderChoices) : stackTop launch x < 2 ^ 64 := by
theorem unused {key : U64} (taken : key ∈ loaderAuxKeys) :
theorem valid (ok : loadable p.file launch) (parsed : Elf.parse p.file = some p.elf)
theorem vdso_apart : vdso p l boot launch x % 4096 = 0 ∧
theorem vdsoPages_bounds (p l boot launch x) : (vdsoPages p l boot launch x).count ≤ 2 ^ 18 ∧
theorem vdsoPages_iff : (vdsoPages p l boot launch x).contains (a / pageBytes) = true ↔
theorem vdsoPages_within {k} (inside : (vdsoPages p l boot launch x).contains k = true) :
theorem vectors : Stack.Initial
theorem wanted_alone (boot : Boot) (launch x) {e : Elf} (alone : e.interpreter = none) :
theorem wellFormed : WellFormed ((processImage p l boot launch x).machine boot launch) where
theorem within (member : g ∈ i.elf.segments) (covered : g.contains a = true) :
theorem written_apart (apart : x < a ∨ a + bytes.length ≤ x) :
theorem written_append (first second : Bytes) :
theorem written_other (room : 0 < q.rsp top) (other : a < q.rsp top ∨ top ≤ a) :
theorem written_piece (room : 0 < q.rsp top) : ∀ p ∈ q.pieces top, ∀ i b, i < p.2.length →
theorem written_within {i : Nat} (within : i < bytes.length) :
theorem zeros (a : Nat) (above : 2 ^ 35 * 4096 ≤ a) :
variable (c : Checked p l boot launch x)
variable (c : Fits i)
variable {a : Nat} {p i : Image} {l : Option Image} {boot : Boot} {launch : Launch}
variable {a low : Nat} {g : Segment} {segments : List Segment}
variable {a x : Nat} {b : Byte} {bytes : List Byte}
variable {f : File} {e : Elf}
variable {q : Args} {top a : Nat} {b : Byte}
