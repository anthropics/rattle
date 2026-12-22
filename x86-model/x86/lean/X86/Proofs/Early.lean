






















































            Function.comp_def] using .keep rfl rfl, kept⟩
            Function.comp_def] using .keep rfl rfl, kept⟩
            ProcessorEvent.isWalkUpdate, ProcessorEvent.ofTranslation, Tlb.read, EarlyRead.claim,
          (s.processors.get i).readAhead := by
          (s.processors.get i).readAhead := by
          exact .nil
          ih (rs := (r :: rs).map (after e)) (by simpa using h) (sees k ok)
        (by simpa [Table.get_set_self, Table.set_set] using rest)
        (by simpa only [Table.get_set_self] using sees k ok)
        (clean x rfl _ (List.mem_of_mem_take k)) (eq_of_beq e ▸ s)]
        (ls.filterMap Label.access).all (·.2.foreign.outside shared) = true := by
        else s.mem.buffer.get b) :
        exact ⟨.keep rfl rfl, by rintro _ ⟨⟩; exact clean x rfl⟩
        exact ⟨_ :: a, b, z, rfl, .skip u, v, w⟩
        exact ⟨e :: a, b, z, rfl, .pass ok u, v, by simpa using w⟩
        exact ⟨e :: a, b, z, rfl, .take t u, v, by cases t <;> exact w⟩
        first | exact ⟨.ask, nofun⟩ | exact ⟨.fence rfl, clean⟩
        generalize mine P i = z at this
        if b = .processor j then s.mem.buffer.get (.processor j) ++ entries y
        if i = j then a else mine P i := by
        k y (.tail _ (List.mem_filter.1 m).1) z (by simpa using (List.mem_filter.1 m).2) e)
        List.any_eq_false] at this
        List.filter_append, List.map_append]
        List.map_map]
        obtain ⟨a, b, z, rfl, u, v, w⟩ :=
        obtain ⟨a, b, z, rfl, u, v, w⟩ := ih (rs := r :: rs) h k
        obtain ⟨a, b, z, rfl, u, v, w⟩ := ih h k
        rintro _ ⟨⟩ <;> try exact clean x rfl
        rw [(Option.filter_eq_some_iff.1 h).1] at clean ⊢
        rw [mine, List.map_map, List.map_congr_left (g := id) (by simp +contextual), List.map_id],
        seen_cons .. ▸ x.rest.serve served (first _ rfl) rfl⟩
        simp [mine, c, Ne.symm, List.filter_map, Function.comp_def, List.filter_eq_nil_iff.2]
        simp only [List.flatMap_singleton, entries, List.append_nil, Table.set_get] at rest
        simp only [Machine.shootdown, Table.get_set'] at this
        simp only [Machine.shootdown, Table.get_set']; split; exact nofun; exact clean i) out
        simp only [Machine.splitShootdown, Table.get_set']
        simp only [Machine.timerStep, Table.get_set']
        simp_all [label, Label.passes, (x.uses _).moves _ (mem_mine m)]
        split <;> simp [*]
        split <;> simp [*]
        split at this
        split] at this
        | dropped served => exact x.rest.quiet served rfl (.inr rfl)
        | exact ⟨.drop rfl, nofun⟩
        | exact ⟨.keep rfl rfl, clean⟩
        | exact ⟨by simpa [reads, loaded, List.filter_map, ReadAhead.after,
        | exact ⟨by simpa [reads, loaded, List.filter_map, ReadAhead.after, EarlyRead.claimControl,
        | kept => exact x.rest
        · cases this
        · exact this
      (by simp +contextual [Label.passes, ProcessorEvent.blocks]), now, fun Q k => ?_⟩
      (mem : u.mem.contents = s.mem.contents) (queue : ∀ b, u.mem.buffer.get b =
      (Q.set (.processor i) (Q.get (.processor i) ++ es.flatMap entries)) (seen shared ks)) :
      (rest : Ext p shared final P t h) :
      (same : ∀ i, i ≠ j → mine P' i = mine P i) (i) :
      [EarlyRead.reads, EarlyRead.loaded, EarlyRead.Clean, ReadAhead.unused]
      all_goals exact this
      all_goals simp only [entries, List.append_nil, Table.set_get] at this
      by_cases c : i = j <;>
      case true => exact (List.append_nil _).symm ▸ .keep rfl rfl
      cases a with
      cases code
      cases e : l.access <;> simpa [e] using out
      cases e <;> cases is
      cases e <;> first | rfl | exact if_neg (by simpa [quiet] using ok)
      cases h
      cases h with
      cases k
      cases q <;> first
      cases rs <;> cases v
      cases served <;> first | rfl | cases ok
      cases t <;>
      cases ‹MemEvent› <;> cases this <;> refine ⟨.keep rfl rfl, ?_⟩ <;>
      EarlyRead.Clean shared (s.processors.get i).readAhead := by
      Effect shared (r :: rs) (.memory e) ((r :: rs).map (after e))
      Effect shared rs (.speculative (.load b)) (rs ++ [y])
      exact .take .load
      exact Bool.eq_false_iff.2 (this _ (List.mem_map_of_mem (List.mem_filter.1 m).1))
      exact clean x rfl
      exact clean x rfl
      exact congrArg _ (List.filter_congr (by simp +contextual [c]))
      exact x.core served out' effect
      exact ⟨P, _, behind x.order x.uses fun _ _ _ => id, fun i => same i ▸ x.uses i, x.rest⟩
      exact ⟨P, _, behind x.order x.uses fun _ _ _ => id, fun i => same i ▸ x.uses i, x.rest⟩
      exact ⟨P, _, behind x.order x.uses fun _ _ _ => id, x.uses,
      exact ⟨P, _, behind x.order x.uses fun _ _ _ => id, x.uses, x.rest.internal step⟩
      exact ⟨P, _, behind x.order x.uses fun _ _ _ => id, x.uses, x.rest⟩
      exact ⟨this, by rintro _ ⟨⟩ a m; exact clean x rfl a (List.mem_filter.1 m).1⟩
      Ext p shared final P s.mem (seen shared (.processor j e :: ks)) := by
      first | rfl | (split <;> simp [*, entries])
      fun Q k => mem ▸ x.rest Q fun b => ?_⟩
      fun z m => k z (.tail _ m)
      have := Effect.passes (shared := shared) (rs := loaded x.reads) (e := .store k b) rfl
      have := f.paging
      have := ih (Q := Q.set (.processor i) (Q.get (.processor i) ++ entries e)) h
      have := out _ rfl
      have out' x (k : x ∈ _) := first (_, x) (Option.mem_map_of_mem _ k)
      have same i : ((s.splitShootdown y (before ++ after)).processors.get i).readAhead =
      have same i : ((s.timerStep j w).processors.get i).readAhead =
      have ⟨effect, now⟩ := effect step (clean _) out'
      Label.passes (.processor i f) (.processor j e) = true := by
      obtain ⟨P, ks, x⟩ := ih (fun i => by
      obtain ⟨P, ks, x⟩ := ih (fun i => by rw [Table.get_set']; split; exact now; exact clean i) out
      obtain ⟨P, ks, x⟩ := ih (fun i => same i ▸ clean i) out
      obtain ⟨P, ks, x⟩ := ih (fun i => same i ▸ clean i) out
      obtain ⟨P, ks, x⟩ := ih clean out
      obtain ⟨P, ks, x⟩ := ih clean out
      obtain ⟨P, ks, x⟩ := ih clean out
      obtain ⟨v, w⟩ := Option.filter_eq_some_iff.1 u
      obtain ⟨⟨-, rfl⟩, rfl⟩ := w
      obtain ⟨⟨_, _, _, _, _, _⟩, u, rfl⟩ := Option.map_eq_some_iff.1 b
      Plan p shared final s (.processor j e :: ls) ((j, y) :: P) ks := by
      rcases d with i | _
      rcases e with _ | _ | _ | ⟨_ | _ | _ | _ | _⟩ | _ | _ | _ | _ <;> try cases ok
      rcases e with _ | e <;> (try (have := a.paging; cases e <;> cases this)) <;> first
      rcases f with (_ | _ | _) | _ | _ | _ <;>
      rcases rs with _ | ⟨⟨_, _, _, _, _ | _, _⟩, _⟩
      refine .read (List.forall_mem_map.2 fun z m s => ?_)
      refine last.serve (by simpa [k, future, parts]) (x.rest _ fun d => ?_)
      refine List.forall_mem_append.2 ⟨fun z m => ?_, clean x rfl⟩
      refine x.rest.quiet served (out _ is) (.inl ?_)
      refine ⟨?_, by rintro _ ⟨⟩; exact clean x rfl⟩
      refine ⟨P, _, behind x.order x.uses fun _ _ _ => id, fun i => ?_, ?_⟩
      rintro _ ⟨⟩
      rintro _ ⟨⟩
      rs, reads c.readAhead = rs' at effect own uses aside
      rw [h] at clean ⊢
      rw [h] at clean ⊢
      rw [List.filterMap_cons] at out
      rw [loaded, List.map_map] at this
      rw [place_values]
      rw [show P.filter (·.1 == j) = (mine P j).map (j, ·) by
      rw [Table.get_set', k, k]
      rwa [(List.filter_eq_nil_iff (p := (·.addr == z.1))).2 fun y k e => Bool.eq_false_iff.1
      simp only [Bool.and_eq_true, beq_iff_eq] at w
      simp only [MemEvent.foreign, Bytes.outside, newBytes_loc, Bool.not_eq_true',
      simp only [reads, loaded, List.filter_map, ReadAhead.after, Option.bind_some, Option.map_some,
      simp only [reads, loaded, ReadAhead.push, Option.map_some, Option.getD_some,
      simpa using this
      split
      Table.ext Q _ (fun a => (k a).trans (by cases a <;> exact List.append_nil _)) ▸ .nil⟩
      unfold ReadAhead.see
      uses (none own ▸ .nil) fun _ _ => rfl, ?_⟩
      uses (none own ▸ .nil) fun _ _ => rfl, silent ok⟩
      Uses (r :: rs) (e :: es)
      Uses (reads (s.processors.get i).readAhead) (mine P' i) := by
      uses own fun _ _ => rfl, silent ok⟩
      | @translate _ _ e | @translatePhysical _ _ e => cases e <;> first | exact .ask | exact .drop rfl
      | _ => first | exact .ask | exact .drop rfl
      | pass ok h =>
      | skip h =>
      | take t h =>
      · by_cases c : i = j <;> simp [future, parts, c, split]
      · cases code with
      · cases y <;> first | rfl | exact ok | cases ok
      · exact .drop rfl
      · exact .skips
      · exact .take .fetch
      · exact ok
      · exact rest
      · exact rest.load k
      · exact this.enqueue
      · exact this.enqueue
      · exact this.lfence k.1
      · exact ⟨.ask, by rintro _ ⟨⟩ a m; exact clean x rfl a (List.mem_filter.1 m).1⟩
      · exact ⟨.ask, nofun⟩
      · exact ⟨.drop rfl, by rintro _ ⟨⟩; exact nofun⟩
      · have := x.uses i
      · next x h =>
      · simp [future]
    (clean : Clean shared c.readAhead) (out : ∀ x ∈ e.access, x.foreign.outside shared = true) :
    (clean : ∀ i, Clean shared (s.processors.get i).readAhead)
    (effect : Effect shared (reads (s.processors.get j).readAhead) e (reads c.readAhead))
    (h : Reordered ok xs (a ++ (P.map f ++ b))) :
    (k : Sees shared c (Q.get (.processor i)) y) (rest : Rest p shared final c
    (k : Uses (reads (s.processors.get j).readAhead) (y :: mine P j))
    (k : ∀ y ∈ P, ∀ z, c y = false → c z = true → ok (f y) (f z) = true)
    (loc := List.range b.length) rfl).2 rfl
    (ls : List (Label n)) (P : Aside n) (ks : List (Label n)) : Prop where
    (m : Memory (Fin n)) (h : History (Fin n)) : Prop :=
    (none : future P a = []) (rest : Ext p shared final P t h) :
    (ok : EarlyRead.quiet (.speculative e) = true ∨ e = .fence .discardPrefetch)
    (ok : ∀ i e, mine P i ≠ [] → e.moves = true → Label.passes (.processor i e) l = true) :
    (out : (ls.filterMap Label.access).all (·.2.foreign.outside shared) = true) :
    (out : ∀ x ∈ e.access, x.foreign.outside shared = true)
    (uses : ∀ i, Uses (held i) (mine P i))
    (x : Plan p shared final { u with processors := s.processors.set j c } ls P ks) :
    b.loc.place (Bits.ofBytes (8 * b.loc.length) (b.map (·.2))) = b := by
    by_cases c : i = j
    cases a with
    cases data : y.isData
    cases e : (s.processors.get i).readAhead <;> simp_all
    cases e : c z
    cases f with
    cases h with
    cases k
    cases q <;> try cases a
    cases rs with
    cases served with
    cases step with
    cases this
    Contents.holds_iff, Loc.place, List.forall_mem_map] at this
    dsimp only
    Effect shared (reads c.readAhead) e (reads d.readAhead) ∧ Clean shared d.readAhead := by
    Effect shared rs (.memory (.fence f)) rs := by
    Effect shared rs (.memory e) (rs.map (after e)) := by
    exact (List.foldl_hom (fun t : Contents => t.get z.1) fun t b => (t.get_write b _).symm).symm
    exact x.rest.serve served (out _ rfl) (by simp [future, none own])
    exact ⟨_, _, aside rfl (.skip own) rfl fun b => by split <;> simp [*, entries]⟩
    exact ⟨P, _, behind x.order x.uses (apart (none own)),
    exact ⟨P, _, behind x.order x.uses (by simp +contextual [Label.passes, free]),
    Ext p shared final P m (cut shared [(a, e)] ++ h) := fun Q k =>
    Ext p shared final P m h := by
    Ext p shared final P m h := fun Q k =>
    funext fun _ => by cases f <;> simp [after, entries, BufferEntry.bytes, byteAfter]
    generalize mine P j = z at k
    have : i ≠ j := fun c => z (c ▸ k)
    have : Label.dataAccess (.processor j e) = none := by
    have := ih (a := a ++ [f z]) (fun y m => k y (.tail _ m)) (by simpa using h)
    have := ih (a := a ++ [y]) (by simpa using h.swap _ _ _ _ (k y (.head _)))
    have := start i
    have k := Sees.served (shared := shared) served
    have kept {rs} : Clean shared (some { x with reads := rs }) := by
    have now := uses ((parts j).trans (if_pos rfl) ▸ first) (by simp +contextual [parts])
    have parts (i) : mine (P.filter (!·.1 == j) ++ a.map (j, ·)) i =
    have unread : Clean shared (some x.unread) := by
    obtain ⟨_, _, _, _, rs⟩ := x
    obtain ⟨a, b, z, split, first, last, sees⟩ := own.split ⟨k.1, fun z m s => k.2 z (same z m s) s⟩
    obtain ⟨first, out⟩ := out
    ok _ _ (List.ne_nil_of_mem (mem_mine k)) ((uses _).moves _ (mem_mine k)))
    rcases b with i | _
    rcases e with _ | _ | _ | ⟨(_ | _ | _) | _ | _ | _⟩ | _ | _ | _ | _ <;> first | rfl | cases ok
    rcases e with _ | _ | _ | ⟨_ | _ | _ | _⟩ | _ | _ | _ | _ <;> first | rfl | cases ok
    rcases h : c.readAhead with _ | x <;> rw [h] at clean
    rcases served with _ | ⟨⟨⟩⟩
    rcases served with _ | ⟨⟨⟩⟩
    rcases served with ⟨⟨⟩⟩ | ⟨⟨⟩, served⟩
    rcases served with ⟨⟨⟩⟩ | ⟨⟨⟩, served⟩
    rcases served with ⟨⟨⟩⟩ | ⟨⟨⟩, served⟩
    refine List.forall_mem_cons.2 ⟨?_, ih⟩
    refine ⟨?_, by rintro _ ⟨⟩; exact clean x rfl⟩
    refine ⟨_, _, aside ?_ (.pass ok own) ?_ (queue_serve served)⟩ <;>
    refine ⟨_, _, aside ?_ (.take takes own) rfl fun b => ?_⟩ <;> cases takes <;>
    refine ⟨_, _, behind (ks := (b.map (j, ·)).map label ++ ks) ?_ now
    refine ⟨is ▸ x.order.cons, uses (by simpa [mine_cons]) (by simp +contextual [mine_cons]),
    refine ⟨P, _, behind x.order x.uses (apart (none own)),
    Reordered Label.passes (l :: ls) (P.map label ++ l :: ks) :=
    Reordered ok xs (a ++ ((P.filter (!c ·)).map f ++ ((P.filter c).map f ++ b))) := by
    Reordered ok xs (a ++ (ys ++ x :: b)) := by
    replace out : (∀ x ∈ l.access, x.2.foreign.outside shared = true) ∧
    Rest p shared final c Q (seen shared ((es.map (i, ·)).map label ++ ks)) := by
    Rest p shared final m.contents Q h
    rfl
    rw [EarlyRead.mine_cons, if_pos rfl] at this
    rw [held] at clean ⊢
    rw [k, queue]
    rw [List.append_assoc, List.singleton_append] at this
    rw [List.map_cons, List.map_cons, List.cons_append, seen_cons]
    rw [seen_cons, Label.dataAccess, if_pos data]
    rw [seen_cons, this]
    rw [Table.get_set', queue_serve step b]
    rw [Table.get_set']
    seen shared (l :: ks) = cut shared l.dataAccess.toList ++ seen shared ks := by
    Sees shared c (q ++ entries e) (after e y) := by
    show Effect _ _ _ (reads (c.readAhead.bind _)) ∧ Clean _ (c.readAhead.bind _)
    show List.map _ _ = b.map (·.2) from List.ext_getElem (by simp) (by simp +contextual),
    simp [Label.passes, w, this]
    simpa using this
    split
    split
    split <;> simp [*, queue_serve step])
    split at u <;> try simp only [Option.ite_none_right_eq_some, Option.some.injEq] at u
    t.buffer.get b = if b = a then m.buffer.get a ++ entries e else m.buffer.get b := by
    unfold Processor.useLease at u
    Uses rs a ∧ Uses [z] b ∧ Sees shared c (q ++ a.flatMap entries) z := by
    | @fence f =>
    | @load loc => cases loc <;> first | exact ⟨.ask, unread⟩ | exact ⟨.ask, nofun⟩
    | @memory _ y _ is served =>
    | @platform q => cases q <;> first | exact ⟨.drop rfl, nofun⟩ | exact ⟨.keep rfl rfl, clean⟩
    | @rmw k =>
    | @splitShootdown before after y =>
    | @store k b =>
    | @timer j w =>
    | @translate _ _ e _ _ a =>
    | @translatePhysical _ _ e => cases e <;> first | exact ⟨.ask, nofun⟩ | exact ⟨.drop rfl, nofun⟩
    | @virt q =>
    | _ => exact x.rest
    | _ => first | exact ⟨.ask, nofun⟩ | exact ⟨.drop rfl, nofun⟩ | exact ⟨.keep rfl rfl, clean⟩
    | cons r rs =>
    | device served =>
    | deviceInterrupt | tick | skipShootdown =>
    | exact rest | exact fun Q k => (rest Q k).skip out | (rcases ok with ⟨⟨⟩⟩ | ⟨⟨⟩⟩)
    | fill x _ _ h f | dirty x _ _ h f =>
    | memory step =>
    | nil => exact ⟨[], _, y, rfl, .nil, h, by simpa using k⟩
    | pass ok h =>
    | processor step served =>
    | read x _ _ _ _ _ code h =>
    | shootdown _ _ _ _ _ _ code =>
    | skip h => exact ih h k rest
    | take t h =>
    | watch =>
    · by_cases c : i = j <;> simp [future, mine_cons, c]
    · cases served
    · cases step <;> simp [*, Memory.setBuffer, Memory.land, Memory.overwrite, Table.get_set'])
    · cases u
    · exact c ▸ k
    · exact silent (by simp [quiet, data])
    · exact u.2 ▸ ⟨.keep rfl rfl, clean⟩
    · exact u.2 ▸ ⟨.keep rfl rfl, clean⟩
    · exact ⟨.drop (quiet_paging f.paging), nofun⟩
    · exact ⟨.keep (quiet_paging f.paging) rfl, clean⟩
    · have := x.order.sort (a := []) (c := (·.1 == j)) fun y m z v w => by
    · obtain ⟨_, -, ⟨⟩⟩ := Option.map_eq_some_iff.1 a
    · obtain ⟨_, b, ⟨⟩⟩ := Option.map_eq_some_iff.1 a
    · refine ⟨?_, clean⟩
    · simp [*]
    · simp [future]
    · simpa [e] using this
    · simpa [e] using this.move (List.forall_mem_map.2 fun y m =>
    · simpa [Table.get_set', c, same] using x.uses i
    ∃ P ks, Plan cfg.profile shared t.mem s ls P ks := by
    ∃ P ks, Plan p shared final s (.processor j e :: ls) P ks := by
  .internal step (k a) (rest _ fun b => by
  .serve step out (by simp [k, none]) (rest _ fun b => by
  by_cases c : i = j <;> simp [mine, c, Ne.symm]
  bytes.map fun y => (y.1, ((entries e).map BufferEntry.bytes).foldl (byteAfter y.1) y.2)
  cases e <;> cases h <;> rfl
  cases effect with
  cases l.dataAccess
  cases rs
  cases rs
  cases step <;> (try cases ‹RmwKind›) <;> first
  cases step <;> first | exact Table.get_set' .. | (split <;> (try simp [*, entries]) <;> rfl)
  cases step with
  cut shared (ks.filterMap Label.dataAccess)
  dsimp only at this
  generalize reads (s.processors.get j).readAhead =
  have : after (.fence f) = id :=
  have := (Contents.holds_place (t := .ofFn fun k => (b.getD k (0, 0)).2)
  have := this (k, k) (by simp [List.mem_zipIdx_iff_getElem?, h])
  have apart (k : mine P j = []) i f (z : mine P i ≠ []) (w : f.moves = true) :
  have aside {y} (is : e = event y)
  have none (k : Uses [] (mine P j)) : mine P j = [] := by
  have own := x.uses j
  have silent (ok : quiet e = true) :
  have uses {P'} (k : Uses (reads (s.processors.get j).readAhead) (mine P' j))
  induction es generalizing rs q y with
  induction es generalizing y Q with
  induction h with
  induction h with
  induction P generalizing a with
  induction run with
  induction ys generalizing a with
  intro n _ _ s _ _ shared start run out
  List.mem_map_of_mem (List.mem_filter.2 ⟨k, beq_self_eq_true _⟩)
  obtain ⟨_ | ⟨y, P⟩, ks, x⟩ := EarlyRead.plan run (fun i => (start i).2) out
  order : Reordered Label.passes ls (P.map label ++ ks)
  order.cons.move (a := []) (List.forall_mem_map.2 fun _ k =>
  refine List.ext_getElem (by simp [Loc.place, Bytes.loc]) fun k _ h => ?_
  refine ⟨?_, List.forall_mem_map.2 fun z m s => ?_⟩
  replace start i : EarlyRead.reads (s.processors.get i).readAhead = [] ∧
  rest : Ext p shared final P s.mem (seen shared ks)
  rw [Contents.read,
  rw [List.length_range] at this
  rw [seen, List.filterMap_cons]
  rw [show b.loc.length = b.length from List.length_map _]
  rw [Table.get_set_self] at own
  simp [Loc.place, Bytes.loc, ← this, h]
  simpa [this] using passes (rs := rs) ok
  uses : ∀ i, Uses (reads (s.processors.get i).readAhead) (mine P i)
  {a : Agent (Fin n)} {i j : Fin n}
  {es : List MemEvent}
  {ls ks : List (Label n)}
  | .device _ => []
  | .fence (.buffered m) => [.fence m]
  | .fence .drain | .fence (.buffered .mfence) => false
  | .fence f => .memory (.fence f)
  | .memory e | .speculative e | .early e => !e.isData
  | .processor i => (mine P i).flatMap entries
  | .speculative (.load _) | .speculative (.rmw .implicit _) => true
  | .store _ _ | .fence _ => true
  | .store kind bytes => .memory (.store kind bytes)
  | .store kind bytes => [.write kind bytes]
  | @answerEarly _ q _ _ _ x _ held a =>
  | @ask _ y =>
  | @cons s _ _ l ls step _ ih =>
  | @pass _ _ e _ ok _ ih =>
  | @pass _ _ y ok =>
  | _ => []
  | _ => exact ⟨.keep rfl rfl, clean⟩
  | _ => false
  | _ => true
  | answer _ a =>
  | ask {rs e} : Effect shared rs (.memory e) []
  | cons e es ih =>
  | cons e es ih =>
  | cons y ys ih =>
  | cons z P ih =>
  | drop ok =>
  | drop {rs e} (ok : quiet e = true) : Effect shared rs e []
  | e => .early e
  | fetch {loc v} : Takes bytes (.fetch loc v)
  | keep ok free =>
  | keep {rs e} (ok : quiet e = true) (free : e.blocks = false) : Effect shared rs e rs
  | lease u =>
  | load : Takes bytes (.load bytes)
  | nil => exact h
  | nil => exact h
  | nil => exact nofun
  | nil => exact ⟨[], [], .same, fun _ => .nil, fun Q k =>
  | nil => exact ⟨[], [], y, rfl, .nil, .nil, by simpa using k⟩
  | nil => simpa [Table.set_get] using rest
  | nil {rs} : Uses rs []
  | pass {r rs e es} (ok : passed e = true) (rest : Uses ((r :: rs).map (after e)) es) :
  | pass {r rs e} (ok : passed e = true) :
  | raise | interrupt | resume => exact ⟨.drop rfl, nofun⟩
  | read same =>
  | read {rs b y} (same : ∀ z ∈ y, shared z.1 = true → z ∈ b) :
  | readAhead _ _ f =>
  | same => exact .same
  | setDirty _ f =>
  | skip =>
  | skip _ ih => exact List.forall_mem_cons.2 ⟨rfl, ih⟩
  | skip {r rs loc v es} (rest : Uses (r :: rs) es) : Uses (r :: rs) (.fetch loc v :: es)
  | skip {r rs loc v} : Effect shared (r :: rs) (.early (.fetch loc v)) (r :: rs)
  | swap _ _ _ _ _ k ih => exact .swap (_ :: _) _ _ _ ih k
  | take t _ ih => exact List.forall_mem_cons.2 ⟨by cases t <;> rfl, ih⟩
  | take takes =>
  | take {r rs e es} (takes : Takes r e) (rest : Uses rs es) : Uses (r :: rs) (e :: es)
  | take {r rs e} (takes : Takes r e) : Effect shared (r :: rs) (.early e) rs
  | walk f => exact ⟨.keep (quiet_paging f.paging) rfl, clean⟩
  · exact .ask
  · exact .drop rfl
  · exact .pass ok
  · exact .skip
  · exact List.filterMap_append (l := [_])
  · exact ⟨ks, x.order, (x.rest _ fun a => by cases a <;> exact (List.append_nil _).symm).follows⟩
  · have := (start y.1).1 ▸ x.uses y.1
  · rfl
  · rw [List.any_append, h.1]
  · rw [List.map_append, List.foldl_append, ← h.2 z m s]
  ∀ Q : Queues (Fin n), (∀ a, Q.get a = m.buffer.get a ++ future P a) →
  ∀ y ∈ x, ∀ a ∈ y.marked, shared a.addr = false
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Going back through a run, the events of a processor up to its last use of bytes that it already
/-! The whole run. -/
/-! What one step of a processor does to the bytes it holds. -/
/-- `Rest`, with the stores and fences of `P` already buffered. -/
/-- Events to come, while some of these bytes are held. -/
/-- The events set aside, and the others in their new order. -/
/-- The step asks nothing and leaves the buffers alone. -/
@[expose] public section
abbrev Aside (n : Nat) := List (Fin n × MemEvent)
def after (e : MemEvent) (bytes : Bytes) : Bytes :=
def Clean (shared : PAddr → Bool) (x : Option ReadAhead) : Prop :=
def entries : MemEvent → List BufferEntry
def event : MemEvent → ProcessorEvent
def Ext (p : Profile) (shared : PAddr → Bool) (final : Memory (Fin n)) (P : Aside n)
def future (P : Aside n) : Agent (Fin n) → List BufferEntry
def label (x : Fin n × MemEvent) : Label n := .processor x.1 (event x.2)
def loaded (rs : List EarlyRead) : List Bytes := (rs.filter (!·.code)).map (·.bytes)
def mine (P : Aside n) (i : Fin n) : List MemEvent := (P.filter (·.1 == i)).map (·.2)
def passed : MemEvent → Bool
def quiet : ProcessorEvent → Bool
def reads (x : Option ReadAhead) : List Bytes := (x.map (loaded ·.reads)).getD []
def seen (shared : PAddr → Bool) (ks : List (Label n)) : History (Fin n) :=
end EarlyRead
end Reordered
end X86
holds are set aside. The reference makes them when the bytes are read. -/
inductive Effect (shared : PAddr → Bool) : List Bytes → ProcessorEvent → List Bytes → Prop
inductive Takes (bytes : Bytes) : MemEvent → Prop
inductive Uses : List Bytes → List MemEvent → Prop
module
namespace EarlyRead
namespace Reordered
namespace X86
open Ex86
public import X86.Proofs.Ex86
public import X86.Proofs.GuestPaging
structure Plan (p : Profile) (shared : PAddr → Bool) (final : Memory (Fin n)) (s : X86Machine n)
theorem behind {held : Fin n → List Bytes} (order : Reordered Label.passes ls (P.map label ++ ks))
theorem cons (h : Reordered ok xs ys) : Reordered ok (x :: xs) (x :: ys) := by
theorem effect {isa cpu ram e} {c d : Processor} (step : Processor.Step isa p cpu ram c e d)
theorem Effect.fence {f} (ok : passed (.fence f) = true) :
theorem Effect.passes (ok : passed e = true) :
theorem Effect.skips {loc v} : Effect shared rs (.early (.fetch loc v)) rs := by
theorem Ext.internal (step : m.Internal p a t) (rest : Ext p shared final P t h) :
theorem Ext.quiet (step : m.Serve p a e t) (out : e.foreign.outside shared = true)
theorem Ext.serve (step : m.Serve p a e t) (out : e.foreign.outside shared = true)
theorem mem_mine {x} (k : x ∈ P) : x.2 ∈ mine P x.1 :=
theorem mine_cons : mine ((j, e) :: P) i = if i = j then e :: mine P i else mine P i := by
theorem move (h : Reordered ok xs (a ++ x :: (ys ++ b))) (k : ∀ y ∈ ys, ok y x = true) :
theorem place_values (b : Bytes) :
theorem plan {t} (run : (machine isa cfg).Steps s ls t)
theorem Plan.core {e c} (served : Machine.Serve cfg (x86Memory p) s j e u)
theorem queue_serve {π : Type} [DecidableEq π] {m t : Memory π} {a} (step : m.Serve p a e t) (b) :
theorem quiet_paging (h : e.paging = true) : quiet (.speculative e) = true := by
theorem runsAreEx86 : Theorems.RunsAreEx86 := by
theorem seen_cons (l) (ks : List (Label n)) :
theorem sees (h : Sees shared c q y) (ok : passed e = true) :
theorem sort {β : Type} {f : β → α} {c : β → Bool} {P : List β}
theorem Uses.moves (h : Uses rs es) : ∀ e ∈ es, (event e).moves = true := by
theorem Uses.serve {final : Memory (Fin n)} {i Q ks} (h : Uses [y] es)
theorem Uses.split (h : Uses (rs ++ [y]) es) (k : Sees shared c q y) : ∃ a b z, es = a ++ b ∧
variable {c : Contents} {q : List BufferEntry} {y : Bytes} {e : MemEvent} {rs : List Bytes}
variable {final m t : Memory (Fin n)} {P : Aside n} {h : History (Fin n)}
variable {isa : Isa} {cfg : Config n} {s u : X86Machine n} {l : Label n}
variable {n : Nat} {p : Profile} {shared : PAddr → Bool}
variable {α : Type} {ok : α → α → Bool} {xs ys a b : List α} {x : α}
