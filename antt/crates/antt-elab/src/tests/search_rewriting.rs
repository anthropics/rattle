




































































                    .1
                    .collect::<Vec<_>>()
                    .iter()
                    .map(|(term, _)| term.to_string())
                    .map(|d| (&d.name, &d.errors))
                    .split_once("`. There is no")
                 axiom pr : ℕ → ℕ → ℕ\naxiom Pq : ℕ → Type 0\n\n\
                 it : (a b c : ℕ) → Pq (pr a (pr b c)) → Pq (pr (v a) (pr (v b) (v c)))\nit a b c h = search (v-if, yes)";
                "no report: {:?}",
                "SAID {:?}\nDATA {}",
                "{built}\nit : (a : ℕ) → Pq (t20 (lf a)) → Pq (t20 (lf (u a)))\nit a h = search u-is"
                "{calls}\nabbrev it : (a : ℕ) → Pq (t20 a) → Pq (t20 (u a))\nit a h = search u-is"
                "{text}: {said}"
                &said[from..],
                abbrev MM : Mg\nMM = record { car = ℕ; e = zero; op = mul }\n\n\
                assert!(!found && said.contains(&told), "{fits}: {said}");
                axiom again : (i d : ℕ) → get i d ≡ get i (get i d)\naxiom bk-is : (n : ℕ) → bk n ≡ n\n\n";
                axiom F : ℕ → Type 0\naxiom over : (p : F zero ≡ F (suc zero)) (u : F zero) (v : F (suc zero)) → (i : 𝕀) → p i [ i = 0 ↦ u | i = 1 ↦ v ]\n\
                axiom f : ℕ → ℕ\naxiom hidden : (a b : ℕ) → Le (f b) b → f a ≡ f (f b)\n\n";
                axiom Q : ℕ → Type 0\naxiom by-1 : (a : ℕ) → Le (ping a) zero → Q a\naxiom by-2 : (a : ℕ) → Le (grow a) zero → Q a\naxiom by-3 : (a : ℕ) → Le (ping (suc a)) zero → Q a\n\n\
                axiom Q : ℕ → Type 0\naxiom by-le : (a : ℕ) → Le (ping a) zero → Q a\naxiom by-wz : (a : ℕ) → Le (wz a) a → Q a\n\n\
                axiom unit-l : (M : Mg) (a : M.car) → M.op M.e a ≡ a\naxiom mul : ℕ → ℕ → ℕ\n\n\
                c.decls
                grow : ℕ → ℕ\ngrow n = zero\n\ngrow-more : (n : ℕ) → grow n ≡ grow (suc n)\nunfolding grow\ngrow-more n = λ _. zero\n\n\
                it : (a : ℕ) (Q : ℕ → Type 0) → Q a → Q (mul zero a)\nit a Q q =";
                it : (a : ℕ) → Q a\nit a = search (by-1, by-2, by-3, ping-pong, pong-ping, grow-more, le-refl)";
                it : (a : ℕ) → Q a\nit a = search (by-le, by-wz, le-refl, ping-pong, pong-ping, wz-is)";
                json!({ "form": "fits-its-own-result", "entry": lemma("grow-more"), "rounds": 8 }),
                json!({ "form": "puts-its-own-term-back", "entry": lemma("wrap-more"), "rounds": 3 }),
                let said = d.errors[0].message.to_string();
                let told = format!("It stopped when its count of {fits} was spent");
                note.split_once("part of what others read: `")?
                out.push(v.clone());
                said.contains("would never end") && said.contains(says),
                serde_json::json!(stops)
                wrap : ℕ → ℕ\nwrap n = n\n\nwrap-more : (n : ℕ) → wrap n ≡ wrap (wrap n)\nunfolding wrap\nwrap-more n = λ _. n\n\n";
             axiom a : (s : St) → B s → A s\naxiom b : (s : St) → C s → B s\naxiom c : (s : St) → Le (back2 s).x s.x → never s → C s\n\
             axiom A : St → Type 0\naxiom B : St → Type 0\naxiom C : St → Type 0\naxiom never : St → Type 0\n\
             axiom by-a : (s : St) → (ℕ → Q (back s).x) → G s\naxiom by-b : (s : St) → (Q s.x → Q (back s).x) → G s\n\n\
             axiom flat : (s : St) → Le (back2 s).x s.x → A s\n\n\
             axiom G : L → ℕ → Type 0\naxiom long : (l : L) (a : ℕ) → Le (len {chain}) (len l) → G l a\naxiom short : (l : L) (a : ℕ) → Le (len (put l a)) (len l) → G l a\n\n\
             axiom pr : ℕ → ℕ → ℕ\naxiom Pq : ℕ → Type 0\n{}\nit : (a : ℕ) → Pq (t10 a) → Pq (t10 (v a))\nit a h = search (v-if, yes) fits 20",
             it : (a b : ℕ) (p : a ≡ b) → Fit a → Q ((j : 𝕀) → ℕ [ j = 0 ↦ p j ]) → Q ((j : 𝕀) → ℕ [ j = 0 ↦ f (p j) ])\nit a b p o q = search f-if"
             it : (l : L) (a : ℕ) → G l a\nit l a = search (len-put, long, short, le-refl)"
             it : (s : St) → A s\nit s = search (back2-is, ok1, ok2, a, b, c, flat, le-refl) depth 4"
             it : (s : St) → G s\nit s = search (back-is, by-a, by-b)"
             t : (s : St) (v : W (back s)) (P : T → Type 0) (X : Type 0) (x : X) (h : X → ⊥) → (let a0 : T = leaf (back s) v in {lets}P a{depth})\n\
             t s v P X x h = search back-is\n"
            !(d.notes.iter()).any(|(_, note)| note.contains("does not rewrite by")),
            "(h : Ls → Ls) → ((u : Ls) → P u → h (cons m u) ≡ u) → g a m ≡ m → ((f : ℕ → ℕ) (u : Ls) → P (map f u)) → h (map (g a) (cons m l)) ≡ map (g a) l",
            "(inj, ping-pong)",
            "(inj, ping-pong)",
            "(← inj, ping-pong)",
            "(← inj, ping-pong)",
            ". In the search that rewrites, a goal was left as it stood, because to rewrite it, as `simp` does, would never end. `simp` came back to a goal that it had already rewritten: `ping-pong`, `pong-ping` undo one another, so it would apply them for ever. Take one of them out of the list. In the search that rewrites, a goal was left as it stood, because to rewrite it, as `simp` does, would never end. `grow-more` fits its own result again, whatever its arguments are: what it rewrites a term to holds an instance of the side that it rewrites. `simp` has applied it to its own result 8 rounds in a row, and stops here by a rule of thumb, without proof that `grow-more` would be applied for ever. Take `grow-more` out of the list; if the proof needs it, apply it by hand",
            "`F-is`: the side that would be looked for shows its argument `n` only under a binder"
            "`search`: a goal was left as it stood, because to rewrite it, as `simp` does, would never end. `simp` came back to a goal that it had already rewritten: `ping-pong`, `pong-ping` undo one another, so it would apply them for ever. Take one of them out of the list"
            "a goal was left as it stood, because to rewrite it, as `simp` does, would never end. `grow-more` fits its own result again, whatever its arguments are: what it rewrites a term to holds an instance of the side that it rewrites. `simp` has applied it to its own result 8 rounds in a row, and stops here by a rule of thumb, without proof that `grow-more` would be applied for ever. Take `grow-more` out of the list; if the proof needs it, apply it by hand; what is tried: ",
            "a goal was left as it stood, because to rewrite it, as `simp` does, would never end. `simp` came back to a goal that it had already rewritten: `ping-pong`, `pong-ping` undo one another, so it would apply them for ever. Take one of them out of the list; what is tried: ",
            "a goal was left as it stood, because to rewrite it, as `simp` does, would never end. `wrap-more` has rewritten a term to one that contains that same term, and then that copy too, 3 rounds in a row. `simp` stops here by a rule of thumb, without proof that `wrap-more` would be applied for ever. Take `wrap-more` out of the list; if the proof needs it, apply it by hand; what is tried: ",
            "a ≡ b → map (g a) (app (cons m l) k) ≡ app (map (g b) (cons m l)) (map (g a) k)",
            "a ≡ b → map (g a) (app (cons m l) k) ≡ app (map (g b) (cons m l)) (map (g m) k)",
            "a ≡ b → map (λ x. suc (g x a)) (app (cons m l) k) ≡ app (map (λ x. suc (g x b)) (cons m l)) (map (λ x. suc (g x a)) k)",
            "axiom L : Type 0\naxiom len : L → ℕ\naxiom put : L → ℕ → L\naxiom len-put : (l : L) (a : ℕ) → len (put l a) ≡ len l\n\
            "axiom Ok1 : St → Type 0\naxiom ok1 : (s : St) → Ok1 s\naxiom ok2 : (s : St) → Ok1 s → Ok s\n\
            "axiom Q : ℕ → Type 0\naxiom G : St → Type 0\n\
            "axiom v : ℕ → ℕ\naxiom Yes : ℕ → Type 0\naxiom yes : (n : ℕ) → Yes n\naxiom v-if : (n : ℕ) → Yes n → v n ≡ n\n\
            "d q = simp d (search only q)",
            "data Box : Type 0 where\n  box : St → Box\n\nit : (s : St) → box (back s) ≡ box s\nit s = search trips",
            "e = search (map-app, e)",
            "e = search (map-app, e)",
            "e = search (map-app, e)",
            "g a m ≡ m → ((f : ℕ → ℕ) (u : Ls) → P (cons m (map f u))) → P (map (g a) (cons m l))",
            "h c d q = simp (c, d)",
            "it : (a : ℕ) → Le (grow a) zero\nit a = search (grow-more, le-refl)",
            "it : (a : ℕ) → Le (grow a) zero\nit a = search (grow-more, le-refl)",
            "it : (a : ℕ) → Le (ping a) zero\nit a = search (ping-pong, pong-ping, le-refl)",
            "it : (a : ℕ) → Le (ping a) zero\nit a = search (ping-pong, pong-ping, le-refl)",
            "it : (a : ℕ) → Le (ping a) zero\nit a = search (S, le-refl)",
            "it : (a : ℕ) → Le (ping a) zero\nit a = search S",
            "it : (a : ℕ) → Le (ping a) zero\nit a = search S",
            "it : (a : ℕ) → Le (wrap a) zero\nit a = search (wrap-more, le-refl)",
            "it : (a : ℕ) → Le (wrap a) zero\nit a = search (wrap-more, le-refl)",
            "it : (a : ℕ) → Le a zero\nit a = search le-refl",
            "it : (a : ℕ) → Le a zero\nit a = search trips depth 0",
            "it : (a : ℕ) → Le a zero\nit a = search trips",
            "it : (a : ℕ) → Le a zero\nit a = search",
            "it : (a b : ℕ) → Le (mix a b) zero\nit a b = search (mix-comm, le-refl)",
            "it : (k : ℕ) → (back (record { x = zero; k = k })).x ≡ zero\nit k = search trips",
            "it : (k : ℕ) → (back (record { x = zero; k = k })).x ≡ zero\nit k =",
            "it : (k : ℕ) → (back2 (record { x = zero; k = k })).x ≡ zero\nit k =",
            "it : (k : ℕ) → Le (back (record { x = zero; k = k })).x zero\nit k =",
            "it : (Q : ℕ → Type 0) (a : ℕ) → Q (pong a) → Q (ping a)\nit Q a h = search S",
            "it : (s : St) → back s ≡ s\nit s = search trips",
            "it : (s : St) → Ok s → (back2 (back s)).x ≡ s.x\nit s o =",
            "search (back-is, back2-is)",
            "search (back2-is, ok)",
            "search (by-1, by-2, by-3, ping-pong, pong-ping, grow-more, le-refl)",
            "search (by-le, by-wz, le-refl, ping-pong, pong-ping, wz-is)",
            "search (trips, le-refl)",
            "search trips",
            "{beneath}it : (a : ℕ) → Le (F (λ w. gg a w)) a\nit a = search (F-is, le-refl)"
            "{call}: {} steps, and {} of the kernel's",
            "{fine}it : (k : ℕ) → Fine k\nit k = search (trips, le-refl, fine)"
            "{fine}it : (k : ℕ) → Fine k\nit k = simp trips (search (le-refl, fine))"
            "{line}axiom Q : Type 0 → Type 0\n\n\
            "{line}it : (a b : ℕ) (p : a ≡ b) (o : (n : ℕ) → Fit n) → Ln (λ i. p i) → Ln (λ i. f (p i))\nit a b p o q = search f-if"
            "{line}it : (a b : ℕ) (p : a ≡ b) → Ln (λ i. p i) → Ln (λ i. f (p i))\nit a b p q = search f-if"
            "{list}: {}",
            "{map}{goal}\nit A B C e h = search only ({list}, h)"
            "{more}it : (a b : ℕ) → Le (mix b a) (mix a b)\nit a b = search (mix-comm, le-refl)"
            "{more}it : (i n : ℕ) → R (get i zero) n → R (get i zero) (bk n)\nit i n r = search ({list})"
            "{more}ruleset S = (inj, hidden, ping-pong)\n\nit : (a : ℕ) → Le (ping a) zero\nit a = search {list}"
            "{n}"
            "{PRE}\ndata W : St → Type 0 where\n  w : (s : St) → W s\n\ndata T : Type 0 where\n  leaf : (s : St) → W s → T\n  sep : T → T → T\n\n\
            "{set}: {call}: {:?}",
            "{shown}"
            "{text}: {} steps",
            (d.status, d.errors[0].kind.clone()),
            (Status::Rejected, EK::NoProofFound),
            (super::search::passes_told(d, "rewriting"), d.status)
            )
            ));
            ),
            ),
            ),
            ),
            );
            .any(|(_, note)| note.contains("does not rewrite by")),
            .collect();
            .collect();
            .collect::<String>()
            .filter(|note| note.contains("does not rewrite by"))
            .find("a goal was left as it stood")
            .find_map(|(_, note)| {
            .finding();
            .iter()
            .map(|(_, note)| note.as_str())
            .map(|i| format!("axiom n{i} : ℕ\n"))
            .map(|i| format!("let a{i} : T = sep a{0} a{0} in ", i - 1))
            .message
            .message
            .to_string();
            .unwrap_or(said.len());
            .unwrap_or_else(|| panic!("no note shows the proof: {:?}", d.notes));
            // (under a bound of 0 it applies nothing, and tells whether a rule was still to be tried)
            0,
            0,
            0,
            0,
            0,
            1,
            1,
            2
            _ => {
            ADMITTED,
            assert!(
            assert!(said.contains("Not every way was tried"), "{text}: {said}");
            check_file(&text, antt_terms::StackBudget::UNLIMITED)
            check_file(&text, antt_terms::StackBudget::UNLIMITED)
            d.notes
            d.steps.elaboration
            d.steps.elaboration < 10_000,
            d.steps.elaboration < 30_000 && d.steps.kernel < 30_000,
            d.steps.elaboration,
            d.steps.kernel
            format!(
            format!(
            format!("{built}\nit : (a : ℕ) → Pq (t20 (lf (u a)))\nit a = search u-is"),
            format!("{calls}\nit : (a : ℕ) → Pq (t20 (u a))\nit a = search u-is"),
            format!("{calls}\nit : (a : ℕ) → Pq (t20 a) → Pq (t20 (u a))\nit a h = search u-is"),
            format!("{text}abbrev t{i} : {of} → {of}\nt{i} x = {two} (t{j} x) (t{j} x)\n")
            if o.get("form").and_then(|f| f.as_str()) == Some("would-never-end") {
            let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
            let d = (c.decls.iter().find(|d| d.name == "it")).expect("a report");
            let j = i - 1;
            None,
            o.values().for_each(|v| stops_in(v, out));
            panic!(
            Some("contains that same term"),
            Some("fits its own result again"),
            Some("undo one another"),
            Status::Admitted => found = true,
            Status::Admitted,
            Status::Admitted,
            Status::Admitted,
            Status::Admitted,
            Status::Admitted,
            Status::Admitted,
            Status::Admitted,
            Status::Admitted,
            Status::Admitted,
            Status::Admitted,
            Status::Admitted,
            Status::Rejected,
            Status::Rejected,
            Status::Rejected,
            Status::Rejected,
            Status::Rejected,
            Status::Rejected,
            Status::Rejected,
            Status::Rejected,
            Status::Rejected,
            Status::Rejected,
            stop(
            stop(
            stop(ring()),
            super::matter_decl::found(&format!("{PRE}\n{more}{text}\n")).expect("has a matter");
            told[0]
            told[0].contains(named) && !told[0].contains(unnamed),
            towers("ℕ", "pr", 10)
            verdict(&format!("{signature} {shown}")),
            wrong.push(format!(
            }
            }
            })
         axiom get-put : (l : L) (i : I) → In i l → get (put l i) i ≡ zero\n\
         axiom In' : I → L → Type 0\naxiom in-of : (i : I) (l : L) → In' i l → In i l\naxiom in'-of : (i : I) (l : L) → In i (put l i) → In' i l\n\n\
         axiom Lt : ℕ → ℕ → Type 0\naxiom le-of-lt : (a b : ℕ) → Lt a b → Le a b\naxiom lt-of-le : (a b : ℕ) → Le (suc a) b → Lt a b\n\
         axiom run-more : (s : St) → run s ≡ record { x = (run (step s)).x; k = (run (step s)).k }\n\n\
         axiom t-1 : (n : ℕ) → Pz (t (pr zero n)) → t n ≡ n\naxiom t-2 : (n : ℕ) → Pz (t (pr (suc zero) n)) → t n ≡ n\n\
         axiom t-3 : (n : ℕ) → Pz (t (pr (suc (suc zero)) n)) → t n ≡ n\n\n\
         it : (a : ℕ) → Le (t a) a\nit a = search (t-1, t-2, t-3, le-refl) depth 9",
         it : (f : Seg → ℕ) → f l ≡ f r\nit f = search seg",
         it : (l : L) (a : ℕ) → len {chain} ≡ len l\nit l a = search len-put"
         it : (s : St) → Le (run s).x zero\nit s = search (run-more, le-refl)",
         it : All (λ (j : ℕ). (back (record { x = j; k = j })).x) ≡ All (λ (j : ℕ). j)\nit = search trips",
         {}it : (l : L) → Le ({sum}) zero\nit l = search (get-put, le-of-lt, lt-of-le, in-of, in'-of, le-refl)",
        !(d.notes.iter()).any(|(_, note)| note.contains("does not rewrite by")),
        !d.notes
        "a place costs {first} steps from 4 to 8 places, and {second} from 8 to 16"
        "axiom again : (s : St) → Ok (back2 s) → back2 s ≡ s\n\nit : (s : St) → (back2 s).x ≡ s.x\nit s = search again",
        "axiom L : Type 0\naxiom I : Type 0\naxiom at : ℕ → I\naxiom In : I → L → Type 0\naxiom get : L → I → ℕ\naxiom put : L → I → L\naxiom add : ℕ → ℕ → ℕ\n\
        "axiom L : Type 0\naxiom len : L → ℕ\naxiom put : L → ℕ → L\naxiom len-put : (l : L) (a : ℕ) → len (put l a) ≡ len l\n\n\
        "axiom step : St → St\naxiom run : St → St\n\
        "axiom t : ℕ → ℕ\naxiom pr : ℕ → ℕ → ℕ\naxiom Pz : ℕ → Type 0\n\
        "axiom u : ℕ → ℕ\naxiom u-is : (n : ℕ) → u n ≡ n\naxiom pr : ℕ → ℕ → ℕ\naxiom Pq : ℕ → Type 0\n{}",
        "axiom u : ℕ → ℕ\naxiom u-is : (n : ℕ) → u n ≡ n\ndata Tr : Type 0 where\n  lf : ℕ → Tr\n  nd : Tr → Tr → Tr\n\naxiom Pq : Tr → Type 0\n{}",
        "data All : (ℕ → ℕ) → Type 0 where\n  all : (f : ℕ → ℕ) → All f\n\n\
        "data Seg : Type 0 where\n  l r : Seg\n  seg : Path Seg l r\n\n\
        "it : (a b : ℕ) → (backP (a, (zero, b))).1.0 ≡ zero\nit a b = search trips",
        "it : (a b : ℕ) → a ≡ b → Le a b\nit a b h = search (h, le-refl)",
        "it : (a b : ℕ) → a ≡ b → Le a b\nit a b h = search le-refl",
        "it : (k : ℕ) → (back (record { x = zero; k = k })).x ≡ suc zero\nit k = search trips",
        "it : (k : ℕ) → (back (record { x = zero; k = k })).x ≡ zero\nit k = search trips",
        "it : (k : ℕ) → (back2 (record { x = zero; k = k })).x ≡ zero\nit k = search (back2-is, ok)",
        "it : (k : ℕ) → (j : ℕ) → Le (back (record { x = j; k = k })).x j\nit k = search (trips, le-refl)",
        "it : (k : ℕ) → Le (back (record { x = zero; k = k })).x (suc zero)\nit k = search (trips, le-refl)",
        "it : (k : ℕ) → Le (back (record { x = zero; k = k })).x (suc zero)\nit k = search (trips, le-refl)",
        "it : (k : ℕ) → Le (back (record { x = zero; k = k })).x zero\nit k = search (trips, le-refl)",
        "it : (P : ℕ → Type 0) (k : ℕ) → P (back (record { x = zero; k = k })).x → P zero\nit P k h = search trips",
        "it : (P : ℕ → Type 0) (s : St) → P (back s).x → P (back (back s)).x\nit P s h = search trips",
        "it : (s : St) → (back2 s).x ≡ s.x\nit s = search back2-is",
        "it : (s : St) → Ok s → (back2 s).x ≡ s.x\nit s = search back2-is",
        "it : (s : St) → Ok s → (back2 s).x ≡ s.x\nit s o = search back2-is",
        "it : (s : St) → twice (back s) ≡ s.x\nit s = search (trips, twice)",
        "it : (s : St) → twice (back s) ≡ twice s\nit s = search trips",
        "these say something else:\n{}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{beneath}it : (a : ℕ) → Le (F (λ w. gg a w)) (suc a)\nit a = search (F-is, le-refl)"
        "{chain}it : (s : St) → (back2 s).x ≡ s.x\nit s = search (back2-is, ok1, ok2, ok3)"
        "{more}it : (a : ℕ) → Le (ping a) zero\nit a = search (inj, over, hidden, ping-pong)"
        "{more}it : (a : ℕ) → ping a ≡ pong a\nit a = search (inj, ping-pong)"
        "{said}"
        "{said}"
        "{told}"
        "{told}"
        "{told}"
        "{} steps",
        "{} steps",
        "{} steps",
        "{}",
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        ("(hidden, S)", "`hidden`", "`inj`"),
        ("(inj, S)", "`inj`", "`hidden`"),
        ("(S, hidden)", "`hidden`", "`inj`"),
        ("(S, inj)", "`inj`", "`hidden`"),
        ("Ls (Map B) → Ls (Map A)", "e", Status::Admitted),
        ("Map A → Map B", "← e", Status::Admitted),
        ("Map B → Map A", "e", Status::Admitted),
        ("Map C → Map A", "e", Status::Rejected),
        (&said[from..to], at.as_str(), stops.len()),
        (0..n)
        (d.notes.iter()).any(|(_, note)| note.contains(
        (d.notes.iter()).any(|(_, note)| note.contains("does not rewrite by `← inj`")),
        (Status::Rejected, Some(EK::RewriteNeedsPath))
        ))
        )),
        )),
        )),
        )),
        )),
        )),
        )),
        )),
        )),
        ));
        ));
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        );
        );
        );
        );
        );
        );
        );
        );
        )]
        .0,
        .collect();
        .filter(|(_, m)| m.contains("would never end"))
        .find(". In the search that rewrites")
        .find(|note| note.contains("does not rewrite by")))
        .iter()
        .map(|(at, m)| (at.text(&src), &**m))
        .unwrap_or(said.len());
        // (a function type is entered first; the instance names a variable that is bound inside the goal)
        // (a goal that is no path, which a lemma proves once it is rewritten)
        // (a hypothesis that is a path and is not listed is no equation)
        // (a listed hypothesis that is a path is an equation)
        // (a premise that is itself proved by a rewriting)
        // (a premise that nothing proves)
        // (an argument of the function type is a hypothesis for an equation's premise)
        // (an equation with a premise, which a lemma of the list proves; which a hypothesis proves)
        // (commutativity is applied only where that makes the term smaller, and comes to rest)
        // (hypotheses are not rewritten; and the goal is rewritten past a hypothesis that it would have met half way)
        // (nothing is opened as a definition)
        // (the same goals with a false right side)
        // (under a record's projection; under a pair's; under a function that is no constructor)
        // (where a note shows the proof)
        // (without that proof the refusal says whether something was left: 2¹¹ places are told apart)
        [(
        _ => {}
        ADMITTED
        ADMITTED
        ADMITTED
        ADMITTED
        ADMITTED
        ADMITTED
        ADMITTED
        ADMITTED
        ADMITTED
        ADMITTED
        ADMITTED
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(d.notes.iter().any(told), "{list}: {:?}", d.notes);
        assert!(shown.contains("coe 1 0"), "{shown}");
        assert!(t.steps.elaboration < 2_000_000, "{depth}: {:?}", t.steps);
        assert_eq!(
        assert_eq!(
        assert_eq!((count, found), (made, status), "{text}");
        assert_eq!(d.errors[0].kind, EK::NoProofFound, "{text}");
        assert_eq!(d.status, status, "{call}: {said:?}");
        assert_eq!(d.status, status, "{goal}: {:?}", d.errors);
        assert_eq!(d.status, status, "{proof}: {:?}", d.errors);
        assert_eq!(d.status, status, "{set}: {call}");
        assert_eq!(d.status, Status::Admitted, "{list}");
        assert_eq!(d.status, Status::Admitted, "{signature}");
        assert_eq!(d.status, Status::Rejected, "{text}");
        assert_eq!(t.status, Status::Admitted, "{depth}: {:?}", t.errors);
        assert_eq!(told, left, "{depth}: {said}");
        assert_eq!(told.len(), 1, "{list}: {:?}", d.notes);
        assert_eq!(verdict(text), ADMITTED, "{text}");
        assert_eq!(verdict(text), NO_PROOF, "{text}");
        c.decls.swap_remove(at)
        d.notes
        d.notes
        d.notes
        d.notes
        d.steps.elaboration
        d.steps.elaboration
        d.steps.elaboration
        d.steps.elaboration < 20_000,
        d.steps.elaboration < 300_000,
        d.steps.elaboration < 700_000,
        d.steps.largest_task.elaboration
        format!("abbrev t0 : {of} → {of}\nt0 x = x\n"),
        format!("add ({sum}) (get (put l (at n{i})) (at n{i}))")
        if !led_in || !said[from..].starts_with(clause) || stops != [datum] {
        if let Some(says) = says {
        let (_, matter) =
        let (count, found) = antt_terms::with_large_stack(move |_| {
        let at = (c.decls.iter().position(|d| d.name == "it")).unwrap_or_else(|| {
        let c = antt_terms::with_large_stack(move |_| {
        let c = antt_terms::with_large_stack(move |_| {
        let call = text.rsplit("\n\n").next().expect("the call");
        let d = report(&format!(
        let d = report(&format!(
        let d = report(&format!("abbrev {signature} {call}"));
        let d = report(&format!("{lists}{goal}\nit m a b g l k P {proof}"));
        let d = report(&format!("{more}ruleset S = {set}\n\n{call}"));
        let d = report(&format!("{more}{text}"));
        let d = report(&format!("{three} fits {fits}"));
        let d = report(&places(n));
        let d = report(&text);
        let d = report(&text);
        let from = said
        let led_in = said[..from].ends_with(". In the search that rewrites, ");
        let lets: String = (1..=depth)
        let mut c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let mut stops = Vec::new();
        let said = c.decls.last().expect("the declaration").errors[0]
        let said = d.errors.first().map(|e| e.message.finding());
        let said = d.errors[0].message.to_string();
        let said = report(&format!("{more}{text}")).errors[0]
        let shown = (d.notes.iter())
        let src = format!("{PRE}\n{text}\n");
        let t = c.decls.last().expect("the declaration");
        let text = format!(
        let text = format!(
        let text = without.replace(" (x : X)", "").replace(" X x h", " X h");
        let told = said.contains("Not every way was tried");
        let told = |(_, note): &(_, String)| note.contains("does not rewrite by `again`");
        let told: Vec<&str> = (d.notes.iter())
        let without = text.clone();
        match d.status {
        NO_PROOF
        notes,
        said.contains("`back2-is` fits a part of the goal, and was not applied there: no proof was found of its premise `Ok s`"),
        said.contains("`rewriting by the list's equations`"),
        second <= first + first / 2,
        serde_json::json!(stops)
        serde_json::Value::Array(a) => a.iter().for_each(|v| stops_in(v, out)),
        serde_json::Value::Object(o) => {
        Status::Rejected
        stops_in(&matter, &mut stops);
        super::matter_decl::found(&format!("{PRE}\n{text}\n")).expect("has a matter");
        told.contains("`hidden`: the side that would be looked for does not show its argument `b`"),
        told.contains("`inj`: the side that would be looked for is a bare variable"),
        told.contains("`over`: its path lies over a line of types that varies"),
        towers("Tr", "nd", 20)
        towers("ℕ", "pr", 20)
        verdict(
        verdict(
        verdict("it : (a : ℕ) → Le a a\nit a = search (← le-refl)"),
        verdict("it : (a : ℕ) → ping a ≡ pong a\nit a = search (← ping-pong)"),
        verdict(&format!(
        verdict(&format!(
        verdict(&format!(
        verdict(&format!(
        verdict(&format!(
        verdict(&format!(
        verdict(&format!(
        verdict(&format!(
        verdict(&format!(
        verdict(&format!("ruleset turned = (← ping-pong)\n\n{goal} turned")),
        wrong.is_empty(),
        wrong.join("\n")
        |text, i| {
        }
        }
        }
        }
        });
        });
        });
        });
        },
    (1..=n).fold(
    (d.status, d.errors.first().map(|e| e.kind.clone()))
    )
    )
    )
    ));
    ));
    ));
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    .unwrap_or_else(|| panic!("no such note: {notes:?}"));
    // (a call that an earlier search proves has not asked)
    // (a call that the last search proves is told only of an entry that is marked)
    // (an argument that stands only under a binder is found in the call's second attempt; the note of the first stands if that finds no proof)
    // (an entry that ends in no path cannot be turned)
    // (an entry that is written in the call is named, whether or not a set of the same call holds it too, and in either order; the set's other members are not)
    // (as a lemma it is applied as it is stated)
    // (commutativity that serves: one turn makes the two sides alike)
    // (of a member of a named set nothing is said at the call, refused or proved, marked or not: whoever calls a set need not have written it)
    // (so in a set)
    // (The kernel refuses to rewrite `back s` beside `v`, at 2¹¹, 2¹⁴ and 2²⁰ places. The look for a proof of the empty type, which comes later, proves the goal.)
    // (the search goes on: another rule proves the goal whose first premise has met the bound)
    // (too small a count is told as that; from some count on the proof is found)
    // (under the face `j = 0` the premise `Fit (p j)` is `Fit a`, and mentions the dimension no longer)
    // The clause WHOLE, as far as the words that follow it, and what the refusal's data hold of the stop. It quotes `simp`'s sentence (`what_goes_on_for_ever_is_said_whole` in tests/simp.rs has those), without the "`simp`: " that two of
    // the four begin with; the other two begin "`simp` came back …", and are quoted as they are.
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    antt_terms::with_large_stack(move |_| {
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(!told.contains("ping-pong"), "{told}");
    assert!(d.notes.is_empty(), "{:?}", d.notes);
    assert!(found);
    assert!(said.contains("given up after 64 rounds"), "{said}");
    assert!(said.contains("its count of 1000 was spent"), "{said}");
    assert!(said.contains("Not every way was tried"), "{said}");
    assert!(said.contains("Not every way was tried"), "{said}");
    assert!(said.contains("Rewritten, the goal is `Le 0 1`"), "{said}");
    assert!(second < 4_000, "a place costs {second} steps");
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(d.errors[0].kind, EK::NoProofFound);
    assert_eq!(d.status, Status::Admitted);
    assert_eq!(d.status, Status::Admitted);
    assert_eq!(d.status, Status::Admitted);
    assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
    assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
    assert_eq!(d.status, Status::Rejected);
    assert_eq!(d.status, Status::Rejected);
    assert_eq!(d.status, Status::Rejected);
    assert_eq!(d.status, Status::Rejected);
    assert_eq!(d.status, Status::Rejected);
    assert_eq!(d.status, Status::Rejected, "{text}");
    assert_eq!(stops, [stop(ring()), stop(grows)]);
    assert_eq!(verdict(&format!("{field} depth 0")), NO_PROOF);
    assert_eq!(verdict(&format!("{field} depth 1")), ADMITTED);
    assert_eq!(verdict(&format!("{goal} (← ping-pong)")), ADMITTED);
    assert_eq!(verdict(&format!("{goal} ping-pong")), NO_PROOF);
    assert_eq!(verdict(&format!("{laws} search (unit-l MM)")), ADMITTED);
    assert_eq!(verdict(&format!("{laws} search (unit-l, MM)")), NO_PROOF);
    assert_eq!(verdict(&format!("{laws} simp (unit-l, MM) q")), ADMITTED);
    assert_eq!(verdict(&format!("{mixed} depth 1")), NO_PROOF);
    assert_eq!(verdict(&format!("{mixed} depth 2")), ADMITTED);
    assert_eq!(verdict(&format!("{premise} depth 1")), NO_PROOF);
    assert_eq!(verdict(&format!("{premise} depth 2")), ADMITTED);
    assert_eq!(verdict(&format!("{text} depth 3")), NO_PROOF);
    assert_eq!(verdict(&format!("{text} depth 4")), ADMITTED);
    assert_eq!(verdict(&format!("{three} fits 1")), NO_PROOF);
    assert_eq!(verdict(&text), ADMITTED);
    assert_eq!(verdict(&writes(20)), ADMITTED);
    assert_eq!(verdict(&writes(64)), ADMITTED);
    assert_eq!(verdict(three), ADMITTED);
    d.errors[0].message.to_string()
    for (depth, left) in [(11, false), (14, true), (20, true)] {
    for (goal, list, status) in [
    for (goal, proof, status) in [
    for (list, named, unnamed) in [
    for (set, call, status) in [
    for (signature, call) in [
    for (text, clause, datum) in [
    for (text, made, status) in [
    for (text, says) in [
    for (text, status) in [
    for fits in 1..=20 {
    for list in ["bk-is, again", "again, bk-is"] {
    for text in [
    for text in [
    format!(
    format!(
    json!({ "form": "undo-one-another", "entries": [lemma("ping-pong"), lemma("pong-ping")] })
    json!({ "form": "would-never-end", "why": why })
    json!({ "written": name, "item": super::matter_decl::admitted(name), "brought_by": null })
    let (at, matter) =
    let (at_4, at_8, at_16) = (steps(4), steps(8), steps(16));
    let (first, second) = ((at_8 - at_4) / 4, (at_16 - at_8) / 8);
    let beneath = "axiom F : (ℕ → ℕ) → ℕ\naxiom gg : ℕ → ℕ → ℕ\naxiom F-is : (n : ℕ) → F (λ w. gg n w) ≡ n\n\n";
    let built = format!(
    let calls = format!(
    let chain = "axiom Ok1 : St → Type 0\naxiom Ok2 : St → Type 0\naxiom ok1 : (s : St) → Ok1 s\naxiom ok2 : (s : St) → Ok1 s → Ok2 s\naxiom ok3 : (s : St) → Ok2 s → Ok s\n\n";
    let chain = (0..65).fold("l".to_string(), |l, _| format!("(put {l} a)"));
    let chain = (0..n).fold("l".to_string(), |l, _| format!("(put {l} a)"));
    let d = report(
    let d = report(
    let d = report(
    let d = report(
    let d = report(&format!(
    let d = report(&format!(
    let d = report(&format!(
    let d = report(&format!("{more}{proved} (inj, ping-pong)"));
    let d = report(&format!("{more}{proved} (← inj, ping-pong)"));
    let d = report(text);
    let d = report(text);
    let d = report(text);
    let field = "it : (k : ℕ) → (back (record { x = zero; k = k })).x ≡ zero\nit k = search trips";
    let fine = "data Fine : ℕ → Type 0 where\n  fine : (k : ℕ) → Le (back (record { x = zero; k = k })).x zero → Fine k\n\n";
    let from = said
    let goal = "it : (Q : ℕ → Type 0) (a : ℕ) → Q (ping a) → Q (pong a)\nit Q a h = search";
    let grows = json!({ "form": "fits-its-own-result", "entry": lemma("grow-more"), "rounds": 8 });
    let laws = "record Mg : Type 1 where\n  car : Type 0\n  e : car\n  op : car → car → car\n\n\
    let line = "axiom f : ℕ → ℕ\naxiom Fit : ℕ → Type 0\naxiom f-if : (n : ℕ) → Fit n → f n ≡ n\naxiom Ln : ((i : 𝕀) → ℕ [ ]) → Type 0\n\n";
    let lists = "data Ls : Type 0 where
    let map = "data Ls (A : Type 0) : Type 0 where
    let mixed = "it : (k : ℕ) → Le (back (record { x = zero; k = k })).x zero\nit k = search (trips, le-refl)";
    let more = "axiom get : ℕ → ℕ → ℕ\naxiom bk : ℕ → ℕ\naxiom R : ℕ → ℕ → Type 0\n\
    let more = "axiom inj : (a b : ℕ) → suc a ≡ suc b → a ≡ b\n\
    let more = "mix : ℕ → ℕ → ℕ\nmix a b = zero\n\nmix-comm : (a b : ℕ) → mix a b ≡ mix b a\nunfolding mix\nmix-comm a b = λ _. zero\n\n\
    let mut found = false;
    let mut stops = Vec::new();
    let mut wrong = Vec::new();
    let notes: Vec<&str> = d.notes.iter().map(|(_, note)| note.as_str()).collect();
    let notes: Vec<(&str, &str)> = (d.notes.iter())
    let premise = "it : (k : ℕ) → (back2 (record { x = zero; k = k })).x ≡ zero\nit k = search (back2-is, ok)";
    let proved = "it : (Q : ℕ → Type 0) (a : ℕ) → Q (pong a) → Q (ping a)\nit Q a h = search";
    let said = d.errors[0].message.to_string();
    let said = d.errors[0].message.to_string();
    let said = refusal(
    let said = refusal("it : (s : St) → (back2 s).x ≡ s.x\nit s = search back2-is");
    let said = refusal(&writes(65));
    let said = refusal(text);
    let src = format!("{PRE}\n{text}\n");
    let src = format!("{PRE}\n{text}\n");
    let steps = |n: usize| {
    let sum = (1..n).fold("get (put l (at n0)) (at n0)".to_string(), |sum, i| {
    let text = "grow : ℕ → ℕ\ngrow n = zero\n\ngrow-more : (n : ℕ) → grow n ≡ grow (suc n)\nunfolding grow\ngrow-more n = λ _. zero\n\n\
    let text = "wz : ℕ → ℕ\nwz n = n\n\nwz-is : (n : ℕ) → wz n ≡ n\nunfolding wz\nwz-is n = λ _. n\n\n\
    let text = format!(
    let three = "axiom v : ℕ → ℕ\naxiom Yes : ℕ → Type 0\naxiom yes : (n : ℕ) → Yes n\naxiom v-if : (n : ℕ) → Yes n → v n ≡ n\n\
    let to = said.find("; what is tried: ").unwrap_or(said.len());
    let told = (notes
    match v {
    stops_in(&matter, &mut stops);
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    })
    });
    };
  cons : ℕ → Ls → Ls
  k : ℕ
  le-refl : (n : ℕ) → Le n n
  nil : Ls
  nil : Ls A
  ok : (s : St) → Ok s
  q : Q X f
  suc : ℕ → ℕ
  x : ℕ
  zero : ℕ
"#;
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `search L` rewrites a goal that nothing else proves by the equations of `L` (spec §4.13, "Rewriting"), end to end.
/// `back` stands for a round trip that is the identity by a lemma and not by computation, as `getD (set l i a) i d` is `a`.
/// `by-le` would be rewritten for ever; that of `by-wz` comes to rest, and `le-refl` proves what is left.)
/// `n` places that an equation fits, whose premise nothing proves.
/// `n` writes under `len`, which take a round each.
/// `t0` to `tn`, each of which holds the one before it twice, under `two`: `tn x` is a graph of n nodes and a tree of 2ⁿ.
/// `←` turns an entry round for the rewriting, and for nothing else.
/// A clause has fired, and a round has written what it left. That is still the function's code, where a variable that the code applies stands for an application or a λ.
/// A declared lemma that the list writes, as an entry in a refusal's data.
/// A goal that is a small graph and a large tree, as the states of a program's model are. What the search adds to `simp`'s rounds goes by the graph: how a goal is known, the rule's
/// A path between types moves a goal that is a call, also where the line is ill typed with the call opened.
/// A refusal names the equation that fits a part of the goal, and the premise for want of which it was not applied; and it shows what the goal was rewritten to.
/// A rewriting that was stopped, since it goes on for ever as `why` says.
/// A second call, `simp L (search L)`, sees the goal. The rule sees every goal that the search comes to. Here the goal itself holds nothing to rewrite: it is a lemma's
/// An entry that ends in a path and by which nothing can be rewritten is named in a note, with why, if the last search was come to.
/// An equation over a record of laws. For `simp` a declared constant of the list settles the record. To `search` such a constant is a lemma, so the entry is written applied.
/// An equation that fits its own result at any arguments is left out once it has looped, and the others rewrite the goal.
/// An equation that unfolds at other arguments in each round. Whether or not one of `simp`'s tests sees it, the rule ends soon, at the latest by the bound on its rounds, and the
/// and not that every way was tried.
/// constant path: there the kernel compares two graphs under a dimension, for `simp` as for this.)
/// Every value in `v` of the form `would-never-end`, outermost first.
/// How `ping-pong` and `pong-ping` go on for ever.
/// lemmas that may fit bounds the tree, since each premise that is searched for takes one.
/// One rewriting makes at most 64 rounds. That bound ends the rule and not the search, and it is told as what it is.
/// premise that does.
/// refusal says that something was left untried.
/// Sets that would rewrite for ever end in a refusal that says so, and soon.
/// Several rewritings that were stopped: each is told in its own clause, in the order in which it was met, and one that says what another has said is told once; so in the data.
/// term, and the proof that goes to the kernel. The sharing runs through calls of a function that does not unfold, and through a constructor. (Not so at a path that is left to the
/// The place stands under a dimension that the goal binds, and the equation's premise mentions that dimension. It is searched for where it stands.
/// The premises of the equations draw on the call's count of lemmas that may fit. Where it is spent on them, the refusal says that the count was spent,
/// The report of `it`, which `text` declares after [`PRE`].
/// The rule counts as one lemma, and what is left is proved one lemma lower. So are the equations' premises.
/// The same goal stands under two hypotheses, in two branches, and only the second proves it. What has failed under the first is no answer under the second.
/// The search that rewrites is the last, and is made only at need: what an earlier search proves pays nothing for it, and a list with no entry that ends in a path has none.
/// The status of `it`, and the kind of its first error.
/// Three equations fit one term, and the premise of each holds that term's like again: a tree of rewritings below rewritings, three ways at each. No lemma ever fits, yet the count of
/// What `it`'s first error says, all of it.
/// Where a proof is found all the same, a rewriting that was stopped is told in a note, whole. (The goals are rewritten only in the last search, which is made if the others find nothing: so here the proof needs a rewriting too. The premise of
/// Where others read the proof, a note shows it. What it shows, written in the call's place, is admitted.
/// Where the kernel refuses a rewrite at many places, `search` does not spend its call on finding those at fault.
abbrev app : Ls → Ls → Ls
abbrev map : (ℕ → ℕ) → Ls → Ls
abbrev Map : Type 0 → Type 0
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
app (cons x xs) ys = cons x (app xs ys)
app nil ys = ys
back : St → St
back s = s
back-is : (s : St) → back s ≡ s
back-is s = λ _. s
back2 : St → St
back2 s = s
back2-is : (s : St) → Ok s → back2 s ≡ s
back2-is s o = λ _. s
backP : ℕ × (ℕ × ℕ) → ℕ × (ℕ × ℕ)
backP p = p
backP-is : (p : ℕ × (ℕ × ℕ)) → backP p ≡ p
backP-is p = λ _. p
const ADMITTED: (Status, Option<EK>) = (Status::Admitted, None);
const NO_PROOF: (Status, Option<EK>) = (Status::Rejected, Some(EK::NoProofFound));
const PRE: &str = r#"data ℕ : Type 0 where
data Le : ℕ → ℕ → Type 0 where
data Ok : St → Type 0 where
data Q (X : Type 0) (f : X → ℕ) : Type 0 where
fn a_count_that_is_spent_on_the_premises_is_told() {
fn a_failing_call_grows_linearly_in_the_places_whose_premise_fails() {
fn a_goal_that_failed_under_one_hypothesis_is_searched_for_under_another() {
fn a_goal_that_nothing_else_proves_is_rewritten() {
fn a_goal_that_shares_its_parts_costs_its_graph() {
fn a_lemma_fits_the_code_that_a_round_has_written() {
fn a_marked_entry_rewrites_from_right_to_left() {
fn a_path_between_types_moves_a_call() {
fn a_path_constructor_that_has_rewritten_is_not_told_as_idle() {
fn a_premise_at_a_shared_place_is_counted_once() {
fn a_premise_that_fails_at_one_height_is_proved_at_a_greater() {
fn a_premise_that_mentions_a_dimension_of_the_goal() {
fn a_refusal_names_the_premise_that_was_wanted() {
fn a_rewriting_has_a_bound_on_its_rounds() {
fn a_rewriting_that_only_a_premise_needs() {
fn a_rewriting_that_was_cut_is_made_again_with_more_height() {
fn a_rewriting_that_would_never_end_is_noted_where_a_proof_is_found() {
fn an_entry_that_ends_in_a_path_and_is_no_equation_is_told() {
fn an_equation_over_a_record_of_laws_is_listed_applied() {
fn an_equation_that_fits_its_own_result_is_left_out() {
fn an_equation_that_unfolds_for_ever_ends_the_rule_soon() {
fn an_equation_whose_premise_wants_the_equation_ends() {
fn equations_that_go_on_for_ever_end_the_rule() {
fn it_counts_as_a_lemma_toward_the_depth() {
fn lemma(name: &str) -> serde_json::Value {
fn places(n: usize) -> String {
fn refusal(text: &str) -> String {
fn report(text: &str) -> DeclReport {
fn rewritings_that_would_never_end_are_each_told_once() {
fn ring() -> serde_json::Value {
fn stop(why: serde_json::Value) -> serde_json::Value {
fn stops_in(v: &serde_json::Value, out: &mut Vec<serde_json::Value>) {
fn telling_the_places_of_a_refused_line_apart_ends_with_the_count_of_steps() {
fn that_search_is_the_last_and_is_made_only_at_need() {
fn the_count_bounds_the_rewritings_below_rewritings() {
fn the_proof_that_is_shown_reads_back() {
fn towers(of: &str, two: &str, n: usize) -> String {
fn verdict(text: &str) -> (Status, Option<EK>) {
fn what_it_does_not_prove() {
fn writes(n: usize) -> String {
infix 4 ◌≡◌
it : (A B C : Type 0) → A ≡ B → ";
it : (m a b : ℕ) (g : ℕ → ℕ → ℕ) (l k : Ls) (P : Ls → Type 0) → ";
K : {X Y : Type 0} → (X → Y) → X → ℕ
K f x = zero
look : {B : Type 0} → Ls (ℕ × B) → ℕ → Ls B
look l n = nil
Map B = Q (Ls (ℕ × B)) (K (look {B = B}))
map f (cons x xs) = cons (f x) (map f xs)
map f nil = nil
map-app : (f : ℕ → ℕ) (l m : Ls) → map f (app l m) ≡ app (map f l) (map f m)
map-app f (cons x l) m = λ i. cons (f x) (map-app f l m i)
map-app f nil m = λ i. map f m
ping : ℕ → ℕ
ping n = n
ping-pong : (n : ℕ) → ping n ≡ pong n
ping-pong n = λ _. n
pong : ℕ → ℕ
pong n = n
pong-ping : (n : ℕ) → pong n ≡ ping n
pong-ping n = λ _. n
record St : Type 0 where
ruleset trips = (back-is, backP-is)
twice : St → ℕ
twice s = s.x
unfolding back
unfolding back2
unfolding backP
unfolding ping pong
unfolding ping pong
use crate::elab::error::ElabErrorKind as EK;
use crate::session::{DeclReport, Status, check_file};
use serde_json::json;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
