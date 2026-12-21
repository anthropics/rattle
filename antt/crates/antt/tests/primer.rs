























                        .fold(l.trim_start(), |l, mark| l.strip_prefix(mark).unwrap_or(l));
                        from std.Nat use ℕ, zero, suc, ◌+◌\n\
                        from std.Option use Option, none, some\n";
                    .with_file_name(format!("antt-primer-cache-{}", std::process::id())),
                    heads.iter().any(|head| l.starts_with(head))
                    let l = (marks.iter())
                    let marks = ["unfoldable ", "abbrev ", "axiom ", "pub "];
                    || l.contains(" checked together: ")
                    || l.contains(": library `")
                "ANTT_CACHE_DIR",
                "lib/src/{}.antt",
                "no line of {file} begins with {name}'s declaration"
                "the primer no longer mentions {name}"
                .expect("a part");
                .find(|part| !part.is_empty())
                .is_file()
                .join(format!("lib/native/src/{module}.antt"))
                .split('◌')
                // (and the run's own line, the last)
                block.push('\n');
                block.push_str(line);
                format!("data {name} "),
                format!("record {name} "),
                format!("{name} :"),
                format!("{name} {{"),
                l.contains("Open.antt")
                mentioned.contains(&name) || mentioned.contains(&part),
                module.trim_start_matches("std.").replace('.', "/")
                open = Some((wanted, block));
                self.dir
                text.lines().any(|l| {
                }),
             abbrev h2 : (p : zero ≡ zero) → (i j : 𝕀) → ℕ\nh2 p = λ i j. hcom 0 1 zero [ i = 0 ↦ k. p k | j = 0 ↦ k. ? ]\n\n\
             abbrev h3 : (p : zero ≡ zero) → (i j : 𝕀) → ℕ\nh3 p = λ i j. hcom 0 1 zero [ j = 0 ↦ k. ? | i = 0 ↦ k. p k ]\n\n\
             abbrev hs : (p : zero ≡ zero) → (i j : 𝕀) → ℕ [ i = 0 ↦ p j | i = 1 ↦ p j | j = 0 ↦ zero | j = 1 ↦ zero ]\nhs p = λ i j. ?\n\n\
             abbrev pr : (p q : zero ≡ zero) → p ∙ q ≡ p ∙ q\nunfolding ◌∙◌\npr p q = ?h\n"
             abbrev t1 : (p : zero ≡ zero) → ◌≡◌ {{A = ℕ × (zero ≡ zero)}} (zero, p) (zero, p)\nt1 p = λ i. (zero, λ j. ?)\n\n\
             abbrev t2 : (p : zero ≡ zero) → ◌≡◌ {{A = ℕ × (zero ≡ zero)}} (zero, p) (zero, p)\nt2 p = λ i. (?, p)\n\n\
            "(a : ℕ) → a < 100 → a + 1 < 256",
            "(a b c d : ℕ) → a ≤ b → b < c → c ≤ d → a < d",
            "(i n : ℕ) → i < n → i + i + 2 ≤ n + n",
            "(i n : ℕ) → i < n → i ≤ n - 1",
            "(n : ℕ) → 60 ≤ n → 100 < n + 50",
            "0 declaration(s) admitted, 0 rejected, 0 with holes; stopped before the end of the file",
            ": 28 declaration(s) admitted, 0 rejected, 0 with holes",
            "`(λ i. …) ≡ (λ i. …)` is refused (`ExpectedFunctionType`)",
            "`->`, `forall`, `∀ x`: write `→`",
            "`->`, `forall`, `∀ x`: write `→`",
            "`_+_`, Agda's name of an operator: write `◌+◌`",
            "`_+_`, Agda's name of an operator: write `◌+◌`",
            "`_+_`⋯`◌+◌`",
            "`_⊕_` is not an operator name: its argument places are written `◌`",
            "`a <- e` in a `do` block: it binds with `←`",
            "`BoundaryMismatch`",
            "`CannotInfer`",
            "`ConstructorOfWrongType` on `refl`",
            "`fold 3 ≡ 9` by `refl` is refused",
            "`fun x => e`, `λ x → e`: write `λ x. e`",
            "`import`, `open import`: write",
            "`n+n` is not in scope: it was read as one name",
            "`n+n` is one name",
            "`p ∙ refl` and `subst P refl u` are not",
            "`p ∙ refl` and `subst P refl u` are not",
            "`postulate`: write `axiom f : A`",
            "`Prop`, `Set`: a universe is `Type 0` or `Type ℓ`",
            "`RewriteNoOccurrence`",
            "`rw e` finds no occurrence",
            "`Scope`",
            "`ScrutineeInCase`",
            "`sorry`, `admit`: write a hole",
            "`trunc : IsSet T` is refused (`NotASignature`), and so is `trunc : (x y : T) (p q : x ≡ y) → p ≡ q` (`NotStrictlyPositive`)",
            "`trunc : IsSet T` is refused (`NotASignature`), and so is `trunc : (x y : T) (p q : x ≡ y) → p ≡ q` (`NotStrictlyPositive`)",
            "`with`, `match`, `case`: a function matches by its clauses",
            "`with`, `match`, `case`: a function matches by its clauses",
            "`zero + n` does not",
            "`zero = n` cannot be solved (`IndexEquationNotSolved`)",
            "`~ i`, `i ∧ j`, `i ∨ j` on dimensions: there are none",
            "`∀` stands only in a cofibration",
            "`∧`, `∨` on propositions: they join cofibrations",
            "`⊤`, `True`: the type with one element is `Unit {0}`",
            "`◌` is no operator's name",
            "a : ℕ\na = sorry\n",
            "a call of the function itself in a case is on no part of a pattern (`NotStructural`)",
            "a conjunction `A × B`",
            "a dimension (`0`, `1` or an interval variable) is expected here",
            "a function is written `λ x. e`",
            "a function type is written with `→`",
            "a match inside a term is written",
            "A match on `refl` at a path: there is none",
            "a numeral takes its meaning from the type expected",
            "a proof script: there is none",
            "a universe is written `Type 0`",
            "aa : ℕ -> ℕ\naa x = x\n",
            "abbrev a : refl\na = zero\n\nabbrev b : ℕ\nb = a\n",
            "abbrev bm : zero ≡ suc zero\nbm = λ i. zero\n",
            "abbrev c : ℕ → ℕ → ℕ\nc zero = λ m. m\nc (suc n) m = n\n",
            "abbrev ci : ℕ\nci = (λ x. x) zero\n",
            "abbrev f : ℕ → ℕ\nf zero = zero\nf (suc n) = f (suc n)\n",
            "abbrev fl : ℕ × ℕ × ℕ → ℕ\nfl t = t.1.0\n",
            "abbrev g : ℕ → ℕ\ng zero = zero\n",
            "abbrev h : {_ : ℕ} → ℕ\nh = zero\n",
            "abbrev hf : ℕ → ℕ\nhf zero = zero\nhf (suc n) = n\n\nabbrev hp : (n : ℕ) → ¬ (hf n ≡ zero) → ℕ\nhp n h =\n    let x : ℕ = hf n in\n    let e : hf n ≡ x = refl in\n    elim x [ zero ↦ absurd (h e) | suc m ↦ m ]\n",
            "abbrev id' {ℓ} : {A : Type ℓ} → A → A\nid' a = a\n\nabbrev k : ℕ\nk = id' (λ (x : ℕ). x) zero\n",
            "abbrev id' {ℓ} : {A : Type ℓ} → A → A\nid' a = a\n\nabbrev k : ℕ\nk = id' (λ x. x) zero\n",
            "abbrev mm : (p : zero ≡ zero) → (i j : 𝕀) → ℕ\nmm p i j = p (i ∧ j)\n",
            "abbrev n1 : Type 0\nn1 = none ≡ none\n",
            "abbrev nn : Type 0\nnn = let x = 3 in ℕ\n",
            "abbrev o : ℕ → ℕ\no n = n+n\n",
            "abbrev ov : (p : zero ≡ suc zero) → (i j : 𝕀) → ℕ\nov p = λ i j. hcom 0 1 zero [ i = 0 ↦ k. p k | j = 0 ↦ _. zero ]\n",
            "abbrev pp : (n : ℕ) → ¬ (n ≡ zero) → ℕ\npp n h = elim n [ zero ↦ λ k. absurd (k refl) | suc m ↦ λ k. m ] h\n",
            "abbrev rn : (n m : ℕ) → n ≡ m → zero ≡ zero\nrn n m p = rw p refl\n",
            "abbrev sl : (p : zero ≡ zero) → (λ i. p i) ≡ (λ i. p i)\nsl p = refl\n",
            "abbrev st {ℓ} : {A : Type ℓ} (a : A) → coe 0 1 (_. A) a ≡ a\nst a = refl\n",
            "abbrev tb : (p : zero ≡ zero) → zero ≡ zero\ntb p = λ i. hcom 0 1 (p i) [ i = 0 ↦ _. suc zero | i = 1 ↦ k. p k ]\n",
            "abbrev use' : {A : Type 0} → (A → ℕ) → ℕ\nuse' f = zero\n\nabbrev fp : ℕ\nfp = use' (λ r. r.0)\n",
            "abbrev w : (n : ℕ) → n ≡ suc n\nw n = sym (refl {a = n})\n",
            "abbrev x◌2 : ℕ\nx◌2 = zero\n",
            "abbrev z : (a b : ℕ) (p : a ≡ b) → p ∙ refl ≡ p\nz a b p = refl\n",
            "abbrev z : (n : ℕ) → zero + n ≡ n\nz n = refl\n",
            "abbrev z : (P : ℕ → Type 0) (u : P zero) → subst P refl u ≡ u\nz P u = refl\n",
            "abbrev z : ℕ\nz = ◌\n",
            "add `from std.Nat use suc`, or add `suc` to a list of names from `std.Nat` that is there",
            "al : ∀ (n : ℕ) → n ≡ n\nal n = refl\n",
            "all the dimensions of the path or square, or none (`ExpectedFunctionType`)",
            "an implicit argument is given by name",
            "an implicit argument is given by name, `f {x = e}`",
            "and `refl` does not fit (`TypeMismatch`)",
            "annotate its binder",
            "another module's names are brought by a line of the file's header",
            "at its ends it must compute to the clauses for the points",
            "BoundaryMismatch: ⋯on the face `i = 0` the case `bk (round i)` gives `1`, where `0` is wanted",
            "BoundaryMismatch: ⋯on the face `i = 0` the case `tw (suc n) i` gives `1`, where `0` is wanted (at type `ℕ`): the result type demands that value there",
            "BoundaryMismatch: ⋯where `i = 0` this tube starts with",
            "BoundaryMismatch:",
            "BoundaryMismatch:",
            "but at a variable `A` it is not `a`",
            "c : ℕ\nc = (zero : ℕ)\n",
            "c1 : Type 0 → Type 0 → Type 0\nc1 A B = A ∧ B\n",
            "CannotInfer:",
            "CannotInfer:",
            "CannotInfer:",
            "Copatterns: there are none",
            "count : ℕ → ℕ\ncount = elim [ zero ↦ zero | suc n ↦ suc (count n) ]\n",
            "d : ℕ → ℕ\nd n with n\n... | zero = zero\n... | suc m = m\n",
            "data Fin : ℕ → Type 0 where\n  fz : {n : ℕ} → Fin (suc n)\n  fs : {n : ℕ} → Fin n → Fin (suc n)\n\nroom : (n : ℕ) → Fin n → ℕ\nroom (suc n) i = n\n",
            "data Glued (A : Type 0) : Type 0 where\n  at : A → Glued A\n  glued : (x y : A) → (i : 𝕀) → Glued A [ i = 0 ↦ at x | i = 1 ↦ at y ]\n\nabbrev rr : (x y : ℕ) → glued x y ≡ glued x y\nrr x y = refl\n",
            "data Ring : Type 0 where\n  here : Ring\n  round : (i : 𝕀) → Ring [ i = 0 ↦ here | i = 1 ↦ here ]\n\nabbrev bk : Ring → ℕ\nbk here = zero\nbk (round i) = suc zero\n",
            "data T : Type 0 where\n  c : T\n  trunc : (x y : T) (p q : x ≡ y) → p ≡ q\n",
            "data T : Type 0 where\n  c : T\n  trunc : IsSet T\n",
            "data Vec (A : Type 0) : ℕ → Type 0 where\n  nil : Vec A zero\n  cons : {n : ℕ} → A → Vec A n → Vec A (suc n)\n\nlen : {A : Type 0} {n : ℕ} → Vec A n → ℕ\nlen v = elim v [ nil ↦ zero | cons a (w → h) ↦ suc h ]\n",
            "data Vec (A : Type 0) : ℕ → Type 0 where\n  nil : Vec A zero\n  cons : {n : ℕ} → A → Vec A n → Vec A (suc n)\n\nvmap : {n : ℕ} {A B : Type 0} → (A → B) → Vec A n → Vec B n\nvmap f nil = nil\nvmap f (cons a v) = cons (f a) (vmap f v)\n",
            "DependsOnUnadmitted",
            "DependsOnUnadmitted: 1 declaration that depends on `a`",
            "e : ℕ → ℕ\ne n = match n with\n",
            "each part is itself a name",
            "Each tube must start at the cap",
            "expected the line's dimension binder, `(i. A)`",
            "ExpectedFunctionType",
            "ExpectedFunctionType:",
            "ExpectedFunctionType:",
            "ExpectedFunctionType:",
            "ExpectedRecord:",
            "fold : ℕ → ℕ\nfold m = elim m [ zero ↦ zero | suc (k → hk) ↦ suc (hk + m) ]\n",
            "fold : ℕ → ℕ\nfold m = let j = m in elim m [ zero ↦ zero | suc (k → hk) ↦ suc (hk + j) ]\n\nnine : fold 3 ≡ 9\nunfolding fold\nnine = refl\n",
            "foo : ℕ\n",
            "For any other recursion, such as `log2 (suc n) = suc (log2 (half (suc n)))`",
            "from std.Nat use ℕ, _+_\n\nabbrev z : Type 0\nz = ℕ\n",
            "from std.Nat use ℕ, zero, ◌+◌, zero-add\n\nabbrev pub z : (P : ℕ → Type 0) (n : ℕ) → P (zero + n) → P n\nz P n t = rw (← zero-add) t\n",
            "from std.Nat use ℕ, zero\n\nabbrev pub s : ℕ\ns = suc zero\n",
            "from std.Path use ◌≡◌\nfrom std.Nat use ℕ, zero\n\nabbrev pub r : zero ≡ zero\nr = refl\n",
            "give it as `id' {A = …}`",
            "grw (bound, le-pred_of_lt h) (le_by_compare _ _ tt)",
            "grw (bound, ← add-one-le h, ← add-one-le h) (le_of_eq (simp (add_assoc, add_left_comm 1 i 1)))",
            "grw (bound, ← h) (le_by_compare _ _ tt)",
            "h : zero ≡ zero\nh = by refl\n",
            "half : ℕ → ℕ\nhalf zero = zero\nhalf (suc zero) = zero\nhalf (suc (suc n)) = suc (half n)\n\nlog2 : ℕ → ℕ\nlog2 zero = zero\nlog2 (suc n) = suc (log2 (half (suc n)))\n",
            "half : ℕ → ℕ\nhalf zero = zero\nhalf (suc zero) = zero\nhalf (suc (suc n)) = suc (half n)\n\npick : ℕ → ℕ → ℕ\npick n zero = half n\npick n (suc k) = zero\n\npz : (n m : ℕ) → half n ≡ zero → pick n m ≡ zero\nunfolding pick\npz n m e = rw e\n",
            "half : ℕ → ℕ\nhalf zero = zero\nhalf (suc zero) = zero\nhalf (suc (suc n)) = suc (half n)\n\nv : (n : ℕ) → half n ≡ zero → half n ≡ zero\nv n e = elim (half n) [ zero ↦ refl | suc k ↦ e ]\n",
            "helps where the message offers it",
            "idd : {A : Type 0} → A → A\nidd x = x\n\nb : ℕ\nb = idd {ℕ} zero\n",
            "ImplicitNotDetermined",
            "ImplicitNotDetermined:",
            "import std.Bool\n\nz : Type 0\nz = Unit\n",
            "in no file under docs/primer/src:\n{snippet}"
            "IndexEquationNotSolved: ⋯cannot solve the index equation `0` = `n`",
            "infixl 6 _⊕_\n",
            "is a bare variable, which every part of the goal fits",
            "is an axiom, `axiom foo : …`",
            "is an error where none is known",
            "is_zero : (n : ℕ) → Option (n ≡ zero)\nis_zero n = elim n [ zero ↦ some refl | suc m ↦ none ]\n",
            "IsProp IsSet ⊥ absurd ¬◌ Dec yes no Discrete ∥◌∥₁ ∣◌∣₁ squash₁ Unit tt Id J Path",
            "it is a constructor of `Prim.Id`",
            "Left out, the case is missing (`MissingCases`)",
            "lf : (A : 𝕀 → Type 0) → A 0 → A 1\nlf A a = coe 0 1 (λ k. A k) a\n",
            "lf : ℕ → ℕ\nlf = fun x => x\n",
            "MissingCases",
            "MissingCases: ⋯write the clause `g (suc ",
            "MissingCases: ⋯write the clause `room zero",
            "no public {law}"
            "no public {name}"
            "no public {set}"
            "no public {set}"
            "not where the λ itself has no function type to meet",
            "NotASignature:",
            "NotExactSplit",
            "NotExactSplit:",
            "NotStrictlyPositive:",
            "NotStructural",
            "NotStructural: ⋯declare argument 2 (`A`) before argument 1 (`n`)",
            "NotStructural:",
            "NotStructural:",
            "NotStructural:",
            "o : Type 0\no = ⊤\n",
            "of a data type that has a parameter is not read in this way (`CannotInfer`)",
            "ok : ℕ\nok = zero\n\np : ℕ × ℕ → ℕ\np t = record {}.0\n",
            "On the left each clause must itself meet the ends that the type states (`BoundaryMismatch` if not)",
            "One that binds the value does not serve",
            "only a constructor can be matched",
            "or a projection the type does not have",
            "places and parts alternate",
            "Prim" => "crates/antt-elab/prelude/Prim.antt".to_string(),
            "Prim",
            "Prim.Axiom" => "crates/antt-elab/prelude/Axiom.antt".to_string(),
            "record P : Type 1 where\n  c : Type 0\n\np : P\np .c = ℕ\n",
            "refl sym ◌∙◌ ap ap₂ subst subst⁻¹ subst₂ subst₃ transport fun_ext Σ_path fst_path ◌≡⟨◌⟩◌ ◌∎ path_j PathP ∙_refl subst_refl",
            "RewriteNoOccurrence:",
            "RewriteNoOccurrence:",
            "rm : (a b : ℕ) → a ≡ b → b ≡ a\nrm a b refl = refl\n",
            "rv : (a b : ℕ) → a ≡ b → b ≡ a\nrv a b p = λ i. p (~ i)\n",
            "S : Set\nS = ℕ\n",
            "ScrutineeInCase:",
            "search order",
            "simp sub-one (le-pred_of_lt h)",
            "Slip.antt:12:31: TypeMismatch: ⋯computed as far as they go, the two types are `Path ℕ (hf n) 0` (expected) and `Path ℕ (hf n) (hf n)` (found)",
            "so it cannot be applied to `h` directly",
            "sq : ℕ → (i j : 𝕀) → ℕ [ i = 0 ↦ zero | i = 1 ↦ zero ]\nsq zero i = λ j. zero\nsq (suc n) i = λ j. zero\n",
            "src/Toy.antt",
            "std.HLevel",
            "std.Path",
            "the arrow is written `←`",
            "The family is a binder `(k. A)`, not a λ",
            "the function below is refused (`NotStructural`): `A` is to be declared before `n`",
            "the interval has no reversal and no connections",
            "the name `x◌2` has the part `2`, which is a numeral",
            "the primer no longer has {recipe}"
            "the primer no longer names {law}"
            "the primer no longer names {name}"
            "the primer no longer names {prelude}"
            "the primer no longer names {set}"
            "the primer no longer names {set}"
            "the primer no longer says that {proved} is proved"
            "the type with one element is `Unit {0}`",
            "there are no copatterns",
            "there is no `with`",
            "there is no `∧`, `∨` or reversal on dimensions",
            "there is no proof script",
            "there is no type ascription",
            "there is no type ascription, so write",
            "to decide it, write: ◌≡◌ {A = ▢}",
            "tubes must agree where their faces overlap",
            "tw : ℕ → zero ≡ zero\ntw zero i = zero\ntw (suc n) i = suc zero\n",
            "TypeMismatch",
            "TypeMismatch: expected type `n ≡ suc n`, but this has type `n ≡ n`",
            "TypeMismatch: ⋯expected type `half n ≡ 0`, but this has type `half n ≡ half n`",
            "TypeMismatch: ⋯expected type `n ≡ 0`, but this has type `n ≡ n`⋯With no motive that type stays as it is in every case",
            "TypeMismatch:",
            "TypeMismatch:",
            "TypeMismatch:",
            "TypeMismatch:",
            "TypeMismatch:",
            "unsolved ?k",
            "voids the whole file",
            "what is not yet written is a hole",
            "whether `t` is a variable or any other term, and also where `G` names `t`",
            "with the argument left out the call is refused",
            "{HEAD}abbrev ht : (p q : zero ≡ zero) → zero ≡ zero\nht p q = λ i. hcom 0 1 (p i) [ i = 0 ↦ _. zero | i = 1 ↦ k. ? ]\n\n\
            "{kind}: {said}"
            "{run}: {kept:#?}"
            "{run}: {kept:#?}"
            "{run}: {kept:#?}"
            "{run}: {text}"
            "{statement} is not proved by {recipe}:\n{example}"
            "Π_prop ×_prop ×₃_prop Σ_prop Σ_prop_path is_prop→PathP hedberg ⊥_prop ¬_prop Unit-prop",
            "◌>>=◌ : ℕ → (ℕ → ℕ) → ℕ\n◌>>=◌ m f = f m\n\nda : ℕ\nda = do\n  a <- zero\n  a\n",
            && said(&holed).contains("`antt check` says which and why"),
            && stopped.contains(" to comparisons (unification)"),
            && stopped.contains("(2000 steps a task")
            && stopped.contains("in the kernel's check of it (")
            && stopped.contains("it was elaborating the text at ")
            (kept.iter()).all(|l| {
            )
            ),
            );
            );
            .any(|l| unmarked(l).starts_with("pub le-add_left : "))
            .args(args)
            .code(),
            .collect();
            .contains("it prints the type too, in a `let`: `let x : A = hcom 0 1 cap [ … ] in x`.")
            .current_dir(&self.dir)
            .env(
            .expect("antt runs")
            .filter(|l| !l.contains(unchanged) && !l.contains(finished))
            .find(|example| example.contains(&format!(" : {statement}\n")))
            .join(format!("antt-primer-{name}-{}", std::process::id()));
            .map_or_else(std::env::temp_dir, PathBuf::from)
            .output()
            .split("\n\n")
            .status
            .unwrap_or_else(|| panic!("no example states {statement}"));
            // (by its name, or for an operator in use: `p ∙ q`, `A ↔ B`)
            // (§3: a declaration begins its line, after its indentation and its marks)
            2,
            ];
            _ => format!(
            assert!(
            assert!(
            assert!(line.len() <= 200, "{} bytes: {line}", line.len());
            common::write(dir.join("src").join(file), source(file)).expect("a file");
            copy.dir.join("src/Names.antt"),
            copy.dir.join("src/Slip.antt"),
            decide.contains(&format!("pub {name} : ")),
            example.trim_end().ends_with(&format!(" = {recipe}")),
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            fenced = !fenced;
            files.iter().any(|file| file.contains(&snippet)),
            format!("from {module} use {listed}\n"),
            format!("{HEAD}abbrev pt : suc zero ≡ suc zero\npt = {body}\n"),
            format!("{HEAD}{text}")
            kept.iter().any(|l| l.contains("Open.antt")),
            kept.iter().filter(|l| l.contains(": library `")).count(),
            let heads = [
            let part = name
            module.contains(&format!("\npub ruleset {set} = ")),
            module.contains(&format!("\npub ruleset {set} = ")),
            module.contains(&format!("\npub {law} : ")),
            None => {}
            None if line.starts_with("```") => open = Some((line == fence, String::new())),
            primer.contains(&format!("`simp {set} t`")),
            primer.contains(&format!("`{law}")),
            primer.contains(&format!("`{name}`")),
            primer.contains(&format!("`{proved}`")),
            primer.contains(&format!("`{recipe}`")),
            primer.contains(&format!("`{set}`")),
            primer.contains(prelude),
            root()
            says.split('⋯').all(|part| said.contains(part)),
            Some((wanted, block)) if line == "```" => found.extend(wanted.then_some(block)),
            Some((wanted, mut block)) => {
            text += &unbroken(&file.replace(".antt", below)).unwrap_or_default();
            text.contains("Done.antt") && text.contains("Base.antt"),
            text.to_string()
            true,
            true,
            true,
            true,
            true,
            }
            }),
         abbrev big : Id N (mul (mul four (mul four four)) (mul four (mul four four))) (mul four (mul four (mul four (mul four (mul four four)))))\nbig = refl\n",
         abbrev mul : N → N → N\nmul z m = z\nmul (s n) m = add m (mul n m)\n\nabbrev four : N\nfour = s (s (s (s z)))\n\n\
        "--check",
        "--no-cache",
        "--step-limit",
        "2000",
        "`Axiom.antt` beside it",
        "abbrev pub b : Type 1\nb = Type 0\n",
        "check",
        "crates/antt-elab/prelude/Prim.antt",
        "data N : Type 0 where\n  z : N\n  s : N → N\n\nabbrev add : N → N → N\nadd z m = m\nadd (s n) m = s (add n m)\n\n\
        "docs/primer-cubes.md",
        "docs/primer-goals.md",
        "docs/primer-language.md",
        "docs/primer-pitfalls.md",
        "docs/primer-tactics.md",
        "docs/primer.md",
        "fmt",
        "from base.Base use b\n\nabbrev pub d : Type 1\nd = b\n",
        "mounts": { "std": root().join("lib"), "native": root().join("lib/native") },
        "name": "toy",
        "native-extensions": ["nat"],
        "no public le_by_compare of that type"
        "quoted:\n{quoted}\nprinted:\n{printed}"
        "src/Cubes.antt",
        "src/Holes.antt",
        "src/Slip.antt",
        "src/Snippets.antt",
        "src/Toy.antt",
        "the first screen has {} characters",
        "the primer no longer shows this filter"
        "two/antt-project.json",
        "two/app/src/Done.antt",
        "two/base/src/Base.antt",
        "with the cap at `k = r` and the EARLIER tubes that meet `φ`; not the later tubes"
        "{cubes}"
        "{cubes}"
        "{cubes}"
        "{cubes}"
        "{cubes}"
        "{cubes}"
        "{cubes}"
        "{info}"
        "{stopped}"
        "{stuck}"
        "{}",
        "{}",
        "{}",
        "{}{}",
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
        ("(i : ℕ) → i ≤ 3 → i ≢ 3 → i + 1 ≤ 3", "search order"),
        ("(i n : ℕ) → i < n → 0 < n - i", "simp sub-pos_iff_lt h"),
        ("(i n : ℕ) → i < n → i + 1 ≤ n", "search order"),
        ("(i n : ℕ) → i < n → n - (i + 1) < n - i", "search order"),
        ("Prim.Axiom", "Lem Ac lem ac"),
        ("src/Cubes.antt", " admitted, 0 rejected, 0 with holes"),
        ("src/Snippets.antt", " admitted, 0 rejected, 0 with holes"),
        ("std.Circle", "S¹"),
        ("std.HProp", "IsProp-prop"),
        ("std.HubSpoke", "hub_spoke→set set_hub set_spoke prop_spoke"),
        ("std.Logic", "∥∥₁_prop ∨₁_prop ∥∥₁_elim ∥∥₁_map ◌∨₁◌ ◌↔◌"),
        ("std.Logic.Iff", "rfl"),
        ("std.Logic.Or", "inl inr"),
        ("std.Nat", "◌+◌ zero-add suc-le-suc_iff"),
        ("std.Quot", "Quot mk sound Quot-set lift ind"),
        ("std.WellFounded", "fix"),
        (marks.iter()).fold(l, |l: &str, mark| l.strip_prefix(mark).unwrap_or(l))
        )
        )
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
        .canonicalize()
        .collect();
        .expect("a file");
        .expect("a file");
        .expect("the quoted block");
        .expect("workspace root")
        .find(|block| block.starts_with("src/Holes.antt:19:49: goal"))
        .join("../..")
        .split(|c: char| c.is_whitespace() || "`(){},;:.".contains(c))
        // (`⋯` stands where a long error has something between two parts: the declaration's name, what to do, a line's end)
        // (a `use` line that lists a name which cannot be named from here is a scope error)
        // (§3: a module is a file under its library's `src`; §4.8 names the prelude's two)
        // (§3: or a private module below it, whose names it passes on)
        // docs/primer-cubes.md
        // §1: what an author may bring from Lean, Agda or Rocq
        antt_elab::fmt::format_among(&text, stack, &Default::default(), &[], usize::MAX / 2)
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
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(formatted.status.success(), "{}", said(&formatted));
        assert!(out.status.success(), "{snippet}\n{}", said(&out));
        assert!(primer.contains(&format!("`native.{module}`")));
        assert!(primer.contains(kind), "the primer no longer says: {kind}");
        assert!(said(&out).contains(counts), "{file}: {}", said(&out));
        assert_eq!(
        assert_eq!(imported.status.code(), Some(0), "{}", said(&imported));
        assert_eq!(out.status.code(), Some(0), "{}", said(&out));
        assert_eq!(out.status.code(), Some(1), "{kind}: {}", said(&out));
        assert_eq!(text.contains("boundary i = 0 ↦"), shows, "{body}: {text}");
        block("h2").contains("    given j = 0\n    boundary k = 0 ↦ 0 | i = 0 ↦ p k\n"),
        block("h3").ends_with("    given j = 0\n    boundary k = 0 ↦ 0\n"),
        block("t1").contains("    boundary j = 0 ↦ 0 | j = 1 ↦ 0\n"),
        bridge.contains("\npub le_by_compare : (m n : ℕ) → IsLe (compare m n) → m ≤ n\n"),
        Command::new(common::antt_program())
        common::write(
        common::write(
        common::write(copy.dir.join("src/Slip.antt"), text).expect("a file");
        common::write(dir.join("antt-project.json"), project.to_string()).expect("a file");
        common::write(path, text).expect("a file");
        common::write(scratch.dir.join("src/Native.antt"), &snippet).expect("a file");
        copy.antt(&["check", "--allow-holes", "src/Holes.antt"])
        copy.antt(&["check", "src/Holes.antt"]).status.code(),
        copy.dir.join("src/Slip.antt"),
        copy.dir.join("src/Slip.antt"),
        copy.dir.join("src/Slip.antt"),
        cubes.contains("    boundary i = 0 ↦ p j | i = 1 ↦ p j | j = 0 ↦ 0 | j = 1 ↦ 0\n"),
        cubes.contains("    given i = 1\n    boundary k = 0 ↦ 0\n  ⊢ ℕ\n"),
        cubes.contains("(λ i. hcom 0 1 (p i) [ i = 0 ↦ x. 0 | i = 1 ↦ j. q j ])"),
        cubes.contains("0 declaration(s) admitted, 0 rejected, 7 with holes"),
        cubes[from..from + to].to_string()
        first_screen.chars().count()
        first_screen.chars().count() <= 3000,
        for below in ["/Base.antt", "/Defs.antt"] {
        for file in ["Toy.antt", "Holes.antt", "Snippets.antt", "Cubes.antt"] {
        for name in names.split(' ') {
        format!(
        format!("{HEAD}abbrev st : (a : ℕ) → zero + a ≡ a\nst a = ?\n"),
        if line.starts_with("```") {
        info.contains("`IsUnit`") && info.contains("defined at: ") && info.contains("Toy.antt:"),
        let _ = std::fs::remove_dir_all(&dir);
        let _ = std::fs::remove_dir_all(&self.dir);
        let dir = option_env!("CARGO_TARGET_TMPDIR")
        let example = module
        let file = match module {
        let formatted = scratch.antt(&["fmt", "--check", "src/Native.antt"]);
        let from = (cubes.find(&format!("goal ? in `{name}`"))).expect("the goal");
        let imported = copy.antt(&["check", "src/Names.antt"]);
        let kept: Vec<&str> = (text.lines())
        let listed = names.replace(' ', ", ");
        let marks = ["unfoldable ", "abbrev "];
        let mut text = unbroken(&file).expect("the module's file");
        let out = copy.antt(&["check", "--allow-holes", "src/Slip.antt"]);
        let out = copy.antt(&["check", file]);
        let out = scratch.antt(&["check", "src/Native.antt"]);
        let path = copy.dir.join(path);
        let project = serde_json::json!({ "name": "toy", "mounts": { "std": std } });
        let proved = statement.rsplit(" → ").next().expect("a statement");
        let said = said(&out);
        let std = root().join("lib");
        let text = if own_imports {
        let text = said(&copy.antt(&["check", "--allow-holes", "src/Slip.antt"]));
        let text = said(&copy.antt(&["check", "two"]));
        let to = cubes[from..].find("  ⊢ ").expect("its type");
        match open.take() {
        nat.lines()
        primer
        primer().contains(&format!("grep -v -e '{unchanged}' -e '{finished}'")),
        printed.contains(&quoted),
        r#"{"name": "app", "src": "app/src", "mounts": {"base": "base"}}"#,
        said(&at_home)
        said(&at_home).contains("Path A (◌⊓◌ u a) a"),
        said(&copy.antt(&["check", "--allow-holes", "src/Slip.antt"])).replace("std.Nat.", "");
        said(&holed)
        said(&holed).contains("no admitted definition named")
        said(&out)
        said(&out).contains("waits for this hole: "),
        Scratch { dir }
        serde_json::from_str(&std::fs::read_to_string(path).expect("a project file")).expect("JSON")
        Some(0)
        Some(1)
        source("Cubes.antt"),
        source("Holes.antt"),
        source("Snippets.antt"),
        source("Toy.antt"),
        std::fs::create_dir_all(dir.join("src")).expect("directories");
        std::fs::create_dir_all(path.parent().expect("a directory")).expect("directories");
        stopped.contains(": ResourceLimit: ")
        String::from_utf8_lossy(&out.stderr)
        String::from_utf8_lossy(&out.stdout),
        stuck.contains("⊢ 0 + a ≡ a  (`0 + a` computes no further: `◌+◌` matches on `a`)"),
        }
        }
        }
        }
        }
        } else if !fenced {
        } else {
        };
        };
    )
    )
    )
    )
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
    .concat()
    .expect("a file");
    .expect("a file");
    .expect("a file");
    .map(read)
    // (a signature begins its line, after its marks, of which `pub` is the last, and the port has a dash for some of Lean's
    // (an earlier tube that meets the face is shown, a later one is not)
    // (file by file: a check of the directory would go through all that it mounts)
    // (the primer cut where no name goes on: at spaces, backticks, brackets and punctuation)
    // (what the primer calls it; the text after the imports, or the whole text; what antt must say)
    // (§8 gives Toy.antt's count)
    // a function stuck on a variable stays a call
    // a hole right under a path's λ shows the ends, one further in does not
    // a refusal at the step limit says which text was being elaborated and where the steps went
    // docs/primer-cubes.md: what holes show; how `hcom` prints
    // Holes.antt is unfinished: fine under the flag, not at the finishing line
    // line 10 of Holes.antt is `unit_right₁`'s signature, `… : {u : A} → IsUnit ◌⊓◌ u → …`: asked where `IsUnit` begins
    // names what that example proves. (The module is checked with its library: `project_gate.rs`.)
    // the block being read, and whether it opened with `fence`
    // the first run elaborates everything, the second takes what is finished from the cache
    // the project file as shipped differs from a copy's only in how it reaches the library
    // underscores)
    // what only a hole's filling can decide waits for the hole
    // §6.3 and §6.4, arithmetic.
    // §6.3's recipes. The two sets are public. Each line that the primer quotes is the body of an example in the module, and the primer
    [
    ]
    ] {
    ] {
    ] {
    ] {
    ] {
    ]));
    ]);
    ];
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
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(!block("t2").contains("boundary"), "{cubes}");
    assert!(!snippets.is_empty());
    assert!(before.contains("unit_right₁ : "), "{line}");
    assert!(module.contains("(x y : ℕ) → x < 10 → y < 10 → x + y < 19\n"));
    assert!(primer().contains("`src/Toy.antt` (28 declarations, all admitted)"));
    assert!(primer.contains(
    assert!(primer.contains("`le_by_compare 9 64 tt : 9 ≤ 64` (`native.Bridge`)"));
    assert!(primer.contains("`Nat.Find` is `port/collections/src/Nat/Find.antt`"));
    assert!(primer.contains("`native.Numerals`"));
    assert!(primer.contains("In `p ∙ ?x ∙ ?y` nothing fixes the point"));
    assert!(primer.contains("In `λ i. (?, b)`: none."));
    assert!(primer.contains("In `λ i. (a, λ j. ?)`: the faces of `j` only"));
    assert!(primer.contains("Lean's `length_drop` is `length-drop`"));
    assert!(primer.contains("which text was being elaborated, where the steps went"));
    assert!(root().join("port/collections/src/Nat/Find.antt").is_file());
    assert!(snippets.len() >= 9, "{}", snippets.len());
    assert_eq!(
    assert_eq!(
    assert_eq!(at_home.status.code(), Some(0), "{}", said(&at_home));
    assert_eq!(formatted.status.code(), Some(0), "{}", said(&formatted));
    assert_eq!(its_type.status.code(), Some(0), "{}", said(&its_type));
    assert_eq!(out.status.code(), Some(0), "{}", said(&out));
    assert_eq!(shipped, copied);
    assert_eq!(shipped["mounts"]["std"], "../../lib");
    common::write(
    common::write(
    common::write(
    common::write(copy.dir.join("src/Slip.antt"), between).expect("a file");
    common::write(scratch.dir.join("antt-project.json"), project.to_string()).expect("a file");
    const HEAD: &str = "from std.Path use ◌≡◌, refl, sym, ◌∙◌, ap, subst\n\
    dir: PathBuf,
    fn antt(&self, args: &[&str]) -> Output {
    fn drop(&mut self) {
    fn new(name: &str) -> Scratch {
    for (body, shows) in [("λ i. ?", true), ("λ i. suc ?", false)] {
    for (file, counts) in [
    for (kind, own_imports, text, says) in [
    for (module, names) in [
    for (statement, recipe) in [
    for law in ["add-one", "sub-one"] {
    for line in primer().lines() {
    for line in primer().lines() {
    for module in ["Nat", "Laws"] {
    for name in ["dec_le", "dec_lt", "ℕ_discrete"] {
    for prelude in [
    for run in ["first", "second"] {
    for set in ["bound", "order"] {
    for set in ["toward_suc", "toward_numerals", "unary_clauses"] {
    for snippet in snippets {
    for snippet in snippets {
    format!(
    found
    let (unchanged, finished) = ("admitted (unchanged", " 0 rejected, 0 with holes");
    let at_home = copy.antt(&["nf", "src/Toy.antt", "IsUnit"]);
    let before = line.split_once("IsUnit ").expect("it names IsUnit").0;
    let between = format!("{HEAD}abbrev m : (a b : ℕ) → a ≡ b → a ≡ b\nm a b p = p ∙ ?x ∙ ?y\n");
    let block = |name: &str| {
    let bridge = unbroken("lib/native/src/Bridge.antt").expect("the module");
    let copied = json(Scratch::new("project").dir.join("antt-project.json"));
    let copy = Scratch::new("checks");
    let copy = Scratch::new("filter");
    let copy = Scratch::new("goal");
    let copy = Scratch::new("info");
    let copy = Scratch::new("names");
    let copy = Scratch::new("slips");
    let cubes =
    let decide = unbroken("lib/native/src/Decide.antt").expect("the module");
    let files = [
    let first_screen = main.split("\n## 1. ").next().expect("a head");
    let formatted = copy.antt(&[
    let holed = copy.antt(&["nf", "src/Holes.antt", "unit_right₁"]);
    let holes = source("Holes.antt");
    let info = said(&copy.antt(&["info", &place]));
    let its_type = copy.antt(&["type", "src/Toy.antt", "IsUnit"]);
    let json = |path: PathBuf| -> serde_json::Value {
    let laid_out = antt_terms::with_large_stack(move |stack| {
    let line = holes.lines().nth(9).expect("ten lines");
    let main = std::fs::read_to_string(root().join("docs/primer.md")).expect("the primer");
    let mentioned: Vec<&str> = primer
    let module = unbroken("lib/native/src/Numerals.antt").expect("the module");
    let mut fenced = false;
    let mut found = Vec::new();
    let mut open: Option<(bool, String)> = None;
    let mut shipped = json(root().join("docs/primer/antt-project.json"));
    let nat = unbroken("lib/src/Nat.antt").expect("std.Nat");
    let out = copy.antt(&["check", "--allow-holes", "src/Slip.antt"]);
    let place = format!("src/Holes.antt:10:{}", before.chars().count() + 1);
    let primer = primer();
    let primer = primer();
    let primer = primer();
    let primer = primer();
    let printed = said(&copy.antt(&["check", "--allow-holes", "src/Holes.antt"]));
    let project = serde_json::json!({
    let quoted = (blocks("```").into_iter())
    let read = |file: &str| std::fs::read_to_string(root().join(file)).expect(file);
    let scratch = Scratch::new("native");
    let snippets = blocks("```antt native");
    let snippets = blocks("```antt");
    let stopped = said(&copy.antt(&[
    let stuck = said(&copy.antt(&["check", "--allow-holes", "src/Slip.antt"]));
    let text = std::fs::read_to_string(root().join(file)).ok()?;
    let unmarked = |l| {
    let write = |path: &str, text: &str| {
    Path::new(env!("CARGO_MANIFEST_DIR"))
    shipped["mounts"] = copied["mounts"].clone();
    Some(laid_out.expect("it parses"))
    std::fs::read_to_string(root().join("docs/primer/src").join(name)).expect("a primer source")
    write(
    write(
    write(
    write("two/app/src/Open.antt", "abbrev o : Type 1\no = ?\n");
    write("two/base/antt-project.json", r#"{"name": "base"}"#);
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
    });
    });
    };
    };
    };
    };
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
//! `docs/primer.md`, with the pages `docs/primer-*.md` that hold its fine print, is true of this antt: its snippets stand in files
//! is a change to make in the primer too.
//! it mentions are declared where it says. A change to the language or to a message that fails here
//! that antt admits, the output it quotes is what antt prints, the slips it warns of get the errors it names, and the library names
/// `native_library_gate` (`fixture_gate.rs`) has antt check the module.
/// A copy of `docs/primer` that a test may write to. The copies share one cache, this run's own.
/// An agent searches the primer and sees one line at a time, so its first screen is short and no line of prose is long.
/// The fenced blocks of the primer that open with `fence`, without the fences.
/// The primer, and the pages that it points to for the fine print. A sentence may stand on any of them.
/// The text of a library's file with its long lines unbroken, for the tests that look for a declaration by its line.
/// §2's filter for a check of a directory, on a small project of two libraries.
/// §4.10 names laws and sets of `lib/native`. That library is not in these tests' scratch projects, so this reads the module's text;
fn blocks(fence: &str) -> Vec<String> {
fn each_slip_gets_the_error_the_primer_names() {
fn every_antt_snippet_stands_in_a_checked_file() {
fn every_native_snippet_is_a_file_that_checks() {
fn info_type_and_nf_answer_as_the_primer_says() {
fn primer() -> String {
fn root() -> PathBuf {
fn said(out: &Output) -> String {
fn source(name: &str) -> String {
fn the_directory_filter_keeps_what_is_unfinished_and_the_library_lines() {
fn the_files_and_the_spelling_that_the_primer_gives_are_there() {
fn the_goal_block_quoted_is_what_antt_prints() {
fn the_names_of_lib_native_that_the_primer_mentions_are_public_there() {
fn the_names_the_primer_mentions_are_declared_where_it_says() {
fn the_primer_is_made_to_be_searched() {
fn the_project_the_primer_ships_is_the_copy_s_and_checks() {
fn unbroken(file: &str) -> Option<String> {
impl Drop for Scratch {
impl Scratch {
mod common;
struct Scratch {
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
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
