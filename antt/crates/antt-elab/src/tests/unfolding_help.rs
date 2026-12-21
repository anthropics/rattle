
















































































































































                        .to_string(),
                        .to_string(),
                        .to_string(),
                        .to_string(),
                        .to_string(),
                        .to_string(),
                    "from G.Base use ℕ, zero, suc\nunfoldable function : ℕ\nfunction = suc (suc zero)\n"
                    "from G.Base use ℕ, zero, suc\nunfoldable pub function : ℕ\nfunction = suc (suc zero)\nabbrev mid : ℕ\nmid = function\nabbrev pub through : ℕ\nthrough = mid\n"
                    "from G.Base use ℕ, zero, suc\nunfoldable pub function : ℕ\nfunction = suc zero\n"
                    "from G.Base use ℕ\nfrom G.Private use function\nabbrev pub through : ℕ\nthrough = function\n"
                    "from G.Base use ℕ\nfrom G.Public use function\nabbrev pub by : ℕ\nby = function\n"
                    "from G.Base use ℕ\nfrom L.A use function\nabbrev pub also : ℕ\nalso = function\n"
                    "from «package».Base use ℕ\nfrom «package».«open» use function\nabbrev pub through : ℕ\nthrough = function\n",
                    "G.Private",
                    "G.Private.Kid",
                    "G.Public",
                    "G.Via",
                    "L",
                    "L",
                    "L.A",
                    "L.W",
                    "M",
                    "M",
                    "M",
                    "M",
                    "M",
                    "pub mod Base\nmod A\nmod B\npub mod C\nunfoldable pub from L.A use fa\nunfoldable pub from L.B use fb\n",
                    "pub mod Base\nmod B\npub mod C\nfrom L.Base use ℕ, zero, suc\nunfoldable pub from L.B use fb\nunfoldable pub fa : ℕ\nfa = suc zero\n",
                    "{PRIVATE}. But `L` passes the definition on, and a `use` line can bring it in from there"
                    "{PRIVATE}. But `L` passes the definition on, and a `use` line can bring it in from there"
                    "{words}"
                    "{}. But `L` passes the definition on, and a `use` line can bring it in from there",
                    "{}{KNOWS_OF_NONE}",
                    "{}{KNOWS_OF_NONE}",
                    &mut MemoryModules(modules),
                    &mut MemoryModules(modules),
                    &mut MemoryModules(modules),
                    &mut MemoryModules(two_functions()),
                    &mut MemoryModules(two_functions()),
                    &text,
                    &text,
                    &text,
                    &text,
                    &text,
                    .expect(&words);
                    .split_once(&format!("{COMPUTED}begins `"))
                    CheckOptions::on(stack),
                    CheckOptions::on(stack),
                    CheckOptions::on(stack),
                    CheckOptions::on(stack),
                    CheckOptions::on(stack),
                    data P : ℕ → Type 0 where\n\ndata Q : ℕ → Type 0 where\n\n\
                    PRIVATE.replace("L.B", "L.A").replace("mod B", "mod A")
                    PRIVATE.replace("L.B.function", "L.B.fa")
                    PRIVATE.replace("L.B.function", "L.B.fb")
                    quoted.ends_with(" …") && quoted.len() <= 160 + " …".len(),
                    take : {n : ℕ} → P (after n zero) → Q n → ℕ\ntake a b = zero\n\nnone : ℕ → ℕ\nnone n = zero\n\nabbrev Far : ℕ → Type 0\nFar k = P (after k (none k))\n\n";
                !words.contains(COMPUTED) && !plain.contains(COMPUTED),
                "from L.A use ℕ, zero, Two\npair : Two\npair = (zero , zero)\n",
                "from L.Base use ℕ, zero, suc, Two, two\nuse L.A as X\n{uses}\n{block}{pad}t : Two X.function through\n{line}{pad}t = two (suc zero) (suc (suc zero))\n"
                "from L.Base use ℕ, zero, suc, Two, two\n{header}from L.C use through\n{more}\nmod _ (L : ℕ) (Q : ℕ) where\n  t : Two (suc zero) through\n{line}  t = two (suc zero) (suc (suc zero))\n"
                "from L.Base use ℕ, zero, suc, Two, two\n{more}{uses}\n{block}{pad}t : Two X.function {other}\n{line}{pad}t = two (suc zero) (suc (suc zero))\n"
                "from L.Base use ℕ, zero, suc, Two, two\n{uses}\nt : ℕ → Two {one} zero\n{line}t = λ {binder}. two (suc zero) zero\n"
                "from package.L.Base use ℕ, zero, suc, Two, two\nuse package.L.A as X\nfrom package.L.C use through\n{uses}\n{block}{pad}t : Two X.function through\n{line}{pad}t = two (suc zero) (suc (suc zero))\n"
                "from «package».Base use ℕ\nfrom «package».open use function\nabbrev pub through : ℕ\nthrough = function\n",
                "from «package».C use through\n",
                "from «package».«open».Kid use through\n",
                "L.P.M",
                "lib.App",
                "M",
                "M",
                "M",
                "M",
                "M",
                "M",
                "M",
                "M",
                "M",
                "M",
                "name it on an `unfolding` line of its own under this declaration's signature, by whatever name this file has for it"
                "No line is given: antt knows no name that this declaration's `unfolding` line may write for `L.B.function`. With `use L.B as X` added to the file's header, the line under this declaration's signature could read `unfolding A.function X.function`. antt has not tried that: it needs `L.B.function` to be `pub`, in a module that this file can name. (A `use` line that cannot be written stops the check of the whole file: if in doubt, add one at a time.) The other added names are given as this file can write them there."
                "package.C",
                "package.open",
                "package.open",
                "pub mod Base\nmod «open»\npub mod C\n",
                "pub mod Base\npub mod A\nmod B\npub mod C\npub mod D\n{facade} from L.B use function\n"
                "pub mod Base\npub mod «open»\npub mod C\n",
                "pub mod Kid\nfrom «package».Base use ℕ, zero, suc\nunfoldable function : ℕ\nfunction = suc (suc zero)\n",
                "{PRIVATE}. But `L.D` passes the definition on as `other`, and a `use` line can bring it in from there"
                "{what}: {:?} {:?}",
                "{what}: {name}: {:?}",
                "{words}"
                && !(d.notes.iter()).any(|(_, n)| n.contains("added to the file's header")),
                && n.contains("These suffice; fewer may do. Each added name stands on that line as this file can write it there.")),
                &HelpOutcome::Admitted,
                &mut MemoryModules(files),
                &mut MemoryModules(map),
                &mut MemoryModules(modules()),
                &mut MemoryModules(modules),
                &mut MemoryModules(modules),
                &mut MemoryModules(modules),
                &mut MemoryModules(modules),
                &mut MemoryModules(modules),
                &mut MemoryModules(modules),
                &mut MemoryModules(modules),
                &mut MemoryModules(two_functions()),
                &mut MemoryModules(two_functions()),
                &text,
                &text,
                &text,
                &text,
                &text,
                &text,
                &text,
                &text,
                &text,
                &text,
                &text,
                (
                (
                (
                (
                (
                (
                (
                (
                ("G.Base", two_functions()["L.Base"].clone()),
                ("L", "pub mod A\npub mod W\n".to_string()),
                ("L.A", FA),
                ("L.B", FB),
                ("L.B", FB),
                ("L.C", C),
                ("L.C", C),
                (asked(d), sealed(d)),
                (vec!["double".into()], Some("double".into()))
                )
                )
                )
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
                );
                )]
                ..CheckOptions::on(stack)
                .contains("That run had the line `unfolding double` under its signature.")),
                .decls
                .expect("each root is a library");
                .expect("its row");
                .expect("reported");
                .find(|d| d.name == "t")
                .find(|m| m.name == "M")
                .into_iter()
                .into_iter()
                .modules
                .to_string(),
                .to_string(),
                // (a plain library beside the plug-in's)
                // (the path as the sentences state it: so it is read back)
                ["cap", "faces"].map(|name| decl(&c, name).errors[0].clone())
                ["G.Base", "G.Private", "G.Private.Kid", "G.Public", "G.Via"],
                assert!(
                assert!(!words.contains(COMPUTED), "{words}");
                assert!(clause.starts_with(text), "{words}");
                assert!(plain.contains(&format!("{COMPUTED}begins `")), "{plain}");
                assert!(plain.contains(&format!("{COMPUTED}begins `")), "{plain}");
                assert!(words.contains(&format!("{COMPUTED}is `{text}`")), "{words}");
                built: None,
                c.globals.body_hash(d).expect(n),
                c.globals.iface_hash(d).expect(n),
                cache: Some(crate::session::Cache { dir, threads: 0 }),
                cap : (i : 𝕀) → N\ncap i = hcom 0 1 (s (s (s (s z)))) [ i = 0 ↦ j. dbl (s (s z)) ]\n\n\
                check_with(
                check_with(
                check_with(
                check_with(
                check_with(
                CheckOptions::on(stack),
                CheckOptions::on(stack),
                CheckOptions::on(stack),
                CheckOptions::on(stack),
                CheckOptions::on(stack),
                CheckOptions::on(stack),
                CheckOptions::on(stack),
                CheckOptions::on(stack),
                CheckOptions::on(stack),
                CheckOptions::on(stack),
                CheckOptions::on(stack),
                CheckOptions::on(stack),
                crate::session::THE_HELP_TAKES_NO_WHOLE_PATH.set(true);
                crate::session::THE_HELP_TAKES_NO_WHOLE_PATH.set(true);
                decl(&c, name).errors
                decl(&c, name).status,
                EK::TypeMismatch,
                EK::TypeMismatch,
                EK::TypeMismatch,
                EK::TypeMismatch,
                faces : (i k : 𝕀) → [ i = 0 ∨ k = 0 ] → N\nfaces i k = [ i = 0 ↦ s (s z) | k = 0 ↦ dbl (s z) ]\n";
                format!(
                format!(
                format!(
                format!(
                help(decl(&c, "t")),
                help(decl(&c, "u"))
                identity: String::new(),
                keeps_its_imports: false,
                let (_, clause) = words
                let c = check_file_with(text, CheckOptions::under(limits));
                let limits = antt_terms::store::Limits::on(stack).with_max_steps(steps);
                let quoted = clause.split('`').next().expect("a part");
                name,
                None,
                None,
                public,
                return Err(format!("no module `{name}`"));
                session_wanted: false,
                Some(
                Some("unfolding X.function function")
                Some(definition.rsplit('.').next().unwrap().to_string())
                Status::Admitted,
                std::sync::Arc::new(Gives) as std::sync::Arc<dyn Plugin>
                syntax: Vec::new(),
                vec![format!(
                WhyNot::not_passed_on("package.open", "package", "open"),
                WhyNot::private("package", "open", Some("package.in"), false),
               mod X where\n  unfoldable pub one : ℕ\n  one = zero\n\n  unfoldable pub two : ℕ\n  two = zero\n\n\
               pub from X use one\nunfoldable pub from X use two as other\n\npub shut : ℕ\nshut = zero\n";
             Long = Wide big-number-one-hundred big-number-one-hundred big-number-one-hundred big-number-one-hundred big-number-one-hundred big-number-one-hundred big-number-one-hundred big-number-one-hundred\n\nx : Long\nx = refl\n",
             r true = (lit tt , lit tt)\nr false = (lit tt , lit tt)\n",
            !d.errors[0].words().contains("does not unfold here"),
            "",
            "",
            "",
            "",
            "",
            "(i : 𝕀) → [ i = 0 ] → P zero → Q flag' → ℕ",
            "(i : 𝕀) → P zero → Q flag' → ℕ",
            "(n : ℕ) × Eq ℕ n (suc zero) × Eq ℕ n zero × Bool",
            "(true , rfl , rfl , zero)",
            "(zero , (true , zero) , false)",
            "(zero , true , zero)",
            ". But `L.P` passes the definition on, and a `use` line can bring it in from there"
            "`X.function` cannot be named here: it is private to `L.B` and the modules below it"
            "a = zero ; b = true ; c = zero",
            "a = zero ; b = zero ; c = zero",
            "a = zero ; first = lit tt ; b = zero",
            "A `use` line that brings the definition itself in from its own module gives it one"
            "a `where` function of `c`",
            "a `where` function of `g`",
            "a giver of modules, of antt's tests".into()
            "a qualifier",
            "a type",
            "A.B",
            "A.B",
            "A.B",
            "A.B",
            "A.B.z",
            "A.function",
            "abbrev Cm : 𝕀 → Type 0\nCm j = hcom 0 1 ℕ [ j = 0 ↦ z. ℕ ]\n\ncv : (j : 𝕀) → Cm j\ncv j = ([ j = 0 ↦ zero ], zero)\n\nabbrev capv : 𝕀 → ℕ\ncapv j = cap (cv j)\n\ncp : (j : 𝕀) → capv j ≡ zero\ncp j = refl\n",
            "abbrev Pth : (A : Type 0) → A → A → Type 0\nPth A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\nabbrev Fib : (A B : Type 0) (f : A → B) (b : B) → Type 0\nFib A B f b = (a : A) × Pth B (f a) b\n\nabbrev Contr : (C : Type 0) → Type 0\nContr C = (c : C) × ((x : C) → Pth C x c)\n\nabbrev Eqv : (A B : Type 0) → Type 0\nEqv A B = (f : A → B) × ((b : B) → Contr (Fib A B f b))\n\nvvv : (A B : Type 0) (e : Eqv A B) (i : 𝕀) (a : A) → V i A B e\nvvv A B e i a = vin i a (e.0 a)\n\nabbrev vw : (A B : Type 0) (e : Eqv A B) (i : 𝕀) (a : A) → B\nvw A B e i a = vproj i (vvv A B e i a) e\n\nvp : (A B : Type 0) (e : Eqv A B) (i : 𝕀) (a : A) → vw A B e i a ≡ e.0 a\nvp A B e i a = refl\n",
            "B.function",
            "B.function",
            "Bool × (ℕ × Bool) × ℕ",
            "Bool × ℕ × Bool",
            "BoundaryMismatch",
            "c = zero ; b = true ; a = false",
            "cap",
            "computed as far as they go",
            "cp",
            "cv",
            "data Bx (A : Type 0) : Type 0 where\n  mk : A → Bx A\n\nsb : Bx ℕ\nsb = mk zero\n\nabbrev mv : Bx ℕ\nmv = coe 0 1 (i. Bx ((refl {a = ℕ}) i)) sb\n\ntc : mv ≡ mk zero\ntc = refl\n",
            "data Ix (A : Type 0) : ℕ → Type 0 where\n  mkI : Ix A zero\n\nsv : Ix ℕ zero\nsv = mkI\n\nabbrev mvI : Ix ℕ zero\nmvI = coe 0 1 (i. Ix ((refl {a = ℕ}) i) zero) sv\n\nabbrev mvJ : Ix ℕ zero\nmvJ = coe 0 1 (i. Ix ((refl {a = ℕ}) i) zero) mkI\n\ntj : mvI ≡ mvJ\ntj = refl\n",
            "data Wide : (a b c d e f g h : ℕ) → Type 0 where\n\nabbrev Long : Type 0\n\
            "double",
            "double",
            "expected type `Alias n`",
            "expected type `Fam n`",
            "expected type `Leaf`",
            "expected type `Long`",
            "fa",
            "faces",
            "fb",
            "first = lit tt ; second = zero",
            "first = lit tt ; third = lit tt",
            "from A use ℕ, f\n\naxiom pub P : ℕ → Type 0\n\nabbrev pub G : Type 0\nG = P f → P f\n";
            "from A.B use F, T\nfrom A.Sub use Qz, y\n",
            "from A.B use F, T\nfrom A.Sub use Qz, y\n",
            "from A.B use F, T\nfrom A.Sub use Qz, y\n",
            "from G.Base use ℕ, zero, suc, Two, two\n{uses}\nt : Two {one} through\n{line}t = two (suc zero) (suc (suc zero))\n"
            "from L use function\n",
            "from L.A use function as fa\nfrom L.B use function as fb\n",
            "from L.A use function\n",
            "from L.A use function\nuse L.B\n",
            "from L.A use ℕ, zero, flag, Pick as Choose\npair : Choose flag\nunfolding Choose\npair = (zero , zero)\n",
            "from L.A use ℕ, zero, ◌≡◌, shut, ajar, far\nt : (n : ℕ) → n ≡ zero → {goal}\nt n e = {call}\n"
            "from L.B use other\n",
            "from L.B use other\nfrom L.C use through\n",
            "from L.B.Kid use through\n",
            "from L.Base use ℕ, zero, suc, Two, two\nfrom L.C use also, through\n{more}\nt : Two (suc zero) through\n{t}t = two (suc zero) (suc (suc zero))\n\nu : Two also (suc (suc zero))\n{u}u = two (suc zero) (suc (suc zero))\n"
            "from L.Base use ℕ, zero, suc, Two, two\nfrom L.C use through, by-a\n{more}\nt : Two (suc zero) through\n{t}t = two (suc zero) (suc (suc zero))\n\nu : Two by-a (suc (suc zero))\n{u}u = two (suc zero) (suc (suc zero))\n\nv : Two (suc zero) through\n{v}v = two (suc zero) (suc (suc zero))\n"
            "from L.Base use ℕ, zero, suc, Two, two\nfrom L.C use through\n\nt : Two (suc zero) through\n{line}t = two (suc zero) (suc (suc zero))\n"
            "from L.Base use ℕ, zero, suc, Two, two\nfrom L.R.C use through\n{more}\nt : Two (suc zero) through\n{line}t = two (suc zero) (suc (suc zero))\n"
            "from L.Base use ℕ, zero, suc, Two, two\nuse L.B as Q\nfrom L.C use through\n{more}\nmod _ (L : ℕ) (Q : ℕ) where\n  t : Two (suc zero) through\n{line}  t = two (suc zero) (suc (suc zero))\n"
            "from L.Base use ℕ, zero, suc, Two, two\n{uses}\nabbrev Goal : Type 0\nGoal = Two {goal}\n\nmod _ (A : ℕ) where\n  t : Goal\n{line}  t = two (suc zero) (suc (suc zero))\n"
            "from L.Base use ℕ, zero, suc, Two, two\n{uses}\nt : Two {one} through\n{line}t = two (suc zero) (suc (suc zero))\n"
            "from L.Base use ℕ, zero, suc, ◌≡◌, refl\nuse L.A as Q\nt : (f : ℕ → ℕ) (e : (n : ℕ) → f n ≡ n) (k : ℕ) → f (Q.function zero) ≡ zero\n{line}t f e k = simp (e, Q.function) refl\n"
            "from L.Base use ℕ, zero, suc\nunfoldable pub fa : ℕ\nfa = suc zero\nunfoldable pub fb : ℕ\nfb = suc (suc zero)\n",
            "from L.Base use ℕ\nfrom L use function\nabbrev pub through : ℕ\nthrough = function\n"
            "from L.Base use ℕ\nfrom L.B use function\nabbrev pub through : ℕ\nthrough = function\n"
            "from L.Base use ℕ\nfrom L.P use fa\nfrom L.Q use fb\nabbrev pub also : ℕ\nalso = fa\nabbrev pub through : ℕ\nthrough = fb\n",
            "from N use other\n",
            "from N use other\n",
            "from N use other\n",
            "from package.L.Base use ℕ, zero, suc, Two, two\nfrom package.L.C use through\nuse package.L.A as L\n{uses}\nt : Two (suc zero) through\n{line}t = two (suc zero) (suc (suc zero))\n"
            "from package.L.F use L\nfrom package.L.B use function\n\nfunction : ℕ\nfunction = zero\n",
            "from package.N.Sub use N, Qz\nfrom package.N.Top use F, T\n",
            "from package.{from} use {ty}, y, Qz\n\npub z : {ty}\nz = y\n\nabbrev pub F : Type 0\nF = Qz z\n\npub T : Type 0\nT = {ty} → {ty}\n"
            "from package.«package».open use One, one\npub it : One\nit = one\n",
            "from «package».A use a\n",
            "from «package».A use a\npub data Two : Type 0 where\n  b : Two\n",
            "from «package».B use b\npub data One : Type 0 where\n  a : One\n",
            "from «package».Base use ℕ, zero, suc, Two, two\nfrom «package».C use through\n\nt : Two (suc zero) through\nt = two (suc zero) (suc (suc zero))\n",
            "from «package».Base use ℕ, zero, suc, Two, two\n{uses}\nt : Two (suc zero) through\nt = two (suc zero) (suc (suc zero))\n"
            "from «package».Base use ℕ, zero, suc\nunfoldable pub function : ℕ\nfunction = suc (suc zero)\n",
            "from «package».Base use ℕ\nfrom «package».open use function\nabbrev pub through : ℕ\nthrough = function\n",
            "from «package».Up use it\nfrom «package».open use One\nt : One\nt = it\n",
            "function",
            "function",
            "function",
            "function",
            "function",
            "G"
            "Hangs",
            "hc",
            "hd",
            "infixr 5 ◌∷◌\ndata List : Type 0 where\n  [] : List\n  ◌∷◌ : ℕ → List → List\n\nkeep : List → List\nkeep xs = xs\n\n{declared}t : keep ({list}) ≡ {list}\nt = {lets}refl\n"
            "it passes one definition on, and declares the other",
            "L",
            "L",
            "L".to_string(),
            "L.B",
            "L.B.function",
            "L.B.function",
            "L.C",
            "L.C",
            "L.C".to_string(),
            "Late",
            "Late",
            "let a : Bool × P n = search in let e : a.0 ≡ true = refl in is p",
            "let a : P zero = search in let b : P n = search in is search",
            "let a : P zero = search in let b : P n = search in let c : P (suc n) = search in zero",
            "let a : P zero = search in let b : P zero = search in is search",
            "M",
            "M",
            "M",
            "M",
            "M",
            "M",
            "M",
            "M",
            "M",
            "Mid",
            "mod _ (B : ℕ) where\n",
            "mod _ (L : ℕ) where\n",
            "mod _ (X1 : ℕ) where\n",
            "module `«in»`: this import brings syntax, which only a plug-in's module exports, and no plug-in is registered for `«package»` here; check or format this file with the program that embeds antt together with that plug-in (antt's docs/surface-syntax.md, on imported syntax)",
            "module `«package».open` is private to `«package»` and the modules below it, so `pub use` cannot pass it on: it wants `pub mod «open»` in `«package»`, or `use` here without `pub`",
            "module `«package».open`: is private to `«package»` and the modules below it: to be named from `«package».in` it wants `pub mod «open»` in `«package»`",
            "moved",
            "n = true ; p = rfl ; r = rfl ; q = zero",
            "N.z",
            "No `use` line of this file can bring `L.B.function` in from `L.B`: it is private to `L.B` and the modules below it, and to be named from here it wants `pub` where `L.B` declares it".to_string(),
            "No `use` line of this file can bring `«package».open.function` in from `«package».open`: it is private to `«package».open` and the modules below it, and to be named from here it wants `pub` where `«package».open` declares it",
            "No `use` line of this file can bring `«package».open.function` in from `«package».open`: module `«package».open` is private to `«package»` and the modules below it: to be named from elsewhere it wants `pub mod «open»` in `«package»`",
            "nothing",
            "one parent passes on what two private modules declare",
            "only if `L` passes the name on by a line marked `unfoldable pub`",
            "Owed",
            "Owed",
            "package.A",
            "package.A.B",
            "package.A.B",
            "package.A.B",
            "package.A.B",
            "package.B",
            "package.C",
            "package.L.B.function",
            "package.L.B.function",
            "package.N.Top",
            "package.N.Top",
            "package.open",
            "package.Up",
            "pub data {ty} : Type 0 where\n  z : {ty}\n  y : {ty}\n\npub data Qz : {ty} → Type 0 where\n  qz : (n : {ty}) → Qz n\n"
            "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n{mark}pub Two : Type 0\nTwo = ℕ × ℕ\n"
            "pub mod Base\nmod B\npub mod C\npub mod P\npub mod Q\n",
            "pub mod Base\npub mod A\npub mod B\npub mod C\npub mod D\n".to_string(),
            "r : Bool → Lt (suc (suc zero)) (suc zero) × Lt (suc (suc (suc zero))) (suc zero)\n\
            "r : P Prim.Unit Prim.Unit → Lt2 (suc zero) (suc zero)\nr p = lit2 p\n",
            "record One : Type 0 where\n\nT : Type 0\nT = One\n\nabbrev U : Type 0\nU = T\n\nabbrev sq : U → 𝕀 → U\nsq a i = hcom 0 1 a [ i = 0 ↦ _. a ]\n\nhc : (a : U) (i : 𝕀) → sq a i ≡ a\nhc a i = refl\n",
            "same : (a b : ℕ) → a ≡ suc b → ℕ\nsame a b p = a\n\nx : ℕ\nx = same two _ (refl {a = zero})\n",
            "Same : ℕ ≡ ℕ\nSame = refl\n\nabbrev carry : ℕ → ℕ\ncarry a = coe 0 1 (i. Same i) a\n\nmoved : carry zero ≡ zero\nmoved = refl\n",
            "Same",
            "sb",
            "second = zero ; first = lit tt",
            "sn : ℕ\nsn = zero\n\nabbrev hn : 𝕀 → ℕ\nhn i = hcom 0 1 sn [ i = 0 ↦ _. sn ]\n\nhd : (i : 𝕀) → hn i ≡ zero\nhd i = refl\n",
            "sn",
            "sv",
            "t : (f : F) → Two (f zero) zero\nt = ?\n",
            "t = λ i a b. take a b",
            "t = λ i a b. take a b",
            "t = λ k a b. take a b",
            "T",
            "tc",
            "third = lit tt ; first = lit tt",
            "Three",
            "Three",
            "Three",
            "through",
            "through",
            "through",
            "tj",
            "unfolding A.function B.function",
            "unfolding A.function X.function"
            "unfolding fa fb",
            "unfolding function B.function",
            "unfolding function",
            "unfolding n2 n4 double",
            "unfolding n2 n4 double",
            "unfolding X.function function\n",
            "unfolding X.function Y.function",
            "unfolding X.function\n",
            "unfolding X.function\n",
            "unfolding X1.function\n",
            "use L.A as X\nfrom L.D use function\n".to_string(),
            "use L.A as X\nuse L.B as Y\n",
            "use L.A\nuse L.B\n",
            "use L.B\nfrom L.C use through\n",
            "use lib.Th as A\nfrom package.A.B use F, T\nfrom package.A.Sub use Qz\n",
            "vp",
            "vvv",
            "where `G`, which is sealed here, is unfolded",
            "write `unfold … in` with that named",
            "x : (n : ℕ) → Alias n\nx n = refl\n",
            "x : (n : ℕ) → Fam n\nx n = refl\n",
            "x : Leaf\nx = refl\n",
            "x : Leaf\nx = refl\n",
            "x : Long\nx = refl\n",
            "x : Short\nx = refl\n",
            "x : T (ltb (suc (suc zero)) (suc zero))\nx = tt\n",
            "X.function",
            "X.function",
            "X1",
            "X2",
            "X2",
            "X2",
            "y",
            "y",
            "y",
            "Y.function",
            "{:?}",
            "{:?}",
            "{:?}",
            "{:?}",
            "{:?}",
            "{a}abbrev pub T : ℕ\nunfolding {line}\nT = zero\n\nabbrev pub F : Type 0\nunfolding {line}\nF = ℕ → ℕ\n\nabbrev pub G : ℕ × ℕ → ℕ × ℕ\nunfolding {line}\nG p = p\n"
            "{families}t : (k : ℕ) → {under}{given} → Q k → ℕ\nt = λ k {binder}a b. take a b\n"
            "{fields}: {:?}",
            "{fields}: {:?}",
            "{FST}{PICK2}first : Pick flag → ℕ\nunfolding {line}\nfirst p = fst p\n"
            "{h:?}"
            "{h:?}"
            "{h:?}"
            "{h:?}"
            "{h:?}"
            "{h:?}"
            "{header}"
            "{header}: {:?}",
            "{header}\nabbrev c : Id (Type 0) (Qz {other}) F\nc = refl\n{of_c}\nabbrev d : Id (Type 0) (Qz {module}.z) F\nd = refl\n\ng : T\ng = λ x. x\n{of_g}"
            "{HEAVY}data Two : Type 0 where\n  two : ℕ → ℕ → Two\n\nt : two (pick {stuck} (big 18)) (big 18) ≡ two zero zero\nt = refl\n"
            "{HEAVY}{name} : ℕ → {signature}\n{name} x = refl\n"
            "{line}: {h:?}"
            "{name}"
            "{name}"
            "{name}: {:?}",
            "{name}: {:?}",
            "{name}: {:?}",
            "{name}: {d:?}"
            "{name}: {h:?}"
            "{name}: {h:?}"
            "{name}: {h:?}"
            "{name}: {h:?}"
            "{name}: {h:?}"
            "{name}: {words}"
            "{name}: {}",
            "{PRE}{HEAVY}record Two : Type 0 where\n  a : Bool\n  b : big 30 ≡ suc (big 30)\n\nr : Two\nr = record {{ a = {first} ; b = refl }}\n"
            "{PRIVATE}; and the definition itself is private to `L.B` and the modules below it, and to be named from here it wants `pub` where `L.B` declares it"
            "{said:?}"
            "{text}: {:?}",
            "{ty}: {:?}",
            "{uses}: {:?}",
            "{uses}: {:?}",
            "{uses}: {:?}",
            "{uses}: {h:?}"
            "{uses}: {h:?}"
            "{uses}: {h:?}"
            "{uses}: {h:?}"
            "{uses}{block}"
            "{uses}{block}: {:?}",
            "{uses}{block}: {:?}",
            "{uses}{block}: {h:?}"
            "{value}: {:?}",
            "{what}: {:?}",
            "{what}: {:?}",
            "{what}: {t_uses}"
            "{words}"
            "ℕ → P zero → Q flag' → ℕ",
            && !n.contains("No line is given")),
            && !words.contains("`unfolding function`"),
            && decl(&plain, "four").unfolding_help.is_none()
            && n.contains(
            && n.contains("Each added name stands on that line as this file can write it there.")
            && n.contains("No line is given: antt knows no name that this declaration's `unfolding` line may write for `L.B.function`.")),
            && quoted.is_some_and(|it| it.starts_with("`search`: no proof of") && it.len() < 400),
            && words.contains(
            &[
            &["`Bool`", "`Unit {0}`", "`Bool`"],
            &["`Bool`", "`Unit {0}`"],
            &["`Unit {0}`", "`Bool`"][..],
            &["`Unit {0}`", "`Unit {0}`"],
            &["`Unit {0}`", "`Unit {0}`"],
            &["No `use` line of this file can bring `G.Private.function` in from `G.Private`: it is private to `G.Private` and the modules below it, and to be named from here it wants `pub` where `G.Private` declares it".to_string()][..]
            &["true", "zero"],
            &["true", "zero"],
            &["true", "zero"],
            &["use L.B as X".to_string()][..],
            &["zero", "true", "zero", "false"],
            &["zero", "true", "zero"][..],
            &["zero", "true", "zero"][..],
            &["zero", "zero"],
            &[EK::TypeMismatch],
            &format!("{pad}{}\n", with.line),
            &format!("{t_uses}\n"),
            &format!("{}\n", with.uses.join("\n")),
            &h.outcome,
            &h.with_use_lines,
            &HelpOutcome::Admitted,
            &HelpOutcome::Admitted,
            &modules,
            &mut MemoryModules(cycle),
            &mut MemoryModules(imported),
            &mut MemoryModules(imported),
            &mut MemoryModules(map),
            &mut MemoryModules(modules),
            &mut MemoryModules(modules),
            &mut MemoryModules(modules),
            &mut MemoryModules(modules),
            &mut MemoryModules(two_functions()),
            &None,
            &None,
            &private_definition,
            &self,
            &self,
            &text,
            (
            (
            (
            (
            ("L", "pub mod Base\npub mod A\n"),
            ("L", face),
            ("L.A", a),
            ("L.Base", base),
            ("L.C", c),
            ("L.P", "pub mod F\n"),
            ("L.P.F", &*e),
            ("package", root),
            ("package.Base", base),
            ("package.open", open),
            (&h.outcome, h.line.as_deref()),
            (&h.outcome, h.line.as_deref()),
            (&h.outcome, h.line.as_deref()),
            (&h.outcome, h.line.as_deref()),
            (&h.outcome, h.line.as_deref()),
            (&h.outcome, h.line.as_deref()),
            (&h.outcome, h.line.as_deref()),
            (&h.outcome, h.line.as_deref(), &h.with_use_lines),
            (&h.outcome, h.line.as_deref(), &h.with_use_lines, &h.no_use_line[..]),
            (&h.outcome, h.runs),
            (&h.outcome, h.runs),
            (&h.outcome, h.runs),
            (&h.outcome, h.runs, h.line.as_deref()),
            (&h.outcome, h.runs, h.line.as_deref()),
            (&h.outcome, h.runs, h.line.as_deref()),
            (&h.outcome, h.runs, h.line.as_deref()),
            (&HelpOutcome::Admitted, 1),
            (&HelpOutcome::Admitted, 1),
            (&HelpOutcome::Admitted, 1),
            (&HelpOutcome::Admitted, 1, Some("unfolding flag")),
            (&HelpOutcome::Admitted, 1, Some("unfolding flag'")),
            (&HelpOutcome::Admitted, 1, Some(line)),
            (&HelpOutcome::Admitted, None),
            (&HelpOutcome::Admitted, None, &None, &[why.clone()][..]),
            (&HelpOutcome::Admitted, Some("unfolding none")),
            (&HelpOutcome::Admitted, Some("unfolding shut"))
            (&HelpOutcome::Admitted, Some(&*line)),
            (&HelpOutcome::Admitted, Some(line)),
            (&HelpOutcome::Admitted, Some(line)),
            (&HelpOutcome::Admitted, Some(line.as_str()), &None),
            (&outcome, 1, Some("unfolding flag'")),
            (asked(d), sealed(d)),
            (d.errors.windows(2)).all(|w| w[0].span.end <= w[1].span.start);
            (d.errors.windows(2)).all(|w| w[0].span.end <= w[1].span.start);
            (d.errors[0].limit.is_some(), d.errors[0].words().to_string())
            (d.notes.iter()).any(|(_, n)| n.contains(&format!("Added: `{here}` (`L.A.function`), "))
            (d.notes.iter()).any(|(_, n)| n.ends_with(&said))
            (d.status, &places[..], d.goals.len()),
            (d.status, &places[..], d.goals.len()),
            (d.status, &told[..]),
            (d.status, d.errors.len()),
            (d.status, d.errors.len()),
            (m.checked_file, t.unfolding_help.expect("its help").line)
            (Status::Rejected, at, goals),
            (Status::Rejected, at, goals),
            (Status::Rejected, errors),
            (Status::Rejected, kinds),
            (Status::Rejected, told.len()),
            (vec!["two".into()], Some("other".into()))
            )
            )
            )
            )
            )
            )
            )
            )
            )
            )
            )
            )
            )
            )
            )
            )
            ))
            )),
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
            )]
            ..CheckOptions::on(stack)
            ..CheckOptions::on(stack)
            .any(|(_, n)| n
            .any(|(_, n)| n.contains("or not to its end: antt makes 16 trial runs at most")),
            .any(|(_, n)| n.contains("This declaration is an `abbrev`")),
            .any(|(_, n)| n.contains("this module may not unfold by name: `Two` (`L.A.Two`)")),
            .any(|(_, n)| n.contains("was not refused: it has holes, as the text has. That run had the line `unfolding Pick flag` under its signature.")),
            .any(|(_, n)| n.contains("was refused in the same words. It had the line `unfolding flag'`, which may be needed all the same.")),
            .any(|line| line.starts_with("  `double` does not unfold here: ")),
            .any(|line| line.trim_start().starts_with(hint)),
            .chain([("L.Base".to_string(), base.clone())])
            .collect()
            .collect()
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .contains("`function` cannot be unfolded here"),
            .contains("was admitted by the kernel. That run had more unfolded, which is listed after \"Added:\". antt tried what this refusal may wait on. Nothing of the trial is kept: the declaration stays refused. Added: `A.function` (`L.A.function`), `L.B.function`. These suffice; fewer may do.")
            .expect("one root");
            .filter(|e| e.kind.name() == "BoundaryMismatch")
            .find(what)
            .flat_map(|steps| {
            .into_iter()
            .into_iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .map(|(n, s)| (n.to_string(), s))
            .map(|(n, s)| (n.to_string(), s.to_string()))
            .map(|(name, text)| (name.to_string(), text.clone()))
            .map(|e| &whole[e.span.start as usize..e.span.end as usize])
            .map(|e| &whole[e.span.start as usize..e.span.end as usize])
            .map(|e| e.words().to_string())
            .map(|o| format!("let x{o} = {o} in "))
            .map(|o| format!("{o} : ℕ\n{o} = zero\n\n"))
            .step_by(7)
            .to_string(),
            .to_string(),
            .to_string(),
            .to_string(),
            .to_string(),
            .to_string(),
            .unwrap_or_else(|| panic!("no {what}: {words}"))
            .words()
            // (An `abbrev pub` of `G.Private` itself may not come to its private `function`. One of a module below it still may, where the
            // (it builds none: the resolver behind it has their texts)
            // definition is marked `unfoldable`: that is a known gap. When it is closed, this case wants another road or goes.)
            0
            0,
            0,
            0,
            0,
            0,
            0,
            0,
            1 => "let a1 : T = node leaf leaf in ".to_string(),
            1,
            2,
            2,
            4,
            ["", ""],
            ["", ""],
            ["", ""],
            ["", HELPER],
            [&format!("{t_line}\n"), &format!("{u_line}\n")],
            [HELPER, ""],
            ]
            ]
            ])
            ]),
            ]),
            ],
            ];
            _ => None,
            _: &Bracket<'_>,
            _: &Bracket<'_>,
            _: &mut crate::fmt::FmtScope<'_>,
            _: &mut Scope<'_, '_, 't>,
            Admitted,
            Admitted,
            Admitted,
            allow_holes: true,
            among(&[
            among(&[
            antt_terms::with_large_stack(move |stack| {
            antt_terms::with_large_stack(move |stack| {
            antt_terms::with_large_stack(move |stack| {
            antt_terms::with_large_stack(move |stack| {
            antt_terms::with_large_stack(move |stack| {
            asked(d).is_empty() && d.unfolding_help.is_none(),
            asked(d).is_empty() && d.unfolding_help.is_none(),
            asked(d).is_empty() && d.unfolding_help.is_none(),
            assert!(d.unfolding_help.is_none());
            assert!(error.words().contains(told), "{ty}: {}", error.words());
            assert_eq!(
            assert_eq!(
            begins("  but this has type `keep (100 ∷ 101 ∷ ")
            begins("  expected type `keep (100 ∷ 101 ∷ "),
            check(
            check(
            check_with(
            check_with(
            check_with(
            check_with(
            check_with(
            check_with(
            check_with(
            check_with(
            check_with(
            check_with(
            check_with(
            check_with(
            check_with(&text, "M", &mut MemoryModules(map), CheckOptions::on(stack))
            check_with(&text, "M", &mut MemoryModules(modules), options)
            check_with(&text, "M", &mut resolve, CheckOptions::on(stack))
            check_with(&text, "M", modules, CheckOptions::on(stack))
            CheckOptions::on(stack),
            CheckOptions::on(stack),
            CheckOptions::on(stack),
            CheckOptions::on(stack),
            CheckOptions::on(stack),
            CheckOptions::on(stack),
            CheckOptions::on(stack),
            CheckOptions::on(stack),
            CheckOptions::on(stack),
            crate::session::THE_HELP_TAKES_NO_WHOLE_PATH.set(no_whole_path);
            crate::session::THE_HELP_TAKES_NO_WHOLE_PATH.set(no_whole_path);
            crate::session::THE_HELP_TAKES_NO_WHOLE_PATH.set(true);
            crate::session::THE_HELP_TAKES_NO_WHOLE_PATH.set(true);
            crate::session::THE_HELP_TAKES_NO_WHOLE_PATH.set(true);
            crate::session::THE_HELP_TAKES_NO_WHOLE_PATH.set(true);
            crate::session::THE_HELP_TAKES_NO_WHOLE_PATH.set(true);
            crate::session::THE_HELP_TAKES_NO_WHOLE_PATH.set(true);
            d.errors
            d.errors
            d.errors
            d.errors
            d.errors
            d.errors
            d.errors
            d.errors[0].kind.name(),
            d.errors[0].words()
            d.errors[0].words().contains("neither could be computed"),
            d.notes
            d.notes
            d.unfolding_help
            decl(&c, "t").errors
            decl(&c, "t").errors
            decl(&c, "t").errors
            decl(&c, "t").errors
            decl(&c, "t").errors
            decl(&c, "t").status,
            decl(&c, "t").status,
            decl(&c, "t").status,
            decl(&c, "t").status,
            decl(&c, "t").status,
            decl(&c, name).errors
            decl(&c, name).errors
            decl(&c, name).status,
            decl(&c, name).status,
            decl(&written, "t").errors
            decl(&written, "t").errors
            decl(&written, "t").status,
            decl(&written, "t").status,
            false => format!("T{k} : Type 0\nT{k} = T{}\n\n", k + 1),
            format!(
            format!(
            format!("from L.Base use ℕ, zero, suc, Two, two\nfrom L.C use through\n\n{rest}");
            format!("unfolding X.function {under}.function"),
            format!("{THROUGH}-- X1, in a comment\n"),
            format!("{THROUGH}\nX1 : ℕ\nX1 = zero\n"),
            h.line.as_deref(),
            h.line.as_deref(),
            h.line.clone(),
            h.no_use_line.clone(),
            h.no_use_line.len()
            h.runs == 1 && (share..=2 * share).contains(&h.steps),
            h.shut.len(),
            h.shut[0].definition.as_str()
            h.shut[0].may_unfold,
            HelpOutcome::Admitted,
            HelpOutcome::Admitted,
            HelpOutcome::StillRefused,
            if !["G.Base", "G.Private", "G.Private.Kid", "G.Public", "G.Via"].contains(&name) {
            k => format!("let a{k} : T = node a{} a{} in ", k - 1, k - 1),
            let c = check_file_with(&text, CheckOptions::under(limits));
            let c = check_file_with(text, options);
            let checked = crate::session::check_modules(&roots, &mut MemoryModules(texts), opts);
            let d = c.globals.lookup(&super::own(n)).expect(n);
            let d = decl(&c, "r");
            let d = decl(&c, "t");
            let limits = antt_terms::store::Limits::on(stack).with_max_steps(200_000);
            let m = checked.expect("the session opens");
            let m = m
            let modules = &mut MemoryModules(modules);
            let modules = held.clone();
            let modules = modules.clone();
            let modules = modules.clone();
            let mut resolve = WithPlugins::new(Box::new(MemoryModules(texts)), plugins)
            let options = CheckOptions::on(stack);
            let opts = CheckOptions {
            let plugins = Plugins::new(vec![
            let roots = ["M".to_string(), "Q".to_string()];
            let t = m
            let text = format!(
            let text = format!(
            let text = format!(
            let text = format!(
            let texts = [
            let texts = Map::from_iter(texts.map(|(name, text)| (name.to_string(), text)));
            lines(&in_a_block("", "")),
            matched,
            matches!(&h.outcome, HelpOutcome::NotKnown(why) if why.contains("a resource limit")),
            matches!(told, Told::Not) || crate::report::summary(&words).starts_with(first),
            modules.insert("package.open.Kid".to_string(), kid.to_string());
            modules.insert(module.to_string(), text.to_string());
            no_advice: true,
            None => assert!(!words.contains(COMPUTED), "{words}"),
            None,
            None,
            None,
            None,
            None,
            None,
            Ok(PluginModule {
            panic!(
            passed,
            pasted.errors
            pasted.status,
            public,
            public,
            refused.notes
            refused.notes.iter().any(|(_, note)| note.contains(&named)),
            Related::Abstract { definition } | Related::Guessed { definition } => {
            said(
            said(
            said("in", WhyNot::no_plugin("package")),
            said.iter().any(|words| words.contains(sentence)),
            Some("`(x : ℕ) → Path ℕ x x` (expected) and `◌≡◌ {?ℓ0} {A = ?0} ?1 ?1` (found)"),
            Some("`double 2` (this face) and `4` (the earlier face)"),
            Some("`double 2` (this tube) and `4` (the cap)"),
            Some("`Empty` (expected) and `Unit {?ℓ0}` (found)"),
            Some("unfolding L.function"),
            Some(&*format!("unfolding {on}")),
            Some(crate::session::Child::among(
            Some(sides) => assert!(words.contains(&format!("{COMPUTED}{sides}")), "{words}"),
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
            t_uses.starts_with("use L as X") && !t_uses.contains(';'),
            THROUGH.to_string(),
            Told::Begins("(first-argument-of-the-leaf : ℕ) → (second-argument-of-the-leaf : ℕ) → "),
            Told::Begins("Wide big-number-one-hundred big-number-one-hundred "),
            Told::Begins(text) => {
            Told::Is("Fam n"),
            Told::Is(text) => {
            Told::Not => assert!(
            Told::Not,
            Told::OnlyPlainly => {
            Told::OnlyPlainly,
            true => format!("T{k} : Type 0\nT{k} = ℕ × ℕ\n\n"),
            types,
            unreachable!("it has no syntax")
            unreachable!("it has no syntax")
            uses,
            vec![
            vec![
            vec![asked("L.A.g", Some("A.g")), asked("L.B.f", None)]
            vec![asked("L.A.g", Some("A.g"))]
            vec![asked("L.B.f", None)]
            vec![format!(
            with.line,
            with.map(|w| (w.uses.join("; "), w.line.clone())),
            with.map(|w| (w.uses.join("; "), w.line.clone())),
            words.contains(&format!("{on}`, which does not unfold here")),
            }
            }
            }
            }
            }
            })
            })
            })
            })
            })
            })
            })
            };
         a-lemma-with-a-long-name-about-even-numbers : (a-number another-number : ℕ) → So (even a-number) → ℕ\n\
         a-lemma-with-a-long-name-about-even-numbers a b t = a\n\n\
         abbrev exp : ℕ → ℕ\nexp zero = suc zero\nexp (suc n) = dbl (exp n)\n\n\
         abbrev huge : ℕ\nhuge = exp (dbl (suc (suc (suc six))))\n\n\
         abbrev pickℕ : Bool → ℕ\npickℕ true = zero\npickℕ false = zero\n\n\
         abbrev six : ℕ\nsix = suc (suc (suc (suc (suc (suc zero)))))\n\n\
         abbrev W : ℕ → Type 0\nW n = D n zero\n\nt : W (big 18)\nt = mk (unfold double in double zero) _\n"
         any : {{k : ℕ}} → (n : ℕ) → P n k\nany {{k}} n = p n k\n\nto : {{k : ℕ}} → ((n : ℕ) → P (via n) k) → P zero k → ℕ\nto f x = zero\n\n\
         app : Fun → ℕ\napp g = g zero\n\nleft : Pick true → ℕ\nleft p = p.0\n\nget : RR → ℕ\nget r = r.f\n\n\
         bare : Fun\nbare = elim [ zero ↦ zero | suc n ↦ n ]\n",
         by-cc : (n : ℕ) → n ≡ zero → double n ≡ zero\nby-cc n e = cc\n"
         by-lemma : (n : ℕ) → Spec flag n\nby-lemma n = rw plus-zero refl\n"
         by-rw : (n : ℕ) → Spec flag n\nby-rw n = rw (plus-zero n) refl\n\n\
         cap : (i : 𝕀) → ℕ\nunfolding n2 n4\ncap i = hcom 0 1 n4 [ i = 0 ↦ j. double n2 ]\n\n\
         data Wrap : ℕ → ℕ → Type 0 where\n  wrap : (m n : ℕ) → Wrap m n\n\n\
         eta : (f : ℕ → ℕ) → (λ x. both f x) ≡ f\neta f = refl\n\n\
         even : ℕ → Bool\neven zero = true\neven (suc n) = false\n\n\
         f : (s : S¹) → F s → ℕ\nunfolding F\nf base (a , b) = a\nf (loop i) (a , b) = a\n\n\
         F : S¹ → Type 0\nF base = Two\nF (loop i) = Two\n\nG : S¹ → Type 0\nG base = Nat\nG (loop i) = Nat\n\n\
         faces : (i k : 𝕀) → [ i = 0 ∨ k = 0 ] → ℕ\nunfolding n2 n4\nfaces i k = [ i = 0 ↦ n4 | k = 0 ↦ double n2 ]\n"
         fst : Two → ℕ\nfst (a , b) = a\n\n\
         Fun : Type 0\nFun = ℕ → ℕ\n\nmore : ℕ → Fun\nmore zero b = b\nmore (suc a) b = a\n\n\
         g : (s : S¹) → G s → ℕ\nunfolding G\ng base zero = zero\ng base (suc n) = n\ng (loop i) zero = zero\ng (loop i) (suc n) = n\n",
         index : at zero nil ≡ zero\nindex = ?\n\ntypes : (v : V zero) → at zero v ≡ zero\ntypes v = ?\n",
         inferred : Nat → ℕ\ninferred x = let y = elim x as (λ _. ℕ) [ zero ↦ zero | suc n ↦ n ] in y\n\n\
         keep : Wrap (double (suc zero)) huge → Wrap (suc (suc zero)) huge\nkeep w = w\n",
         large : ((n : ℕ) → P n (suc (big 24))) → (n : ℕ) → P (via n) (suc (big 24))\nlarge f = f\n\n\
         line : 𝕀 → ℕ\nline j = {four}\n\nabbrev wl : 𝕀 → ℕ\nwl j = line j\n\n\
         no-path : (n : ℕ) → zero ≡ n → Spec flag n\nno-path n e = cc (plus-zero n)\n\n\
         onefold : (g : ℕ → One) (f : ℕ → ℕ) → Q (g zero) (λ x. both f x) → Q (g (suc zero)) f\nonefold g f q = q\n");
         out : No → ℕ\nout x = elim x [ ]\n\n\
         outer : double (pickℕ flag) ≡ double (pickℕ flag)\nouter = simp (plus-zero) refl\n"
         pred : Nat → ℕ\npred zero = zero\npred (suc n) = n\n\n\
         record One : Type 0 where\n\ndata Q (u : One) (h : ℕ → ℕ) : Type 0 where\n  mkQ : Q u h\n\n\
         same : Fun\nsame n = n\n",
         shut : ℕ → Type 0\nshut n = P (heavy n)\n\nabbrev via : ℕ → Type 0\nvia n = shut n\n\n\
         So : Bool → Type 0\nSo true = Unit\nSo false = Empty\n\n\
         stated : Nat → ℕ\nstated x = elim x as (λ _. ℕ) [ zero ↦ zero | suc n ↦ n ]\n\n\
         t : ((n : ℕ) → P (heavy n)) → (n : ℕ) → via n\nt f = f\n"
         t : P zero zero → ℕ\nt x = to any x\n"
         tubes : (i k : 𝕀) → ℕ\ntubes i k = hcom 0 1 (line 0) [ i = 0 ↦ j. wl j | k = 0 ↦ j. line 0 ]\n\n\
         Two : Type 0\nTwo = Bool\n\nmended : Two\nmended = true\n",
         Two : Type 0\nTwo = ℕ × ℕ\n\nNat : Type 0\nNat = ℕ\n\n\
         uses : (a-number another-number : ℕ) → So (even a-number) → ℕ\n\
         uses a-number another-number h = a-lemma-with-a-long-name-about-even-numbers a-number another-number true h\n\n\
         wrong : (f : ℕ → ℕ) → (λ x. suc (both f x)) ≡ f\nwrong f = refl\n\n\
        "",
        "",
        "(zero , ".repeat(40),
        ")".repeat(40),
        ")".repeat(40),
        "a trial run of this declaration was admitted by the kernel. That run had more unfolded, which is listed after \"Added:\". antt tried what this refusal may wait on. Nothing of the trial is kept: the declaration stays refused. Added: `A.g` (`L.A.g`). These suffice; fewer may do. No line is given, because a name on the declaration's own `unfolding` line could not be read off the text. The added names are given as this file can write them there."
        "a trial run of this declaration was admitted by the kernel. That run had more unfolded, which is listed after \"Added:\". antt tried what this refusal may wait on. Nothing of the trial is kept: the declaration stays refused. Added: `L.B.f`. These suffice; fewer may do. No line is given: antt knows no name that this declaration's `unfolding` line may write for `L.B.f`. A `use` line that brings the definition itself in from its own module gives it one, where such a line can be written: the definition must be `pub`, and its module one that this file can name."
        "a trial run of this declaration was refused too. That run had `A.g` (`L.A.g`), `L.B.f` unfolded too. antt tried what this refusal may wait on. No line is given: antt knows no name that this declaration's `unfolding` line may write for `L.B.f`. A `use` line that brings the definition itself in from its own module gives it one, where such a line can be written: the definition must be `pub`, and its module one that this file can name. The other added names are given as this file can write them there."
        "A.function B.function",
        "A.function",
        "A.function",
        "A.function",
        "A.function",
        "A.function",
        "abbrev dbl : ℕ → ℕ\ndbl zero = zero\ndbl (suc n) = suc (suc (dbl n))\n\n\
        "add these names to that `unfolding` line too: `{}`.",
        "also",
        "big-number-one-hundred : ℕ\nbig-number-one-hundred = zero\n\n\
        "by-search : (n m : ℕ) → n ≡ m\nby-search n m = search\n\nby-cc : (n m : ℕ) → n ≡ m\nby-cc n m = cc\n",
        "ConstructorOfWrongType",
        "data Box (A : Type 0) : Type 0 where\n  box : A → Box A\n\nbad : (n : ℕ) → Box (double n ≡ n) → ℕ\nbad n b = b\n",
        "data Eq (A : Type 0) (a : A) : A → Type 0 where\n  rfl : Eq A a a\n\n\
        "data P : Type 0 where\n  mk : ℕ → ℕ → P\n\nsecret : ℕ\nsecret = zero\n\nabbrev shown : ℕ\nshown = secret\n\nt : mk (double zero) shown ≡ mk (double zero) zero\nt = refl\n",
        "data P : ℕ → Type 0 where\n  mk : (n : ℕ) → P n\n\ndata S : P (suc (suc zero)) → Type 0 where\n  s : (p : P (suc (suc zero))) → S p\n\nt : (q : P (double (suc zero))) → S q → ℕ\nt _ _ = zero\n",
        "data S¹ : Type 0 where\n  base : S¹\n  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]\n\n\
        "data Unit : Type 0 where\n  tt : Unit\n\ndata Empty : Type 0 where\n\n\
        "data V : ℕ → Type 0 where\n  nil : V zero\n\nat : (n : ℕ) → V (double n) → ℕ\nat n v = n\n\n\
        "four : double (suc (suc zero)) ≡ suc (suc (suc (suc zero)))\nfour = refl\n\n{after}"
        "four : double (suc (suc zero)) ≡ suc (suc (suc (suc zero)))\nfour = zero\n\n{after}"
        "four : double (suc (suc zero)) ≡ suc (suc (suc (suc zero)))\nunfolding double\nfour = refl\n",
        "from G.Private.Kid use through\nuse G.Private as X\n",
        "from G.Public use through\n",
        "from L.B.Kid use through\nuse L.B as X\n",
        "from L.Base use ℕ, zero, suc, Two, two\nfrom L.C use through\npub other : ℕ\nother = zero\nt : Two (suc zero) through\nt = two (suc zero) (suc (suc zero))\n".to_string(),
        "from L.Base use ℕ, zero, suc, Two, two\nfrom L.C use through\npub other : ℕ\nother = zero\nt : Two (suc zero) through\nt = two (suc zero) (suc (suc zero))\n".to_string(),
        "from L.Base use ℕ, zero, suc, Two, two\nfrom L.C use through\npub other : ℕ\nother = zero\nt : Two (suc zero) through\nt = two (suc zero) (suc (suc zero))\n".to_string(),
        "from L.Base use ℕ, zero, suc, Two, two\nfrom L.C use through\nuse L as X\npub other : ℕ\nother = zero\nt : Two (suc zero) through\nunfolding X.function\nt = two (suc zero) (suc (suc zero))\n".to_string(),
        "from L.Base use ℕ, zero, suc, Two, two\n{uses}\nt : Two {one} {other}\n{line}t = two (suc zero) (suc (suc zero))\n"
        "from L.Base use ℕ, zero, suc\nunfoldable pub -f : ℕ\n-f = suc (suc zero)\n".to_string(),
        "from L.Base use ℕ, zero, suc\nunfoldable pub fa : ℕ\nfa = suc zero\nunfoldable pub fb : ℕ\nfb = suc (suc zero)\n".to_string(),
        "from L.Base use ℕ, zero, suc\nunfoldable pub function : ℕ\nfunction = suc (suc zero)\n\nunfoldable pub holey : ℕ\nholey = ?\n".to_string(),
        "from L.Base use ℕ, zero\npub L : ℕ\nL = zero\n".to_string(),
        "from L.Base use ℕ\nfrom L use -f\nabbrev pub through : ℕ\nthrough = -f\n".to_string(),
        "from L.Base use ℕ\nfrom L use function\nabbrev pub through : ℕ\nthrough = function\n"
        "from L.Base use ℕ\nfrom L use function\nabbrev pub through : ℕ\nthrough = function\n";
        "from L.Base use ℕ\nfrom L.B use fa\nfrom L use fb\nabbrev pub also : ℕ\nalso = fa\nabbrev pub through : ℕ\nthrough = fb\n".to_string(),
        "from L.Base use ℕ\nfrom L.B use function\nabbrev pub through : ℕ\nthrough = function\n"
        "from L.Base use ℕ\nfrom L.D use function\nabbrev pub through : ℕ\nthrough = function\n";
        "from L.Base use ℕ\nfrom L.D use function\nuse L as Root\nabbrev pub through : ℕ\nthrough = function\n".to_string(),
        "from L.Base use ℕ\nfrom L.D use other\nabbrev pub through : ℕ\nthrough = other\n"
        "from L.Base use ℕ\nuse L.A as A\nfrom L use function\nabbrev pub also : ℕ\nalso = A.function\nabbrev pub through : ℕ\nthrough = function\n".to_string(),
        "from L.Base use ℕ\nuse L.A as A\nfrom L.B use function\nabbrev pub also : ℕ\nalso = A.function\nabbrev pub through : ℕ\nthrough = function\n".to_string(),
        "from L.Base use ℕ\nuse L.A as A\nuse L.B as B\nabbrev pub through : ℕ\nthrough = B.function\n\nabbrev pub by-a : ℕ\nby-a = A.function\n".to_string(),
        "from L.Base use ℕ\nuse L.B.Kid as B\nabbrev pub through : ℕ\nthrough = B.through\n"
        "from L.C use also, through\nuse L as X\n",
        "from L.C use through\nfrom L.A use function\nuse L as X\n",
        "from L.C use through\nfrom L.D use function\n",
        "from L.C use through\nfrom L.D use other\n",
        "from L.C use through\nuse L as X\n",
        "from L.C use through\nuse L as X\n",
        "from L.C use through\nuse L as X\n",
        "from L.C use through\nuse L.B as X\n",
        "fst : {A B : Type 0} → A × B → A\nfst p = p.0\n\nfirst : Pick true → ℕ\nfirst p = fst p\n",
        "Fun : Type 0\nFun = ℕ → ℕ\n\nimp : ℕ → Fun\nimp {x = a} zero = zero\nimp {x = a} (suc b) = b\n",
        "Fun : Type 0\nFun = ℕ → ℕ\n\nrecord R : Type 0 where\n  f : ℕ\n\nRR : Type 0\nRR = R\n\n\
        "function",
        "infixr 5 ◌∷◌\ndata List : Type 0 where\n  [] : List\n  ◌∷◌ : ℕ → List → List\n\nkeep : List → List\nkeep xs = xs\n\nt : (keep ({list}) ≡ {list}) × ℕ\nt = (refl , ?)\n"
        "infixr 5 ◌∷◌\ndata List : Type 0 where\n  [] : List\n  ◌∷◌ : ℕ → List → List\n\nkeep : List → List\nkeep xs = xs\n\nt : keep ({list}) ≡ {list}\nt = refl\n"
        "infixr 5 ◌∷◌\ndata List : Type 0 where\n  [] : List\n  ◌∷◌ : ℕ → List → List\n\nkeep : List → List\nkeep xs = xs\n\nt : keep ({}) ≡ {}\nt = refl\n",
        "L",
        "L".to_string(),
        "L".to_string(),
        "L".to_string(),
        "L".to_string(),
        "L.B",
        "L.B".to_string(),
        "L.B".to_string(),
        "L.B".to_string(),
        "L.B.Kid".to_string(),
        "L.C".to_string(),
        "L.C".to_string(),
        "L.C".to_string(),
        "L.C".to_string(),
        "L.C".to_string(),
        "L.C".to_string(),
        "L.C".to_string(),
        "L.C".to_string(),
        "L.C".to_string(),
        "L.D".to_string(),
        "L.D".to_string(),
        "L.D".to_string(),
        "L.D".to_string(),
        "L.F".to_string(),
        "N".to_string(),
        "N".to_string(),
        "N".to_string(),
        "N".to_string(),
        "n2 : ℕ\nn2 = {two}\n\nn4 : ℕ\nn4 = {four}\n\n\
        "open",
        "P : ℕ ≡ ℕ\nP = refl\n\nup : (i : 𝕀) → P i\nup i = vin i zero zero\n\ndown : (i : 𝕀) → P i → ℕ\ndown i x = vproj i x zero\n",
        "package.in",
        "pred : ℕ → ℕ\npred zero = zero\npred (suc n) = n\n\nsame : pred (double (twice zero)) ≡ pred (double zero)\nunfolding pred\nsame = refl\n",
        "pub mod Base\nmod B\npub mod C\nunfoldable pub from L.B use fb\n".to_string(),
        "pub mod Base\npub mod A\nmod B\npub mod C\npub mod D\n",
        "pub mod Base\npub mod A\nmod B\npub mod C\npub mod D\nunfoldable pub from L.B use function\n"
        "pub mod Base\npub mod A\npub mod B\npub mod C\npub mod D\npub mod E\n".to_string(),
        "pub mod Base\npub mod A\npub mod B\npub mod C\npub mod D\npub mod E\npub mod F\n"
        "pub mod Kid\nfrom L.Base use ℕ, zero, suc\nunfoldable function : ℕ\nfunction = suc (suc zero)\n",
        "record Two : Type 0 where\n  a : Bool\n  b : Bool\n\nbroken : Bool\nbroken = zero\n\nr : Two\nr = record { a = broken ; b = zero }\n",
        "snd : ℕ → ℕ → ℕ\nsnd a b = b\n\nsame : snd zero (twice zero) ≡ snd (suc zero) zero\nsame = refl\n",
        "t : F\nt = λ n. n\n",
        "t : Two zero zero → Two T T\nt x = x\n",
        "third",
        "this face is `dbl 1`, but the earlier face on `i = 0` is `2` there",
        "this tube starts with `dbl 2` (at `j = 0`), but the cap is `4` there",
        "through",
        "through",
        "through",
        "through",
        "Two : Type 0\nTwo = Bool\n\nrecord R : Type 0 where\n  first-field : Two\n  second-field : Two\n\nboth : R\nboth = record { first-field = true ; second-field = false }\n",
        "Two : Type 0\nTwo = ℕ × ℕ\n\nNat : Type 0\nNat = ℕ\n\ndata Void : Type 0 where\n\nNo : Type 0\nNo = Void\n\n\
        "two : ℕ → ℕ → ℕ\ntwo a b = a\n\nr : (u0 : ℕ) → {levels}u40 ≡ u40{}\nr u = {}refl{}\n",
        "unfoldable pub from L.B use function as other\n".to_string(),
        "unfoldable pub from L.B use function\n".to_string(),
        "unfoldable pub from L.B use function\n".to_string(),
        "unfoldable pub from L.B use function\n".to_string(),
        "unfolding A.function function\n",
        "unfolding A.function X.function\n",
        "unfolding function\n",
        "unfolding G.Public.function\n",
        "unfolding other\n",
        "unfolding X.-f\n",
        "unfolding X.function\n  Y.function\n",
        "unfolding X.function\n",
        "unfolding X.function\n",
        "unfolding X.function\n",
        "unfolding X.function\n",
        "unfolding X.function\n",
        "use L.A as X\nfrom L.B use function\nfrom L.D use function\n",
        "use L.A as X\nfrom L.D use function\nfrom L.B use function\n",
        "use L.A\nfrom L.C use through\n",
        "use L.A\nfrom L.C use through\n",
        "use L.A\nfrom L.C use through\n",
        "use L.A\nfrom L.C use through\nuse L.B as X\n",
        "use L.A\nuse L.B\n",
        "use L.B as X\nuse L.A as X1\n",
        "use L.Q as X\nfrom L.P use fa\n",
        "X.function",
        "{:?} {:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{beginning}"
        "{behind}"
        "{entry}"
        "{h:?}"
        "{h:?}"
        "{h:?}"
        "{h:?}"
        "{h:?}"
        "{h:?}"
        "{h:?}"
        "{h:?}"
        "{h:?}"
        "{h:?}"
        "{h:?}"
        "{h:?}"
        "{h:?}"
        "{h:?}"
        "{h:?}"
        "{h:?}"
        "{h:?}"
        "{h:?}"
        "{h:?}"
        "{h:?}"
        "{h:?}"
        "{h:?}"
        "{h:?}"
        "{h:?}"
        "{h:?}"
        "{h:?}"
        "{h:?}"
        "{h:?}"
        "{h:?}"
        "{h:?}"
        "{h:?}"
        "{h:?}"
        "{h:?}"
        "{h:?}"
        "{h:?}"
        "{h:?}"
        "{HEAVY}bad : pick zero (big 18) ≡ suc (big 18)\nbad = refl\n"
        "{HEAVY}data D : ℕ → ℕ → Type 0 where\n  d : (a b : ℕ) → D a b\n\nmk : (a b : ℕ) → D a b\nmk a b = d a b\n\n\
        "{HEAVY}data P : ℕ → Type 0 where\n\nabbrev heavy : ℕ → ℕ\nheavy zero = big 18\nheavy (suc n) = zero\n\n\
        "{HEAVY}data P : ℕ → ℕ → Type 0 where\n  p : (a b : ℕ) → P a b\n\nshut : ℕ → ℕ\nshut n = n\n\nabbrev via : ℕ → ℕ\nvia n = shut n\n\n\
        "{HEAVY}data T : Type 0 where\n  leaf : T\n  node : T → T → T\n  tag : ℕ → T → T\n\nabbrev outer : ℕ → T\nouter x = {lets}tag x a20\n\nt : outer (pick flag' (big 17)) ≡ outer (pick flag' (big 18))\nt = refl\n"
        "{HEAVY}data T : Type 0 where\n  leaf : T\n  node : T → T → T\n\nabbrev grow : ℕ → T → T\ngrow zero t = t\ngrow (suc n) t = grow n (node t t)\n\nabbrev grow' : ℕ → T → T\ngrow' zero t = node t leaf\ngrow' (suc n) t = grow' n (node t t)\n\ndata Two : Type 0 where\n  two : ℕ → ℕ → Two\n\nf : T → ℕ\nf t = zero\n\nabbrev hA : ℕ\nhA = f (grow 20 leaf)\n\nabbrev hB : ℕ\nhB = f (grow' 20 leaf)\n\nt : two hA zero ≡ two hB zero\nt = refl\n"
        "{HEAVY}data T : Type 0 where\n  leaf : T\n  node : T → T → T\n\nabbrev grow : ℕ → T → T\ngrow zero t = t\ngrow (suc n) t = grow n (node t t)\n\nabbrev pickT : ℕ → T → ℕ\npickT zero t = zero\npickT (suc n) t = zero\n\nabbrev keep : T → ℕ → ℕ\nkeep leaf n = zero\nkeep (node a b) n = pickT n a\n\nt : keep (grow 20 leaf) flag' ≡ zero\nt = refl\n"
        "{HEAVY}data Two : Type 0 where\n  two : ℕ → ℕ → Two\n\nabbrev both : ℕ → Two\nboth zero = two zero zero\nboth (suc n) = two zero zero\n\nis : (x y : Two) → x ≡ y → ℕ\nis x y p = zero\n\nt : ℕ\nt = is (both (pick program (big 18))) (two (suc zero) _) refl\n"
        "{HEAVY}data Two : Type 0 where\n  two : ℕ → ℕ → Two\n\nabbrev both : ℕ → Two\nboth zero = two zero zero\nboth (suc n) = two zero zero\n\nis : (x y : Two) → x ≡ y → ℕ\nis x y p = zero\n\nt : ℕ\nt = is (both (pick program (big 18))) (two zero _) refl\n"
        "{HEAVY}data Two : Type 0 where\n  two : ℕ → ℕ → Two\n\nabbrev both : ℕ → Two\nboth zero = two zero zero\nboth (suc n) = two zero zero\n\nis : (x y : Two) → x ≡ y → ℕ\nis x y p = zero\n\nt : ℕ\nt = is (both (unfold double in pick program (big 18))) (two zero _) refl\n"
        "{help:?}"
        "{help:?}"
        "{lines:#?}"
        "{lines:#?}"
        "{lines:#?}"
        "{lines:#?}"
        "{lines:#?}"
        "{lines:#?}"
        "{lines:#?}"
        "{lines:#?}"
        "{lines:#?}"
        "{line}"
        "{no_child}"
        "{note}"
        "{PRE}{HEAVY}r : Bool × (ℕ → Bool × (Bool × big 30 ≡ suc (big 30)))\nr = (zero , λ n. (zero , (zero , refl)))\n"
        "{PRE}{HEAVY}t : (n : ℕ) → n ≡ double zero → big (big (big (suc (suc zero)))) ≡ n → n ≡ zero\nt n e p = cc\n"
        "{PRIVATE}{KNOWS_OF_NONE}. Each of the others gets one from a `use` line that brings the definition itself in from its own module, where "
        "{refused}"
        "{said}"
        "{said}"
        "{SEARCHED}boxed : (n : ℕ) → Box (Spec behind n)\nboxed n = simp (plus-zero) (box refl)\n"
        "{SEARCHED}by-search : (n : ℕ) → Spec flag n\nby-search n = search (plus-zero)\n\n\
        "{SEARCHED}by-simp : (n : ℕ) → Spec flag n\nby-simp n = simp (plus-zero) refl\n\n\
        "{SEARCHED}plain : (n : ℕ) → n ≡ n\nplain n = simp (plus-zero) refl\n\n\
        "{SEARCHED}still : (n m : ℕ) → Spec flag n × (n ≡ m)\nstill n m = search (plus-zero)\n"
        "{stopped}"
        "{whole}\n{quoted:?}"
        "{words}"
        "{words}"
        "{words}"
        "{words}"
        "{words}"
        "{}",
        "{}",
        "{}",
        &dashed,
        &format!("  {line}\n"),
        &format!("{line}\n"),
        &format!("{line}\n"),
        &format!("{via}use G.Public as X\n"),
        &held,
        &held,
        &of_two,
        &passed_on,
        &private_definition,
        &private_module,
        &renamed,
        &two_pass,
        &two_passers,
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
        ("", "", "P (after k (none k))"),
        ("a", "pick flag' (big 18) ≡ zero"),
        ("A.B", over("A.Sub", "B")),
        ("A.Sub", sub("B")),
        ("ajar (shut n) ≡ zero", "search", HelpOutcome::StillRefused),
        ("ajar n ≡ zero", "simp e", HelpOutcome::Admitted),
        ("app", "Fun"),
        ("at _ (let a : P zero = search in zero)", 1),
        ("b", "suc (pick flag' (big 18)) ≡ suc zero"),
        ("bare", "ExpectedFunctionType", "Fun"),
        ("Bool × ℕ × Bool", "(true , true , false)", &["true"], 0),
        ("Bool × ℕ × Bool", "(zero , ? , true)", &["zero"], 1),
        ("Both", "four = refl ; two = refl", 2),
        ("by-cc", EK::NoProofFound, "double", "unfolding double"),
        ("by-search", EK::NoProofFound, "flag", "unfolding flag"),
        ("c", "pick program (big 18) ≡ zero"),
        ("d", "pick flag' (big 17) ≡ pick flag' (big 18)"),
        ("eta", HelpOutcome::Admitted),
        ("f", "ExpectedRecord", "Two", "unfolding F Two"),
        ("far n", "simp e", HelpOutcome::Admitted),
        ("Fine", "first = lit tt ; second = zero", &["`Bool`"]),
        ("fst", "ExpectedRecord", "Two"),
        ("g", "ExpectedDataType", "Nat", "unfolding G Nat"),
        ("get", "RR"),
        ("inferred", "ExpectedDataType", "Nat"),
        ("L", "pub mod Base\nmod A\nmod B\npub mod C\nunfoldable pub from L.A use fa\nunfoldable pub from L.B use fb\n"),
        ("L", "pub mod Base\npub mod R\npub mod P\n"),
        ("L.A", "from L.Base use ℕ, zero, suc\nunfoldable pub fa : ℕ\nfa = suc zero\n"),
        ("L.A", function("suc zero")),
        ("L.B", "from L.Base use ℕ, zero, suc\nunfoldable pub fb : ℕ\nfb = suc (suc zero)\n"),
        ("L.B", function("suc (suc zero)")),
        ("L.Base", base.to_string()),
        ("L.Base", two_functions()["L.Base"].as_str()),
        ("L.Base", two_functions()["L.Base"].as_str()),
        ("L.C", "from L.Base use ℕ\nfrom L use fa, fb\nabbrev pub also : ℕ\nalso = fa\nabbrev pub through : ℕ\nthrough = fb\n"),
        ("L.D", "pub from L.B use function\n".to_string()),
        ("L.P", "pub mod M\nfrom L.Base use ℕ, zero\nunfoldable from L.R.Q use function\npub other : ℕ\nother = zero\n"),
        ("L.P", "unfoldable pub from L.B use fa\n"),
        ("L.Q", "unfoldable pub from L.B use fb\n"),
        ("L.R", "mod B\npub mod Q\npub mod C\n"),
        ("L.R.B", "from L.Base use ℕ, zero, suc\nunfoldable pub function : ℕ\nfunction = suc (suc zero)\n"),
        ("L.R.C", "from L.Base use ℕ\nfrom L.R.B use function\nfrom L.P use other\nabbrev pub through : ℕ\nthrough = function\n"),
        ("L.R.Q", "unfoldable pub from L.R.B use function\n"),
        ("Late", "four = refl ; first = lit tt", 2),
        ("left", "Pick"),
        ("let a : Bool = search in zero", 1),
        ("let a : P zero × Bool = (search , zero) in zero", 2),
        ("lib.Th", "pub from A.Sub use B\n".to_string()),
        ("more", "ExpectedFunctionType", "Fun"),
        ("N.Sub", sub("N")),
        ("N.Top", over("N.Sub", "N")),
        ("no-path", EK::RewriteNeedsPath, "flag", "unfolding flag"),
        ("onefold", HelpOutcome::Admitted),
        ("open' own", terms, Some("L.A.open' L.A.member")),
        ("open' shut", terms, None),
        ("open'", terms, Some("L.A.open'")),
        ("open'", types, Some("L.A.open'")),
        ("out", "ExpectedDataType", "No"),
        ("P (big 4) → Q flag' → ℕ", "t a b = take' a b", StillRefused),
        ("P zero → Q flag' → ℕ", "t a b = take a b", Admitted),
        ("package", "pub mod A\npub mod B\n"),
        ("package", "pub mod Base\nmod «open»\npub mod C\n"),
        ("package", "pub mod «open»\npub mod Up\n"),
        ("package.Base", base),
        ("package.open", "pub data One : Type 0 where\n  one : One\n"),
        ("pred", "ExpectedDataType", "Nat"),
        ("r : ℕ\nr = g (lit tt)\n", &[EK::TypeMismatch][..]),
        ("same", "Fun"),
        ("shut n ≡ zero", "cc", HelpOutcome::MayNot),
        ("shut n ≡ zero", "rw e", HelpOutcome::MayNot),
        ("shut n ≡ zero", "search", HelpOutcome::MayNot),
        ("shut", types, None),
        ("stated", "ExpectedDataType", "Nat"),
        ("Three", "a = true ; b = zero ; c = zero", &["zero"], 0),
        ("Three", "a = zero ; b = ? ; c = true", &["zero"], 1),
        ("tubes", "line", "unfolding line", None),
        ("Two", "four = refl ; flag = true", 1),
        ("Two", "four = refl ; flag = zero", 2),
        ("use deep.B as X1", "unfolding mid.P.own X1.function")
        ("use L.A\n", "A.function", "A", "unfolding A.function"),
        ("use L.E as Q\n", "mod _ (Q : ℕ) where\n", "L.B.function"),
        ("use L.E as Q\nfrom L.C use through\n", "", "Q.BB.function"),
        ("use mid.P as X", "unfolding mid.P.own X.function")
        ("wrong", HelpOutcome::StillRefused),
        (&["use L.A as X1".to_string()][..], "unfolding X1.function")
        (&["use L.B as X".to_string()][..], "unfolding X.function")
        (&h.outcome, added(h)),
        (&h.outcome, h.line.as_deref()),
        (&h.outcome, h.line.as_deref()),
        (&h.outcome, h.line.as_deref()),
        (&h.outcome, h.line.as_deref()),
        (&h.outcome, h.line.as_deref()),
        (&h.outcome, h.line.as_deref()),
        (&h.outcome, h.line.as_deref()),
        (&h.outcome, h.line.as_deref()),
        (&h.outcome, h.line.as_deref()),
        (&h.outcome, h.line.as_deref()),
        (&h.outcome, h.line.as_deref()),
        (&h.outcome, h.line.as_deref()),
        (&h.outcome, h.line.as_deref()),
        (&h.outcome, h.line.as_deref()),
        (&h.outcome, h.line.as_deref()),
        (&h.outcome, h.line.as_deref(), &h.with_use_lines),
        (&h.outcome, h.line.as_deref(), &h.with_use_lines),
        (&h.outcome, h.line.as_deref(), &h.with_use_lines),
        (&h.outcome, h.line.as_deref(), &h.with_use_lines),
        (&h.outcome, h.line.as_deref(), &h.with_use_lines, &h.no_use_line[..]),
        (&h.outcome, h.runs),
        (&h.outcome, h.runs),
        (&h.outcome, h.runs),
        (&h.outcome, h.runs, added(h)),
        (&h.outcome, h.runs, h.line.as_deref()),
        (&h.outcome, h.runs, h.line.as_deref()),
        (&h.outcome, h.runs, h.line.as_deref()),
        (&h.outcome, h.runs, h.line.as_deref()),
        (&h.outcome, h.runs, h.line.as_deref()),
        (&h.outcome, h.runs, h.refused_alike),
        (&h.outcome, h.runs, h.refused_alike),
        (&h.with_use_lines, &h.no_use_line[..]),
        (&HelpOutcome::Admitted, 1, Some("unfolding flag'")),
        (&HelpOutcome::Admitted, 1, Some("unfolding flag'")),
        (&HelpOutcome::Admitted, 1, Some("unfolding Q.function")),
        (&HelpOutcome::Admitted, 2, Some("unfolding behind flag")),
        (&HelpOutcome::Admitted, 2, vec!["twice", "snd"]),
        (&HelpOutcome::Admitted, None),
        (&HelpOutcome::Admitted, None, &None),
        (&HelpOutcome::Admitted, None, &None),
        (&HelpOutcome::Admitted, Some("unfolding Choose flag")),
        (&HelpOutcome::Admitted, Some("unfolding f")),
        (&HelpOutcome::Admitted, Some("unfolding keep")),
        (&HelpOutcome::Admitted, Some("unfolding pred twice")),
        (&HelpOutcome::Admitted, Some("unfolding shut"))
        (&HelpOutcome::Admitted, Some("unfolding Two")),
        (&HelpOutcome::Admitted, Some(line)),
        (&HelpOutcome::Admitted, Some(line)),
        (&HelpOutcome::Admitted, Some(line)),
        (&HelpOutcome::Admitted, Some(line)),
        (&HelpOutcome::Admitted, Some(line)),
        (&HelpOutcome::Admitted, Some(line), &None),
        (&HelpOutcome::Admitted, Some(line), &None),
        (&HelpOutcome::Admitted, TRIAL_RUNS),
        (&HelpOutcome::Admitted, vec!["twice"]),
        (&HelpOutcome::HolesLeft, Some("unfolding Pick flag")),
        (&HelpOutcome::MayNot, 0, None),
        (&HelpOutcome::StillRefused, 1),
        (&HelpOutcome::StillRefused, 1, true),
        (&HelpOutcome::StillRefused, 1, true),
        (&HelpOutcome::StillRefused, None),
        (&HelpOutcome::StillRefused, Some("unfolding L.B.function")),
        (&HelpOutcome::StillRefused, TRIAL_RUNS),
        (&None, &[format!("{PRIVATE}{KNOWS_OF_NONE}")][..]),
        (&private_module, "from L.C use through\n", format!("{PRIVATE}{KNOWS_OF_NONE}")),
        (1, 1),
        (1, false, "L.A.Two")
        (1..400)
        (asked(d).join(" "), sealed(d), line)
        (d.notes.iter())
        (d.notes.iter()).any(|(_, n)| n
        (d.notes.iter()).any(|(_, n)| n.contains(
        (d.notes.iter()).any(|(_, n)| n.contains("was refused too. That run had `L.B.function` unfolded too.")
        (d.notes.iter()).any(|(_, n)| n.contains(line)
        (d.status, &told[..]),
        (d.status, d.errors.len()),
        (decl(&c, "t").notes.iter()).any(|(_, n)| n.contains("With `use package.L as X` added")),
        (errors.len(), errors.iter().any(|e| e.limit.is_some()))
        (face, "i ", "Far k"),
        (face, "i ", "P (after k (none k))"),
        (h.line.as_deref(), &h.with_use_lines, h.no_use_line.len()),
        (h.line.as_deref(), h.no_use_line.len()),
        (modules.iter().map(|(n, s)| (n.to_string(), s.to_string())))
        (None, &None, 1),
        (passed, types, "`L.open'` does: name that"),
        (public, matched, TOLD),
        (Some("unfolding G.Public.function"), 0),
        (Some("unfolding G.Public.function".to_string()), None)
        (Status::Rejected, &[EK::NotStructural][..]),
        (Status::Skipped, 1),
        (t.uses.as_slice(), t.line.as_str()),
        (THROUGH.to_string(), "through", "", "X1"),
        (u.uses.as_slice(), u.line.as_str()),
        (with.uses.as_slice(), with.line.as_str()),
        (with.uses.join("; ").as_str(), with.line.as_str()),
        (with.uses.join("; ").as_str(), with.line.as_str()),
        (with_lines, entries),
        (with_lines, entries),
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        ) -> Result<crate::build::Node, Refusal> {
        ) -> Result<String, Refusal> {
        ))
        )),
        )),
        )),
        )),
        ));
        ));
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
        )]
        .asks_still
        .clone();
        .collect()
        .collect()
        .collect()
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .expect("the file is stopped")
        .expect("the help's note");
        .filter_map(|r| match r {
        .find(|n| n.contains("Added: "))
        .find_map(|(_, note)| note.split_once("That run's refusal: "))
        .into_iter()
        .into_iter()
        .into_iter()
        .into_owned();
        .iter()
        .iter()
        .iter()
        .map(|(_, quoted)| quoted);
        .map(|(n, s)| (n.to_string(), s.to_string()))
        .map(|(n, s)| (n.to_string(), s.to_string()))
        .map(|(n, s)| (n.to_string(), s.to_string()))
        .map(|a| a.declared_as.as_deref())
        .map(|a| a.declared_as.as_deref().unwrap())
        .map(|a| a.declared_as.as_deref().unwrap())
        .map(|k| format!("T{k}"))
        .map(|k| match k + 1 == n {
        .map(|k| match k {
        .position(|line| line.starts_with("  `keep` does not unfold here: if the body needs it, "));
        .position(|line| line.starts_with("  expected type "));
        .rev()
        .stopped
        .unwrap_or_else(|| panic!("no help for {}: {:?}", d.name, d.errors))
        .with_use_lines
        .words()
        // (`first` is read first, and fails first: the order is the text's all the same)
        // (a failure between two refusals has its place between them)
        // (a tuple within a tuple: its wrong components are listed where they stand)
        // (an error's summary begins with the refusal's own sentence, as it did)
        // (by its own path, if no line names its module)
        // (each comparison that waited and failed is told, with no refusal beside them)
        // (fields are checked in the order in which they are declared: here `lit tt` is read first, and stands later in the text)
        // (no module can pass on what is not `pub`, so nothing is said of that)
        // (nor a normal form that the clause could not quote whole: `a_long_normal_form_is_told_by_its_beginning_after_the_refusals_own_sentence`)
        // (nowhere in the sentence does the library's name stand raw)
        // (only one of the two has the `where` function: the place decides, not the header)
        // (that is all: nothing is said of a `use` line that could be written)
        // (the `mod M` line of `L.P` wants the child's text to be there)
        // (the control)
        // (the control: alone, the refusal asks for `double`)
        // (the fields are read in the order in which they are declared, whatever the order of the text)
        // (the note's list: each as it is written here, then its whole name)
        // (the second refusal has sides to compute too: as the change first landed, they took the place of the first one's, and the first asked
        // (under a variable: a closed side may take more steps)
        // (Were `p` read, its `rfl` would take `n` to be `suc zero`, and `r` would be refused for that. Neither is read, since `n` is not known.)
        // (Were the second component read, its `rfl` would take `n` to be `suc zero`, and the third would be refused for that. Neither is read, since
        // (what the two compute to is told where that says more than the sentence does)
        // (with the run that says where it stopped)
        // for nothing)
        // in a function by clauses each is told, through all the clauses
        // one whose text lies within a refusal's is not told: `tt` fails late, and the call that holds it is refused at once
        // their types hang on the first, which is wrong.)
        // two at one place are told once: the comparison at `p` comes to two, and both fail
        [
        [
        ["after", "after.@unfolding"].map(|n| {
        ["keep", "o0", "o1", "o2"],
        ["unfolding X.fb\n", "unfolding fa\n"],
        [("mid.P", "X"), ("deep.B", "X1")].map(|(m, under)| (m.to_string(), under.to_string())),
        [format!(
        ]
        ]
        ] {
        ],
        a_run_in_the_same_words(&c);
        abbrev Alias : ℕ → Type 0\nAlias n = Fam n\n\n"
        abbrev F : ℕ → Type 0\nF zero = ℕ → ℕ\nF (suc n) = ℕ\n\n\
        abbrev Fam : ℕ → Type 0\nFam zero = {WIDE}\nFam (suc n) = {WIDE}\n\n\
        abbrev Leaf : Type 0\n\
        abbrev Leaf : Type 0\nLeaf = (x : ℕ) → x ≡ x\n\nabbrev two : ℕ\ntwo = suc (suc zero)\n\n\
        abbrev Long : Type 0\nLong = {WIDE}\n\n\
        abbrev ltb : ℕ → ℕ → Bool\nltb _ zero = false\nltb zero (suc _) = true\nltb (suc a) (suc b) = ltb a b\n\n\
        abbrev ltb : ℕ → ℕ → Bool\nltb _ zero = false\nltb zero (suc _) = true\nltb (suc a) (suc b) = ltb a b\n\n\
        abbrev ltb : ℕ → ℕ → Bool\nltb _ zero = false\nltb zero (suc _) = true\nltb (suc a) (suc b) = ltb a b\n\n\
        abbrev ltb : ℕ → ℕ → Bool\nltb _ zero = false\nltb zero (suc _) = true\nltb (suc a) (suc b) = ltb a b\n\n\
        abbrev mutual\n  dE : (n : ℕ) → (z : F n) → E n z → ℕ\n  dE n z (e0 n' z') = zero\n  \
        abbrev pty2 : (m : ℕ) → (ℕ → ℕ) → F (sel2 m)\npty2 zero g = g\npty2 (suc m) g = zero\n\n\
        abbrev sel2 : ℕ → ℕ\nsel2 zero = zero\nsel2 (suc m) = suc zero\n\n\
        abbrev Short : Type 0\nShort = (x : ℕ) → x ≡ x\n\n\
        abbrev T : Bool → Type 0\nT true = Prim.Unit\nT false = Empty\n\n\
        abbrev T : Bool → Type 0\nT true = Prim.Unit\nT false = Empty\n\n\
        abbrev T : Bool → Type 0\nT true = Prim.Unit\nT false = Empty\n\n\
        abbrev T : Bool → Type 0\nT true = Prim.Unit\nT false = Empty\n\n\
        added,
        antt_terms::with_large_stack(move |stack| {
        antt_terms::with_large_stack(move |stack| {
        antt_terms::with_large_stack(move |stack| {
        antt_terms::with_large_stack(move |stack| {
        antt_terms::with_large_stack(move |stack| {
        antt_terms::with_large_stack(move |stack| {
        antt_terms::with_large_stack(move |stack| {
        antt_terms::with_large_stack(move |stack| {
        antt_terms::with_large_stack(move |stack| {
        antt_terms::with_large_stack(move |stack| {
        antt_terms::with_large_stack(move |stack| {
        antt_terms::with_large_stack(move |stack| {
        antt_terms::with_large_stack(move |stack| {
        antt_terms::with_large_stack(move |stack| {
        antt_terms::with_large_stack(move |stack| {
        antt_terms::with_large_stack(move |stack| {
        antt_terms::with_large_stack(move |stack| {
        apart_at: None,
        as_declared: false,
        asked(d).is_empty() && d.unfolding_help.is_none(),
        asked(d).len() < 2 && !d.errors[0].words().contains("`o0`"),
        asks_still: Vec::new(),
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
        assert!(!bare.contains("package"), "{:?}", h.no_use_line);
        assert!(c.stopped.is_none(), "{what}: {:?}", c.stopped);
        assert!(computed || !body.contains("take'"), "{words}");
        assert!(d.errors[0].limit.is_none(), "{:?}", d.errors);
        assert!(d.errors[0].words().contains("`both` does not unfold here"));
        assert!(d.errors[0].words().contains('?'), "{line}: {:?}", d.errors);
        assert!(e.lines(0)[0].starts_with(first), "{:#?}", e.lines(0));
        assert!(h.no_use_line[0].starts_with(begins), "{:?}", h.no_use_line);
        assert!(in_the_order_of_the_text, "{fields}: {:?}", d.errors);
        assert!(in_the_order_of_the_text, "{text}: {:?}", d.errors);
        assert!(said.contains(&named), "{what}: {said}");
        assert!(said.contains(told), "{said}");
        assert!(sides.is_none_or(|s| words.contains(s)), "{name}: {words}");
        assert!(words.contains("had to wait for a metavariable"), "{words}");
        assert!(words.contains("had to wait for a metavariable"), "{words}");
        assert!(words.starts_with(first), "{words}");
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
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!((&h.outcome, h.runs), (&HelpOutcome::Admitted, 1), "{h:?}");
        assert_eq!((&h.outcome, h.runs), (&HelpOutcome::Admitted, 1), "{h:?}");
        assert_eq!((&h.outcome, h.runs), (&outcome, 1), "{h:?}");
        assert_eq!(added(h), [waits_on], "{name}");
        assert_eq!(asked(d), ["both"], "{:?}", d.errors);
        assert_eq!(asked(d), ["double"], "{fields}: {:?}", d.errors);
        assert_eq!(asked(d), ["flag"], "{line}: {:?}", d.errors);
        assert_eq!(asked(d), ["flag"], "{name}: {:?}", d.errors);
        assert_eq!(asked(d), ["flag'"], "{:?}", d.errors);
        assert_eq!(asked(d), ["flag'"], "{name}: {:?}", d.errors);
        assert_eq!(asked(d), ["sealed"], "{:?}", d.errors);
        assert_eq!(asked(d), [on], "{:?}", d.errors);
        assert_eq!(asked(d), [on], "{:?}", d.errors);
        assert_eq!(asked(d), [on], "{:?}", d.errors);
        assert_eq!(asked(d), [on], "{name}: {:?}", d.errors);
        assert_eq!(asked(d), [on], "{name}: {:?}", d.errors);
        assert_eq!(asked(d), [waits_on], "{name}: {:?}", d.errors);
        assert_eq!(asked(decl(&c, name)), ["P"], "{name}");
        assert_eq!(d.errors.len(), errors, "{value}: {:?}", d.errors);
        assert_eq!(d.errors[0].kind, kind, "{name}: {:?}", d.errors);
        assert_eq!(d.errors[0].kind.name(), kind, "{:?}", d.errors);
        assert_eq!(d.errors[0].kind.name(), kind, "{:?}", d.errors);
        assert_eq!(d.status, Status::Rejected);
        assert_eq!(d.status, Status::Rejected);
        assert_eq!(d.status, Status::Rejected);
        assert_eq!(d.status, Status::Rejected);
        assert_eq!(d.status, Status::Rejected);
        assert_eq!(d.status, Status::Rejected, "{body}");
        assert_eq!(d.status, Status::Rejected, "{declaration}");
        assert_eq!(d.status, Status::Rejected, "{declaration}");
        assert_eq!(d.status, Status::Rejected, "{line}");
        assert_eq!(d.status, Status::Rejected, "{name}");
        assert_eq!(d.status, Status::Rejected, "{name}");
        assert_eq!(d.status, Status::Rejected, "{name}");
        assert_eq!(d.status, Status::Rejected, "{name}");
        assert_eq!(d.status, Status::Rejected, "{name}");
        assert_eq!(d.status, Status::Rejected, "{name}");
        assert_eq!(d.status, Status::Rejected, "{uses}");
        assert_eq!(h.line, advised, "{h:?}");
        assert_eq!(h.line.as_deref(), Some(&*format!("unfolding {line} flag")));
        assert_eq!(h.line.as_deref(), Some(&*format!("unfolding {on}")));
        assert_eq!(h.line.as_deref(), Some(line));
        assert_eq!(h.line.as_deref(), Some(line));
        assert_eq!(h.no_use_line.len(), 1, "{h:?}");
        assert_eq!(h.outcome == HelpOutcome::Admitted, told, "{h:?}");
        assert_eq!(h.outcome, HelpOutcome::Admitted, "{h:?}");
        assert_eq!(h.outcome, outcome, "{goal} by {call}: {h:?}");
        assert_eq!(is, ought);
        assert_eq!(leads, outcome == HelpOutcome::Admitted, "{said}");
        assert_eq!(refused.status, Status::Rejected, "{what}");
        assert_eq!(said.contains("a module that passes it on"), told, "{said}");
        assert_eq!(said.contains("may not unfold"), !told, "{said}");
        assert_eq!(said.matches(hint).count(), 1, "{said}");
        assert_eq!(sealed(decl(&c, "t")).as_deref(), Some("A.f"));
        assert_eq!(shut == ["L.A.shut"], goal.contains("shut"), "{h:?}");
        assert_eq!(t_uses, u_uses, "{what}");
        assert_eq!(told, advised.is_some(), "{said}");
        assert_eq!(with.uses, [format!("use L.B as {under}")], "{uses}{block}");
        at("expected type `") < at("`keep` does not unfold here"),
        beginning.starts_with("module `«in»`: not found: `«in»` is no child of "),
        Begins(&'static str),
        behind.ends_with("The module `«open»` of `«package»` is written `package.«package».open`"),
        behind_package: false,
        big-number-one-hundred : ℕ\nbig-number-one-hundred = zero\n\n";
        both.insert(name.to_string(), private_definition[name].clone());
        by_one,
        check_at(modules, uses, "(suc zero)", line)
        check_with(
        check_with(
        check_with(
        check_with(
        check_with(
        check_with(
        check_with(
        check_with(
        check_with(
        check_with(app, "L.App", modules, CheckOptions::on(stack))
        check_with(app, "L.App", modules, CheckOptions::on(stack))
        check_with(text, "M", &mut MemoryModules(modules), opts)
        crate::report::HelpOutcome::Admitted,
        crate::report::HelpOutcome::StillRefused,
        crate::report::unfolding_help_text(&help(
        crate::report::unfolding_help_text(&help(
        crate::report::unfolding_help_text(&help(
        crate::session::THE_HELP_TAKES_NO_WHOLE_PATH.set(no_whole_path);
        crate::session::THE_HELP_TAKES_NO_WHOLE_PATH.set(true);
        crate::session::THE_HELP_TAKES_NO_WHOLE_PATH.set(true);
        crate::session::THE_HELP_TAKES_NO_WHOLE_PATH.set(true);
        crate::session::THE_HELP_TAKES_NO_WHOLE_PATH.set(true);
        d.errors
        d.errors
        d.errors
        d.errors
        d.errors,
        d.errors[0].kind.name(),
        d.errors[0].words()
        d.errors[0].words().contains("neither could be computed"),
        d.notes
        d.notes
        d.notes
        d.notes
        d.notes
        d.notes
        d.notes
        d.notes
        d.notes
        d.notes
        d.notes
        d.notes
        d.notes
        d.notes
        d.notes
        d.notes
        d.notes
        d.notes
        d.notes.iter().any(|(_, n)| n.contains("was refused too")),
        d.notes.iter().any(|(_, n)| n.contains(&said)),
        d.notes.iter().any(|(_, n)| n.contains(&told)),
        d.unfolding_help
        d.unfolding_help
        data Is (n : ℕ) : Type 0 where\n  is : P n → Is n\n\nat : {n : ℕ} (m : ℕ) → Is m → Is n\nat m h = is p\n\n";
        data Lt : ℕ → ℕ → Type 0 where\n  lit : {a b : ℕ} → T (ltb a b) → Lt a b\n\n\
        data Lt : ℕ → ℕ → Type 0 where\n  lit : {a b : ℕ} → T (ltb a b) → Lt a b\n\n\
        data Lt : ℕ → ℕ → Type 0 where\n  lit : {a b : ℕ} → T (ltb a b) → Lt a b\n\n\
        data Lt2 : ℕ → ℕ → Type 0 where\n  lit2 : {a b : ℕ} → P (T (ltb a b)) (T (ltb b a)) → Lt2 a b\n\n\
        data O : (n : ℕ) → F n → Type 0 where\n    o0 : (n : ℕ) (z : F n) → O n z\n    o1 : (n : ℕ) (z : F n) → E n z → O n z\n\n\
        data P (A B : Type 0) : Type 0 where\n  mk : A → B → P A B\n\n\
        data Wide : (a b c d e f g h : ℕ) → Type 0 where\n\n\
        dE n z (e1 z' o) = let m : ℕ = _ in let r : ℕ = dO (sel2 m) (pty2 m z') o in let e : Eq ℕ m (suc zero) = rfl in suc r\n  \
        decl(&bad, "t").errors
        decl(&bad, "t").errors[0]
        decl(&c, "t").errors
        decl(&c, "t").errors
        decl(&c, "t").errors
        decl(&c, "t").errors
        decl(&c, "t").errors
        decl(&c, "t").errors
        decl(&c, "t").errors
        decl(&c, "t").errors
        decl(&c, "t").errors
        decl(&c, "t").errors
        decl(&c, "t").errors
        decl(&c, "t").errors
        decl(&c, "t").errors
        decl(&c, "t").errors
        decl(&c, "t").errors
        decl(&c, "t").errors
        decl(&c, "t").errors
        decl(&c, "t").errors
        decl(&c, "t").errors
        decl(&c, "t").notes
        decl(&c, "t").notes
        decl(&c, "t").notes.iter().any(|(_, n)| n.contains(said)),
        decl(&c, "t").status,
        decl(&c, "t").status,
        decl(&c, "t").status,
        decl(&c, "t").status,
        decl(&c, "t").status,
        decl(&c, "t").status,
        decl(&c, "t").status,
        decl(&c, "t").status,
        decl(&c, "t").status,
        decl(&c, "t").status,
        decl(&c, "t").status,
        decl(&c, "t").status,
        decl(&c, "t").status,
        decl(&c, "t").status,
        decl(&c, "t").status,
        decl(&c, "t").status,
        decl(&c, "t").status,
        decl(&c, "t").status,
        decl(&done, "t").errors
        decl(&done, "t").status,
        decl(&helped, "four").unfolding_help.is_some()
        decl(&whole, "t").errors
        decl(&whole, "t").status,
        decl(&written, "t").errors
        decl(&written, "t").errors
        decl(&written, "t").errors
        decl(&written, "t").errors
        decl(&written, "t").status,
        decl(&written, "t").status,
        decl(&written, "t").status,
        decl(&written, "t").status,
        declared: declared.to_string(),
        declared_as: Some(definition.rsplit('.').next().unwrap().to_string()),
        definition: definition.to_string(),
        dO : (n : ℕ) → (z : F n) → O n z → ℕ\n  dO n z (o0 n' z') = zero\n  dO n z (o1 n' z' x) = suc (dE n' z' x)\n",
        else {
        entry.ends_with(
        fn build<'t>(
        fn children(&self, name: &str) -> Option<Vec<crate::session::Child>> {
        fn describe(&self) -> String {
        fn format(
        fn module(&self, name: &str) -> Result<PluginModule, String> {
        fn root(&self) -> &str {
        for (error, told) in d.errors.iter().zip(told) {
        for (module, text) in [
        for (text, options) in [(&text, CheckOptions::under(limits)), (&short, unhelped)] {
        for name in ["t", "u"] {
        format!(
        format!(
        format!(
        format!(
        format!("from L.Base use ℕ, zero, suc\nunfoldable pub function : ℕ\nfunction = {body}\n")
        format!("t : Two (suc zero) through\n{line}t = two (suc zero) (suc (suc zero))\n")
        format!("{families}take' : {{n : ℕ}} → P (pick n (big 4)) → Q n → ℕ\ntake' a b = zero\n\n");
        format!("{PRE}{HEAVY}sealed : ℕ\nsealed = big 30\n\nw : sealed ≡ suc (big 30)\nw = refl\n");
        format!("{} ∷ []", numbers.join(" ∷ "))
        found_no_proof: false,
        g : Lt (suc (suc zero)) (suc zero) → Bool\ng _ = true\n\n";
        h.line.as_deref(),
        help(d).outcome,
        help(decl(&c, "t")).no_use_line,
        help.outcome,
        help.outcome,
        HelpOutcome::HolesLeft,
        if let Some(kid) = kid {
        Is(&'static str),
        leads_to: Vec::new(),
        Leaf = (first-argument-of-the-leaf : ℕ) (second-argument-of-the-leaf : ℕ) (third-argument-of-the-leaf : ℕ) (fourth-argument-of-the-leaf : ℕ) → Wide first-argument-of-the-leaf second-argument-of-the-leaf third-argument-of-the-leaf fourth-argument-of-the-leaf zero zero zero zero\n\n\
        led.leads_to = vec![asked("L.B.f", written)];
        left_out: false,
        let (c, whole) = (run(&text), format!("{PRE}{text}"));
        let (c, whole) = (run(&text), format!("{PRE}{text}"));
        let (said, h) = (d.errors[0].words(), help(d));
        let (Some((t_uses, t_line)), Some((u_uses, u_line))) = (lines(&c, "t"), lines(&c, "u"))
        let (words, plain) = (d.errors[0].words(), d.errors[0].plain_words());
        let [t, u, v] = lines;
        let advised = advised.map(|names| format!("unfolding {names}"));
        let at = |line: &str| {
        let at = |line: &str| {
        let at = |more: &str, line: &str| {
        let bare = h.no_use_line[0].replace("«package»", "");
        let both = [("A", far), ("B", near)].map(|it| (it.0.to_string(), it.1.to_string()));
        let c = "from L.Base use ℕ\nuse L.F\nabbrev pub through : ℕ\nthrough = F.function\n";
        let c = antt_terms::with_large_stack(move |stack| {
        let c = at(
        let c = at(
        let c = at("");
        let c = at("");
        let c = at("", "");
        let c = at(&format!("{pad}{line}\n"));
        let c = at(&format!("{pad}{line}\n"));
        let c = at(&modules, "", ["", ""]);
        let c = check(modules, uses, "");
        let c = check(text(""));
        let c = check(text(&format!("{line}\n")));
        let c = check_file_with(&text, CheckOptions::under(limits));
        let c = check_file_with(&text, CheckOptions::under(limits));
        let c = check_with(text, "M", &mut both, CheckOptions::on(stack));
        let c = check_with(uses, "M", &mut lib, CheckOptions::on(stack));
        let c = checked("open'", face, t);
        let c = checked(header, other, helpers, in_c);
        let c = checked(line, public, t);
        let c = in_a_block("from L use function\n", "  unfolding function\n");
        let c = reads_two(uses, "X.function", "function", "");
        let c = reads_two(uses, one, other, "");
        let c = run(&format!(
        let c = run(&format!(
        let c = run(&format!(
        let c = run(&format!(
        let c = run(&format!("{HEAVY}{families}t : {signature}\n{body}\n"));
        let c = run(&format!("{more}t : {ty}\n{line}t n e p q = {body}\n"));
        let c = run(&format!("{NO}r : (n : ℕ) → Is n\nr n = {value}\n"));
        let c = run(&format!("{TESTS}r : {ty}\nr = record {{ {fields} }}\n"));
        let c = run(&format!("{TESTS}r : {ty}\nr = record {{ {fields} }}\n"));
        let c = run(&format!("{TESTS}{declaration}"));
        let c = run(&format!("{tests}{declaration}"));
        let c = run(&format!("{TESTS}{text}"));
        let c = run(text);
        let check = |text: String| {
        let computed = words.contains("computed as far as they go, the two sides are");
        let d = decl(&c, "first");
        let d = decl(&c, "r");
        let d = decl(&c, "r");
        let d = decl(&c, "r");
        let d = decl(&c, "r");
        let d = decl(&c, "r");
        let d = decl(&c, "r");
        let d = decl(&c, "t");
        let d = decl(&c, "t");
        let d = decl(&c, "t");
        let d = decl(&c, "t");
        let d = decl(&c, "t");
        let d = decl(&c, "t");
        let d = decl(&c, "t");
        let d = decl(&c, "w");
        let d = decl(&c, "x");
        let d = decl(&c, "x");
        let d = decl(&c, name);
        let d = decl(&c, name);
        let d = decl(&c, name);
        let d = decl(&c, name);
        let d = decl(&c, name);
        let d = decl(&c, name);
        let d = decl(&c, name);
        let d = decl(&c, name);
        let d = decl(&c, name);
        let d = decl(&c, name);
        let d = decl(&c, name);
        let declared: String = names
        let dir = dir.clone();
        let e = format!("{mark}pub from L.B use function\n");
        let errors = &decl(&c, "r").errors;
        let face = "pub mod Base\npub mod A\nmod B\npub mod C\npub mod D\nmod P\npub use L.P.F\n";
        let far = "pub data ℕ : Type 0 where\n  zero : ℕ\n\nunfoldable pub f : ℕ\nf = zero\n";
        let files: Map<String, String> = (files.iter())
        let h = help(d);
        let h = help(d);
        let h = help(d);
        let h = help(d);
        let h = help(d);
        let h = help(d);
        let h = help(d);
        let h = help(d);
        let h = help(d);
        let h = help(d);
        let h = help(d);
        let h = help(d);
        let h = help(d);
        let h = help(d);
        let h = help(d);
        let h = help(decl(&c, "t"));
        let h = help(decl(&c, "t"));
        let h = help(decl(&c, "t"));
        let h = help(decl(&c, "t"));
        let h = help(decl(&c, "t"));
        let h = help(decl(&c, "t"));
        let h = help(decl(&c, "t"));
        let h = help(decl(&c, name));
        let h = help(decl(c, "t"));
        let h = help(decl(c, "t"));
        let here = line.split(' ').nth(1).unwrap();
        let hint = "`double` does not unfold here: in a definition's signature";
        let in_a_block = |more: &str, line: &str| {
        let in_the_order_of_the_text =
        let in_the_order_of_the_text =
        let leads = ["ajar", "L.A.off"].map(|it| format!("write the line `unfolding {it}` under"));
        let leads = leads.iter().any(|it| said.starts_with(it));
        let lets: String = names
        let limits = antt_terms::store::Limits::on(stack).with_max_steps(200_000);
        let limits = antt_terms::store::Limits::on(stack).with_max_steps(20_000);
        let limits = antt_terms::store::Limits::on(stack).with_max_steps(STEPS);
        let line = d.unfolding_help.as_ref().and_then(|it| it.line.clone());
        let line = format!("unfolding X.function {name}");
        let line = format!("unfolding X.function {name}");
        let lined = format!(
        let low = [("L.Low".to_string(), low.to_string())];
        let low = [("L.Low".to_string(), low.to_string())];
        let map: Map<String, String> = [("L", "pub mod A\n"), ("L.A", lib)]
        let map: Map<String, String> = [("L", "pub mod A\n".to_string()), ("L.A", lib(mark))]
        let modules = &mut MemoryModules(low.into_iter().collect());
        let modules = &mut MemoryModules(low.into_iter().collect());
        let modules = held.clone();
        let modules = modules.clone();
        let modules = modules.clone();
        let modules = modules.clone();
        let mut both = MemoryModules(both.into_iter().collect());
        let mut lib = MemoryModules([("L".to_string(), lib.to_string())].into_iter().collect());
        let mut modules = below.clone();
        let mut modules = two_functions();
        let mut modules = two_functions();
        let mut modules = two_functions();
        let mut modules = two_functions();
        let mut modules: Map<String, String> = [
        let mut texts = two_functions();
        let named = format!("antt would have to unfold `{in_g}.T`, which does not unfold here");
        let named = format!("this module may not unfold by name: `z` (`{in_c}.z`).");
        let names: Vec<String> = (0..others).map(|k| format!("o{k}")).collect();
        let near =
        let numbers: Vec<String> = (from..from + 30).map(|k| k.to_string()).collect();
        let opts = CheckOptions {
        let other = crate::report::BY_ANOTHER_NAME;
        let pad = if block.is_empty() { "" } else { "  " };
        let pad = if block.is_empty() { "" } else { "  " };
        let pad = if block.is_empty() { "" } else { "  " };
        let pasted = decl(&c, "d");
        let places: Vec<&str> = (d.errors.iter())
        let places: Vec<&str> = (d.errors.iter())
        let refused = decl(&c, "c");
        let said = crate::report::unfolding_help_text(&led);
        let said = decl(&c, "t").errors[0].words().into_owned();
        let said = decl(&c, "t").errors[0].words();
        let said = decl(&c, name).errors[0].words();
        let said = format!("may write for `L.B.function`. {other}. {why}.");
        let said = stuck.errors[0].message.to_string();
        let share = STEPS / TRIAL_SHARE;
        let short = text.replace("→ big (big (big (suc (suc zero)))) ≡ n ", "→ n ≡ n ");
        let shut: Vec<_> = h.shut.iter().map(|it| it.definition.as_str()).collect();
        let stuck = decl(&c, "g");
        let text =
        let text = "from B use G\n\nt : G\nt p = cc steps 1\n";
        let text = format!(
        let text = format!(
        let text = format!(
        let text = format!(
        let text = format!(
        let text = format!(
        let text = format!(
        let text = format!(
        let text = format!(
        let text = format!(
        let text = format!(
        let text = format!(
        let text = format!(
        let text = format!("from L.Base use ℕ, zero, suc, Two\nfrom {from} use T, F, G\n{t}");
        let text = format!("{TESTS}r : {ty}\nr = record {{ {fields} }}\n");
        let text = format!("{TESTS}r : {ty}\nr = {value}\n");
        let text = |line: &str| {
        let told = said.contains(TOLD);
        let told: Vec<_> = d.errors.iter().map(|e| e.kind.clone()).collect();
        let unhelped = CheckOptions {
        let w = help(decl(&c, name)).with_use_lines.clone();
        let with = h.with_use_lines.as_ref().expect("use lines");
        let with = h.with_use_lines.as_ref();
        let with = h.with_use_lines.as_ref();
        let with = help(decl(c, name)).with_use_lines.clone();
        let words = d.errors[0].words().into_owned();
        let words = d.errors[0].words().into_owned();
        let words = d.errors[0].words();
        let words = d.errors[0].words();
        let words = d.errors[0].words();
        let written = reads_two(
        let written = reads_two(uses, one, other, &format!("{line}\n"));
        line == "unfolding X.fa X.fb" || line == "unfolding X.fb X.fa",
        line,
        line,
        line: None,
        lines
        lines(&c),
        lines(&check(&dashed, "from L.C use through\n", "")),
        lines(&check(&out_of_reach, "from L.C use through\n", "")),
        lines(&check(&renamed, "from L.C use through\n", "")),
        lines(&check(&shut, "from L.C use through\n", "")),
        lines(&check(&two_pass, "from L.C use through\n", "")),
        lines(&check(&with("L", facade), "from L.C use through\n", "")),
        lines(&from_below("", "")),
        lines.iter().find_map(at).is_some_and(|at| at < 70),
        lines.len() > 1 && !lines[0].contains("does not unfold here"),
        lines[0].starts_with("`true`, a constructor of `Bool`, is checked against `So (even a-number)`, which is not a data type"),
        lines[0].starts_with("write the line `unfolding keep`"),
        lines[0].starts_with("write the line `unfolding keep`"),
        lines[1..]
        lines[1].starts_with("  as printed, the two types differ only where one has"),
        list(100),
        list(200)
        match computed {
        match told {
        may_unfold: true,
        modules
        modules.insert(
        modules.insert(
        modules.insert("L".to_string(), format!("pub mod Base\n{face}"));
        modules.insert("L.A".to_string(), lined);
        modules.insert("L.P.M".to_string(), text.clone());
        modules.insert(module.to_string(), text.to_string());
        mounted: None,
        mutual\n  data E : (n : ℕ) → F n → Type 0 where\n    e0 : (n : ℕ) (z : F n) → E n z\n    e1 : (z : ℕ → ℕ) → O zero z → E zero z\n  \
        names,
        no_child.starts_with("module `«package».in`: module `«package»` has no child `«in»`, "),
        no_use_line: Vec::new(),
        none_is_known
        none_is_known
        none_is_known
        Not,
        note.contains("may write for `«package».open.function`."),
        of,
        of_a_mismatch: true,
        of_an_abbreviation: false,
        on_the_line: None,
        OnlyPlainly,
        outcome,
        panic!("{:?}", help(decl(&c, "t")))
        panic!("{:?}", help(decl(&c, "u")))
        record Both : Type 0 where\n  four : double (suc (suc zero)) ≡ suc (suc (suc (suc zero)))\n  two : twice (suc zero) ≡ suc (suc zero)\n\n\
        record Fine : Type 0 where\n  first : Lt zero (suc zero)\n  second : Bool\n\n\
        record Hangs : Type 0 where\n  n : ℕ\n  p : Eq ℕ n (suc zero)\n  r : Eq ℕ n zero\n  q : Bool\n\n";
        record Late : Type 0 where\n  first : Lt (suc (suc zero)) (suc zero)\n  four : double (suc (suc zero)) ≡ suc (suc (suc (suc zero)))\n\n";
        record Late : Type 0 where\n  first : Lt (suc (suc zero)) (suc zero)\n  third : Lt (suc (suc (suc zero))) (suc zero)\n\n";
        record Mid : Type 0 where\n  a : Bool\n  first : Lt (suc (suc zero)) (suc zero)\n  b : Bool\n\n\
        record Owed : Type 0 where\n  first : Lt (suc (suc zero)) (suc zero)\n  second : Bool\n\n\
        record Three : Type 0 where\n  a : Bool\n  b : ℕ\n  c : Bool\n\n\
        record Two : Type 0 where\n  four : double (suc (suc zero)) ≡ suc (suc (suc (suc zero)))\n  flag : Bool\n\n\
        refusal: None,
        refused.contains(
        refused_alike: false,
        rest.join(" ")
        run("const : ℕ → ℕ\nconst n = zero\n\nsame : const zero ≡ const (suc zero)\nsame = refl\n");
        run(&format!(
        runs: 1,
        said("cap")
        said("cap").contains("this tube starts with `double n2`"),
        said("tubes")
        said("tubes").contains("tubes must agree"),
        said.contains("import cycle: «package».A → «package».B → «package».A"),
        said.starts_with("`X.function` cannot be named here: it is private to `G.Private`"),
        shut: Vec::new(),
        Some("unfolding X.function Y.holey Y.function"),
        Some(("use L as X".to_string(), "unfolding X.function".to_string()))
        spelled("use L as X", "unfolding X.-f")
        spelled("use L as X", "unfolding X.function")
        spelled("use L.P as X", "unfolding X.function")
        spelled("use package.L as X", "unfolding X.function")
        spelled(&check(via, "")),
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
        Status::Admitted,
        Status::Admitted,
        steps: 7,
        stopped.contains("is private to `L` and the modules below it"),
        texts.insert("M".to_string(), m.to_string());
        texts.insert("Q".to_string(), format!("use M\n{above}"));
        true,
        under_what_is_shown: false,
        uses,
        vec![behind(0, "own"), behind(1, "function")],
        Vec::new(),
        w.unwrap_or_else(|| panic!("no use lines for {name}"))
        whole.len() > 600
        WhyNot::at_the_top("open", "package", PathCame::BehindPackage),
        WhyNot::no_child_to_give_syntax("package", "in"),
        with.map(|w| (w.uses.join("; "), w.line))
        with_lines.map(|w| (w.uses.join("; "), w.line)),
        with_use_lines: None,
        words
        words.contains("`double` does not unfold here: in a definition's signature, write `unfold … in` with it named around the part that has to compute, in brackets (if that leaves a blank open, as on the left of `≡`, around the whole equation); or mark `abbrev` what the type has to compute with; or define the type you need in a separate definition that has an `unfolding` line, and use its name (a signature,"),
        words.contains("`function` does not unfold here, so its calls cannot be opened")
        words.contains("expected type `keep (100 ∷ 101 ∷ "),
        words.find("is checked against") < words.find(hint),
        written_as: written_as.map(str::to_string),
        |written: &str, why: WhyNot| ImportRefused::new(written, Some("user.S"), why).words();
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
        })
        })
        })
        })
        })
        })
        })
        })
        })
        })
        })
        })
        })
        })
        })
        })
        })
        })
        })
        })
        });
        };
        };
        };
        };
        };
        };
        };
        };
        };
     abbrev Spec : Bool → ℕ → Type 0\nSpec true n = plus n zero ≡ n\nSpec false n = ℕ\n\n\
     behind : Bool\nbehind = flag\n\n\
     data Box (A : Type 0) : Type 0 where\n  box : A → Box A\n\n";
     plus-zero : (n : ℕ) → plus n zero ≡ n\nplus-zero zero = refl\nplus-zero (suc n) = λ i. suc (plus-zero n i)\n\n\
    (c.decls.iter().find(|d| d.name == name)).unwrap_or_else(|| panic!("no {name}"))
    (d.errors[0].related.iter())
    (d.unfolding_help.as_deref())
    (h.added.iter())
    ))
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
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
    .collect()
    .collect();
    .collect();
    .collect();
    .collect();
    .collect();
    .into_iter()
    .into_iter()
    .into_iter()
    .into_iter()
    .into_iter()
    .into_iter()
    .map(|(n, s)| (n.to_string(), s))
    .map(|(n, s)| (n.to_string(), s.to_string()))
    .map(|(n, s)| (n.to_string(), s.to_string()))
    .map(|(n, s)| (n.to_string(), s.to_string()))
    .map(|(n, s)| (n.to_string(), s.to_string()))
    .map(|(n, s)| (n.to_string(), s.to_string()))
    // ("from `L.B`": another module can pass the definition on, and from there a line of the file brings it)
    // (`face`: what module `L` says of `A`; `from`: the module whose names the text uses)
    // (a name of the file's own cannot clash with it: the definition comes behind a name that occurs nowhere in the file)
    // (a signature is read with nothing unfolded)
    // (a text with no `use` line has a header all the same)
    // (also of a definition that the text does not write, and at an index)
    // (An `abbrev pub` of `L.B` itself may not come to its private `function`. One of a module below it still may, where the definition is
    // (an abstract `z`, which is not the constructor of that spelling; a type that mentions it; and an abstract type)
    // (and that name on a line is refused)
    // (how an entry goes on for a definition that is `pub`, where antt knows of no module that passes it on)
    // (no run opens what no path leads to)
    // (no run, no line)
    // (not where they are too many to be of use)
    // (on one line nothing moves: the hint stands after the sentence, as ever)
    // (so is what was spelled out until then)
    // (that spelling is read)
    // (the first refusal of a declaration has the line, and the hint leads the others: the run got past them all)
    // (the goal's first, then the list's, then the nearest; four at most)
    // (what the goal is stuck on is tried, as ever)
    // (what to write follows the fact at once: "`keep` does not unfold here: if the body needs it, " is 51 bytes)
    // (what was spelled out before, written)
    // (Where the file's own scope covers `L`, here by the name that a line gives another module, the line that is spelled out begins at the libraries, and is read when it is
    // (where the trial run is admitted the hint leads: `in_lines_what_to_do_comes_before_two_long_types`)
    // `t` wants `fb` unfolded, and `u` wants `fa`
    // `unfoldable use`: a row that an outsider does not see. It comes before `L.R.Q`, which passes the definition on to all
    // a definition that is `pub` there is named as before, and the line holds
    // a definition that is not `pub`, in a module that is private too: both are said at once
    // A MODULE THAT IMPORTS THIS ONE is not named, though it passes the definition on and the session holds its table: the line
    // A MODULE THAT PASSES THE DEFINITION ON takes the place of the one that declares it, in the line that is spelled out: if the
    // a module that the file cannot name either
    // a module that the header has a name for gets no second one, which would stop the file. (The name is hidden where the line
    // A module's table is asked as THE FILE sees it. The file stands below `L.P`, which has the definition by a private
    // a name that begins with `-` can stand after the dot
    // a plain `pub use`: from there the definition cannot be unfolded
    // an imported module's report is held to the same, by what ITS imports reach
    // an imported module's report is held to the same, by what ITS imports reach
    // and no `use` line is spelled out. Written, it is admitted.
    // file's imports reach it, the file can name it, and from there the definition may be unfolded. Here the parent does, as a
    // in a match; in a signature; through a module that passes the names on
    // marked `unfoldable`: that is a known gap. When it is closed, this case wants another road or goes.)
    // of two definitions that the line takes from ONE private module the parent passes on one: it cannot take that module's
    // of two definitions without a name, one in the private module: the sentence names that one, and the other is spoken of apart
    // Of two definitions without a name, one is a plain library's and one the plug-in's: each stands on the line by its whole path.
    // of two that pass it on, the first in the order of the names
    // one parent passes on what two private modules declare: one line names it, and both names stand behind that line's name
    // one that passes it on under another name does not take the module's place, since the `unfolding` line is made with the name
    // parent often does for what stands behind a private `mod` line; `L.C` takes the definition from there, so the file reaches it
    // pasted.)
    // place, and each entry says what is so of its own definition
    // refusal does
    // second no line is spelled out, and the entry speaks
    // stands, or antt would have written the definition behind it.) The entry speaks, and what it says holds
    // that the definition was declared by; the entry names it, and the name
    // the module is private; then the definition is
    // the same parent, which no import of the file reaches: nothing is known of what it passes on, and the entry says how far antt knows
    // Two modules each pass on one definition of one private module. That module has one name to give, and the first takes it. For the
    // two modules out of reach, and only one has such a module: no line can be spelled out whole, and each entry says its own
    // what hides the library's name; the header; what `c` has where `F` has the definition; the `where` blocks of `c` and of `g`; the definitions' module as `c`'s note states it, and as `g`'s
    // what was spelled out before, written: the one stops the file, and the other is refused for what it lacks
    // Where no `use` line names the plug-in's module, its whole path is read all the same. So it is advised, as a file's module's is,
    // with `twice` unfolded the second arguments agree, the first still differ, and now `snd` is asked for
    // would close a cycle. Here `N` is an imported module, whose report is held to the same
    [
    ]
    ]
    ]
    ]
    ]
    ]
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
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ]);
    ];
    ];
    ];
    antt_terms::with_large_stack(move |stack| check_file_with(&text, CheckOptions::on(stack)))
    antt_terms::with_large_stack(move |stack| {
    antt_terms::with_large_stack(move |stack| {
    antt_terms::with_large_stack(move |stack| {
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
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(!at_a_limit && words.contains("`Bool`"), "{words}");
    assert!(!d.errors[0].words().contains("identical"), "{:?}", d.errors);
    assert!(!h.as_declared);
    assert!(!help(decl(&c, "pair")).of_an_abbreviation);
    assert!(!lines[0].contains("does not unfold here"), "{lines:#?}");
    assert!(!note.replace("«package»", "").contains("package"), "{note}");
    assert!(!words.contains("computed as far as they go"), "{words}");
    assert!(!words.contains("computed as far as they go"), "{words}");
    assert!(!words.contains("does not unfold"), "{words}");
    assert!(!words.contains("identical"), "{}", &words[..300]);
    assert!(!words.contains(crate::elab::NOT_SHOWN), "{words}");
    assert!(asked(d).is_empty() && d.unfolding_help.is_none(), "{d:?}");
    assert!(c.globals.lookup(&super::own("four")).is_none());
    assert!(c.globals.lookup(&super::own("four.@unfolding")).is_none());
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    assert!(d.errors[0].lines(0)[0].starts_with("write the line `unfolding keep`"));
    assert!(d.errors[0].words().contains('?'), "{:?}", d.errors);
    assert!(d.unfolding_help.is_none());
    assert!(d.unfolding_help.is_none());
    assert!(d.unfolding_help.is_none(), "{:?}", d.unfolding_help);
    assert!(d.unfolding_help.is_none(), "{:?}", d.unfolding_help);
    assert!(h.refusal.is_some() && h.asks_still.is_empty());
    assert!(h.steps > 0);
    assert!(help(d).of_an_abbreviation);
    assert!(help(decl(&c, "pair")).leads_to.is_empty());
    assert!(hint.is_some() && hint < sentence, "{lines:#?}");
    assert!(lines[0].contains("the two types"), "{lines:#?}");
    assert!(lines[0].starts_with(line), "{lines:#?}");
    assert!(matches!(came, Held(_)) && !matches!(came, Held(StandsAsJudged)));
    assert!(matches!(run("", true), (Held(StandsAsJudged), None)));
    assert!(note.contains("Added: `«package».open.function`."), "{note}");
    assert!(said.contains("neither could be computed"), "{said}");
    assert!(said.iter().all(whole), "{said:?}");
    assert!(under_few_steps("true").0);
    assert!(with.through("deep.B", "mid.P", "X"));
    assert!(words.contains(" — `keep` does not unfold here"), "{words}");
    assert!(words.contains("expected type `W (big 18)`"), "{words}");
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
    assert_eq!((&h.outcome, h.runs), (&HelpOutcome::Admitted, 1), "{h:?}");
    assert_eq!((&h.outcome, h.runs), (&HelpOutcome::Admitted, 1), "{h:?}");
    assert_eq!((&h.outcome, h.runs), (&HelpOutcome::Admitted, 1), "{h:?}");
    assert_eq!((&h.outcome, h.runs), (&HelpOutcome::Admitted, 1), "{h:?}");
    assert_eq!((&h.outcome, h.runs), (&HelpOutcome::Admitted, 1), "{h:?}");
    assert_eq!((&h.outcome, h.runs), (&HelpOutcome::Admitted, 2), "{h:?}");
    assert_eq!((h.line.as_deref(), h.runs), (Some("unfolding own"), 2));
    assert_eq!((uses.as_str(), entries.len()), ("use L as X", 0));
    assert_eq!(added(h), ["double"]);
    assert_eq!(added(h), ["double"]);
    assert_eq!(added(h), ["Pick", "flag"]);
    assert_eq!(added(h), ["twice"]);
    assert_eq!(added(h).len(), TRIAL_RUNS as usize);
    assert_eq!(added, [Some("secret")], "{help:?}");
    assert_eq!(asked(d), [""; 0], "{:?}", d.errors);
    assert_eq!(asked(d), [""; 0], "{:?}", d.errors);
    assert_eq!(asked(d), ["behind"], "{:?}", d.errors);
    assert_eq!(asked(d), ["const"], "{:?}", d.errors);
    assert_eq!(asked(d), ["double"]);
    assert_eq!(asked(d), ["double"]);
    assert_eq!(asked(d), ["double"], "{:?}", d.errors);
    assert_eq!(asked(d), ["double"], "{:?}", d.errors);
    assert_eq!(asked(d), ["double"], "{:?}", d.errors);
    assert_eq!(asked(d), ["f"], "{:?}", d.errors);
    assert_eq!(asked(d), ["flag"], "{:?}", d.errors);
    assert_eq!(asked(d), ["flag'"], "{:?}", d.errors);
    assert_eq!(asked(d), ["flag'"], "{:?}", d.errors);
    assert_eq!(asked(d), ["flag'"], "{:?}", d.errors);
    assert_eq!(asked(d), ["function"], "{:?}", d.errors);
    assert_eq!(asked(d), ["keep"], "{:?}", d.errors);
    assert_eq!(asked(d), ["Pick"], "{:?}", d.errors);
    assert_eq!(asked(d), ["twice"], "{:?}", d.errors);
    assert_eq!(asked(d), ["twice"], "{:?}", d.errors);
    assert_eq!(asked(d), ["twice"], "{:?}", d.errors);
    assert_eq!(d.errors.len(), 2, "{:?}", d.errors);
    assert_eq!(d.errors.len(), 40, "{:?}", d.notes);
    assert_eq!(d.errors[0].kind.name(), "ConstructorOfWrongType");
    assert_eq!(d.errors[0].kind.name(), "TypeMismatch");
    assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
    assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
    assert_eq!(d.status, Status::Rejected);
    assert_eq!(d.status, Status::Rejected);
    assert_eq!(d.status, Status::Rejected);
    assert_eq!(d.status, Status::Rejected);
    assert_eq!(d.status, Status::Rejected);
    assert_eq!(d.status, Status::Rejected);
    assert_eq!(d.status, Status::Rejected);
    assert_eq!(d.status, Status::Rejected);
    assert_eq!(d.status, Status::Rejected);
    assert_eq!(d.status, Status::Rejected);
    assert_eq!(d.status, Status::Rejected);
    assert_eq!(d.status, Status::Rejected);
    assert_eq!(d.status, Status::Rejected);
    assert_eq!(d.status, Status::Rejected);
    assert_eq!(d.status, Status::Rejected);
    assert_eq!(d.status, Status::Rejected);
    assert_eq!(d.status, Status::Rejected);
    assert_eq!(d.status, Status::Rejected);
    assert_eq!(d.status, Status::Rejected);
    assert_eq!(d.status, Status::Rejected, "{:?}", d.errors);
    assert_eq!(decl(&c, "pair").status, Status::Admitted);
    assert_eq!(decl(&c, "t").status, Status::Admitted);
    assert_eq!(decl(&helped, "after").steps, decl(&plain, "after").steps);
    assert_eq!(h.line, Some(format!("unfolding {}", names.join(" "))));
    assert_eq!(h.line.as_deref(), Some("unfolding double"));
    assert_eq!(h.line.as_deref(), Some("unfolding L.function"), "{h:?}");
    assert_eq!(h.line.as_deref(), Some("unfolding Pick flag"));
    assert_eq!(h.line.as_deref(), Some("unfolding sealed"));
    assert_eq!(h.line.as_deref(), Some("unfolding sealed"));
    assert_eq!(h.no_use_line, [format!("{PRIVATE}{KNOWS_OF_NONE}")]);
    assert_eq!(h.outcome, HelpOutcome::Admitted, "{h:?}");
    assert_eq!(h.outcome, HelpOutcome::Admitted, "{h:?}");
    assert_eq!(h.refusal.as_deref(), Some(&*d.errors[0].words()), "{h:?}");
    assert_eq!(hashes(&helped), hashes(&plain));
    assert_eq!(help(d).line.as_deref(), Some("unfolding flag'"));
    assert_eq!(help(d).outcome, HelpOutcome::Admitted, "{:?}", help(d));
    assert_eq!(help(d).outcome, HelpOutcome::Admitted, "{:?}", help(d));
    assert_eq!(help(d).outcome, HelpOutcome::Admitted, "{:?}", help(d));
    assert_eq!(help(decl(&c, "t")).line, None);
    assert_eq!(help(decl(&c, "t")).runs, 0);
    assert_eq!(line, "unfolding L.A.function G.Public.function");
    assert_eq!(line, None);
    assert_eq!(line.as_deref(), Some("unfolding L.F.function"));
    assert_eq!(lines(&c), spelled("use L as X", "unfolding X.function"));
    assert_eq!(lines(&c), spelled("use L as X", "unfolding X.function"));
    assert_eq!(lines(&c, "t"), spelled("use L.Q as X", "unfolding X.fb"));
    assert_eq!(lines(&c, "u"), None);
    assert_eq!(nameless.count(), 2, "{h:?}");
    assert_eq!(of(&behind, "", "cc"), (double(), None, tried));
    assert_eq!(of(&stuck, "", "cc"), (double(), None, tried.clone()));
    assert_eq!(of(hypothesis, "", "cc steps 1"), (double(), told, None));
    assert_eq!(of(hypothesis, "", "cc"), (double(), told.clone(), None));
    assert_eq!(of(hypothesis, "", row), (double(), told.clone(), None));
    assert_eq!(opened, (String::new(), None, None));
    assert_eq!(run("", true).1, None);
    assert_eq!(sealed(decl(&c, "t")), None);
    assert_eq!(still, [format!("T{TRIAL_RUNS}")]);
    assert_eq!(t.status, Status::Admitted, "{:?}", t.errors);
    assert_eq!(told, (3, false));
    assert_eq!(told.as_deref(), Some("flag twice double Pick"));
    assert_eq!(v, t);
    assert_eq!(with, None);
    assert_eq!(with.uses, ["use mid.P as X", "use deep.B as X1"]);
    assert_eq!(written, [Some("A.function"), None], "{h:?}");
    assert_eq!(written, [Some("A.function"), Some("L.B.function")], "{h:?}");
    assert_ne!(h.refusal.as_deref(), Some(&*d.errors[0].words()));
    assert_ne!(help(d).outcome, HelpOutcome::Admitted, "{:?}", help(d));
    both.insert(
    CheckOptions, Checked, DeclReport, MemoryModules, Status, check_file_with, check_with,
    const C: &str = "from L.Base use ℕ\nfrom L use fa, fb\nabbrev pub also : ℕ\nalso = fa\nabbrev pub through : ℕ\nthrough = fb\n";
    const COMPUTED: &str = " — computed as far as it goes, the expected one ";
    const COMPUTED: &str = "computed as far as they go, the two types are ";
    const FA: &str = "from L.Base use ℕ, zero, suc\nunfoldable pub fa : ℕ\nfa = suc zero\n";
    const FB: &str = "from L.Base use ℕ, zero, suc\nunfoldable pub fb : ℕ\nfb = suc (suc zero)\n";
    const FST: &str = "fst : {A B : Type 0} → A × B → A\nfst p = p.0\n\n";
    const HELPER: &str = "  where\n    A : Type 0\n    A = F\n";
    const KNOWS_OF_NONE: &str = ". Or another module that this file can name could pass the definition on by a line marked `unfoldable pub`, and a `use` line bring it in from there. Among the modules that this file's imports reach, antt knows of none that does";
    const NO: &str = "data No (n : ℕ) : Type 0 where\n\ndata P (n : ℕ) : Type 0 where\n  p : P n\n\n\
    const PICK2: &str = "Pick2 : Bool → Type 0\nunfolding Pick\nPick2 b = Pick b\n\n";
    const PRIVATE: &str = "No `use` line of this file can bring `L.B.function` in from `L.B`: module `L.B` is private to `L` and the modules below it: to be named from elsewhere it wants `pub mod B` in `L`";
    const STEPS: u64 = 200_000;
    const TESTS: &str = "data Empty : Type 0 where\n\n\
    const TESTS: &str = "data Empty : Type 0 where\n\n\
    const TESTS: &str = "data Empty : Type 0 where\n\n\
    const TESTS: &str = "data Empty : Type 0 where\n\n\
    const TESTS: &str = "data Eq (A : Type 0) (a : A) : A → Type 0 where\n  rfl : Eq A a a\n\n";
    const TESTS: &str = "data Eq (A : Type 0) (a : A) : A → Type 0 where\n  rfl : Eq A a a\n\n\
    const THROUGH: &str = "use L.A as X\nfrom L.C use through\n";
    const TOLD: &str = "is an `abbrev` with an `unfolding` line, and unfolds only where";
    const WIDE: &str = "Wide big-number-one-hundred big-number-one-hundred big-number-one-hundred big-number-one-hundred big-number-one-hundred big-number-one-hundred big-number-one-hundred big-number-one-hundred";
    cycle.insert(
    dashed.insert(
    dashed.insert(
    entries.sort();
    entries.sort();
    enum Told {
    for (c, begins) in [
    for (declaration, computed) in [
    for (declaration, first, told) in [
    for (e, first) in d.errors.iter().zip([line, hint]) {
    for (face, t, told) in [
    for (goal, call, outcome) in rows {
    for (is, ought) in [
    for (line, t, advised) in [
    for (modules, uses, why) in [
    for (name, kind, on) in [
    for (name, kind, on, line) in [
    for (name, kind, on, line) in [
    for (name, on, line, sides) in [
    for (name, outcome) in [
    for (name, signature) in [
    for (name, waits_on) in [
    for (signature, body, outcome) in [
    for (text, kinds) in [
    for (text, name, on) in [
    for (ty, fields, at, goals) in [
    for (ty, fields, errors) in [
    for (ty, fields, told) in [
    for (ty, value, at, goals) in [
    for (under, binder, given) in [
    for (uses, block, name) in [
    for (uses, block, name) in [
    for (uses, one, binder, line) in [
    for (uses, one, other, line) in [
    for (uses, other, block, under) in [
    for (value, errors) in [
    for (what, header, other, helpers, in_c, in_g) in [
    for (what, modules) in [
    for (written, told) in [(None, true), (Some("B.f"), false)] {
    for header in ["use L as Q\n", "use L\n"] {
    for line in ["Pick", "Pick2"] {
    for name in ["bad", "worse"] {
    for name in ["by-search", "by-cc"] {
    for name in ["by-simp", "by-rw", "by-lemma"] {
    for name in ["index", "types"] {
    for name in ["L.B", "L.B.Kid"] {
    for name in ["t", "large"] {
    for name in ["t", "u", "v"] {
    for name in ["t", "u"] {
    for name in ["up", "down"] {
    for sentence in sentences {
    for stuck in ["program", "flag'"] {
    for uses in [
    format!("{links}pair : T0\npair = (zero , zero)\n")
    held.insert("L.C".to_string(), from_the_parent.to_string());
    impl Plugin for Gives {
    imported.insert(
    imported.insert(
    let (at_a_limit, words) = under_few_steps("zero");
    let (came, line) = run("-- an edit\n", false);
    let (line, with) = spelled(&check_at(&both, "also", ""));
    let (lines, line) = (d.errors[0].lines(0), "write the line `unfolding ");
    let (Some((uses, line)), entries) = lines(&c) else {
    let (terms, types) = (
    let (told, tried) = (Some("double".into()), Some("unfolding double".into()));
    let (two, four) = ("suc (suc zero)", "suc (suc (suc (suc zero)))");
    let (with_lines, mut entries) = lines(&c);
    let (with_lines, mut entries) = lines(&c);
    let [entry] = &help(decl(&c, "u")).no_use_line[..] else {
    let [t, u, v] = ["t", "u", "v"].map(with);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let a = "from L.Base use ℕ, zero, suc\nunfoldable pub function : ℕ → ℕ\nfunction zero = zero\nfunction (suc n) = suc (suc (function n))\n";
    let a = "from L.Base use ℕ, zero, suc\nunfoldable pub open' : ℕ\nopen' = zero\n\npub shut : ℕ\nshut = zero\n\nunfoldable mutual\n  own : ℕ → ℕ\n  own zero = zero\n  own (suc n) = member n\n\n  pub member : ℕ → ℕ\n  member zero = zero\n  member (suc n) = own n\n\n";
    let added: Vec<Option<&str>> = (help.added.iter())
    let after = "after : double (suc zero) ≡ suc (suc zero)\nunfolding double\nafter = refl\n";
    let among = |modules: &[(&str, &str)]| -> Map<String, String> {
    let app = "\
    let app = "\
    let asked = |definition: &str, written_as: Option<&str>| crate::report::Asked {
    let at = |facade: &str, line: &str| {
    let at = |line: &String| line.find("name it on an `unfolding` line");
    let at = |mark: &str, rest: &str| {
    let at = |modules: &Map<String, String>, more: &str, [t, u]: [&str; 2]| {
    let at = |more: &str, line: &str| at_as(more, line, true);
    let at = |more: &str, lines: [&str; 3]| {
    let at = |what: &str| {
    let at_as = |more: &str, line: &str, no_whole_path: bool| {
    let b = modules["L.B"].clone() + "\npub other : ℕ\nother = zero\n";
    let b = modules["L.B"].clone() + "\npub other : ℕ\nother = zero\n";
    let bad = reads_two(
    let base = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ninfix 4 ◌≡◌\nabbrev pub ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ\n◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\nabbrev pub refl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a\nrefl {a = a} = λ _. a\n";
    let base = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\npub data Two : ℕ → ℕ → Type 0 where\n  two : (m n : ℕ) → Two m n\n";
    let base = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\npub data Two : ℕ → ℕ → Type 0 where\n  two : (m n : ℕ) → Two m n\n";
    let base = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\npub data Two : ℕ → ℕ → Type 0 where\n  two : (m n : ℕ) → Two m n\n";
    let base = two_functions()["L.Base"].clone();
    let beginning = said("in", WhyNot::no_such_beginning("in", "package", false));
    let begins = |with: &str| lines.iter().filter(|line| line.starts_with(with)).count();
    let behind = hypothesis.replace("→ n ≡ zero", "→ wrap ≡ zero");
    let behind = said(
    let behind = |of: usize, declared: &str| LineName::Behind {
    let below: Map<String, String> = [
    let both = format!("{via}from L.W use also\n");
    let by_one = "use L.A\nfrom L.D use function\n";
    let by_two = "use L.A\nfrom L.D use function\nuse L.B as Y\n";
    let c =
    let c = antt_terms::with_large_stack(move |stack| {
    let c = antt_terms::with_large_stack(move |stack| {
    let c = antt_terms::with_large_stack(move |stack| {
    let c = antt_terms::with_large_stack(move |stack| {
    let c = antt_terms::with_large_stack(move |stack| {
    let c = antt_terms::with_large_stack(move |stack| {
    let c = antt_terms::with_large_stack(move |stack| {
    let c = antt_terms::with_large_stack(move |stack| {
    let c = antt_terms::with_large_stack(move |stack| {
    let c = antt_terms::with_large_stack(move |stack| {
    let c = antt_terms::with_large_stack(move |stack| {
    let c = at(
    let c = at(
    let c = at("", "");
    let c = at("", &needs(""));
    let c = at("", ["", "", ""]);
    let c = at("", spares);
    let c = at("from L.B use function\n", "  unfolding function\n");
    let c = at("pub", "");
    let c = at("unfoldable ", &needs(""));
    let c = at("unfoldable ", &needs("unfolding L.F.function\n"));
    let c = at("unfoldable pub", "");
    let c = at("unfoldable pub", "unfolding L.function\n");
    let c = at(&two_passers, "", ["", ""]);
    let c = at_as("", "", false);
    let c = at_as("", &format!("  {line}\n"), false);
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check("");
    let c = check("from G.Private.Kid use through\n", "");
    let c = check("from G.Public use through\n", "");
    let c = check("unfoldable ");
    let c = check(&both, "from L.C use through\n", "");
    let c = check(&held, "from L.C use through\n", "");
    let c = check(&held, "from L.C use through\nfrom L.A use function\n", "");
    let c = check(text(
    let c = check(text("use L.A\nuse L.B\n", "A.function B.function", ""));
    let c = check(text(uses, "X.function B.function", ""));
    let c = check(text(uses, "X.function B.function", &format!("  {line}\n")));
    let c = check(via, "unfolding G.Public.function\n");
    let c = check_at(
    let c = check_at(&both, "also", &format!("{line}\n"));
    let c = check_at(&of_two, "from L.C use also, through\n", "also", "");
    let c = check_at(&one_of_a_module, "from L.C use also, through\n", "also", "");
    let c = check_at(&one_of_two, "from L.C use also, through\n", "also", "");
    let c = check_at(&two, "from L.C use also, through\n", "also", "");
    let c = checked("open'", ("mod A\npub from L.A use T, F, G\n", "L"), types);
    let c = from_below("use L.P as X\n", "unfolding X.function\n");
    let c = kept(100, 200);
    let c = kept(100, 30);
    let c = reads("");
    let c = reads_two(
    let c = reads_two(
    let c = reads_two("from L.C use through\n", "through", "zero", "");
    let c = reads_two(by_one, "A.function", "function", "");
    let c = reads_two(by_two, "A.function", "function", "");
    let c = reads_two_as(
    let c = reads_two_as("from L.C use through\n", "through", "zero", "", true);
    let c = run(
    let c = run(
    let c = run(
    let c = run(
    let c = run(
    let c = run(
    let c = run(
    let c = run(
    let c = run(
    let c = run(
    let c = run(
    let c = run(
    let c = run(
    let c = run(
    let c = run(
    let c = run(
    let c = run(
    let c = run(
    let c = run(
    let c = run("abbrev pair : Pick flag\nunfolding Pick\npair = (zero , zero)\n");
    let c = run("bad : ℕ\nbad = true\n\nworse : suc zero ≡ zero\nworse = refl\n");
    let c = run("both : (ℕ → ℕ) → ℕ → ℕ\nboth f x = f x\n\n\
    let c = run("four : double (suc (suc zero)) ≡ suc (suc (suc (suc zero)))\nfour = refl\n");
    let c = run("pair : Pick flag\npair = (zero , zero)\n");
    let c = run("pair : Pick flag\nunfolding Pick\npair = (zero , ?)\n");
    let c = run("pair : Pick flag\nunfolding Pick\npair = (zero , zero)\n");
    let c = run("pair : Pick flag\nunfolding Pick\npair = (zero , zero)\n");
    let c = run("pair : Pick flag\nunfolding Pick\npair = (zero , {! zero !})\n");
    let c = run("same : double (twice zero) ≡ double zero\nsame = refl\n");
    let c = run("t : (p : double zero ≡ zero) → p ≡ (cc steps 1) → ℕ\nt p q = zero\n");
    let c = run("three : double (suc zero) ≡ suc (suc (suc zero))\nthree = refl\n");
    let c = run("two : twice (suc zero) ≡ suc (suc zero)\ntwo = refl\n");
    let c = run(&chain(links));
    let c = run(&chain(links).replace("pair : T0\n", &format!("pair : T0\n{line}\n")));
    let c = run(&chain(TRIAL_RUNS as usize + 1));
    let c = run(&chain(TRIAL_RUNS as usize + crate::report::MOST_LED_TO + 2));
    let c = run(&chain(TRIAL_RUNS as usize));
    let c = run(&format!(
    let c = run(&format!(
    let c = run(&format!(
    let c = run(&format!(
    let c = run(&format!(
    let c = run(&format!(
    let c = run(&format!(
    let c = run(&format!(
    let c = run(&format!(
    let c = run(&format!(
    let c = run(&format!(
    let c = run(&format!(
    let c = run(&format!(
    let c = run(&format!(
    let c = run(&format!(
    let c = run(&format!(
    let c = run(&format!(
    let c = run(&format!(
    let c = run(&format!(
    let c = under_a_cover("", "");
    let c = under_a_cover("use package.L as X\n", "unfolding X.function\n");
    let c = with(3);
    let c = with(4);
    let check = |mark: &str| {
    let check = |modules: &Map<String, String>, uses: &str, line: &str| {
    let check = |root: &str, open: &str, kid: Option<&str>, uses: &str| {
    let check = |text: String| {
    let check = |uses: &str, line: &str| check_at(uses, "(suc zero)", line);
    let check_at = |modules: &Map<String, String>, uses: &str, one: &str, line: &str| {
    let check_at = |uses: &str, one: &str, line: &str| {
    let checked = |header: &str, other: &str, [of_c, of_g]: [&str; 2], module: &str| {
    let checked = |line: &str, (face, from): (&str, &str), t: &str| {
    let d = decl(&c, "bad");
    let d = decl(&c, "bad");
    let d = decl(&c, "both");
    let d = decl(&c, "boxed");
    let d = decl(&c, "dE");
    let d = decl(&c, "first");
    let d = decl(&c, "four");
    let d = decl(&c, "four");
    let d = decl(&c, "imp");
    let d = decl(&c, "keep");
    let d = decl(&c, "mended");
    let d = decl(&c, "outer");
    let d = decl(&c, "pair");
    let d = decl(&c, "pair");
    let d = decl(&c, "pair");
    let d = decl(&c, "pair");
    let d = decl(&c, "pair");
    let d = decl(&c, "pair");
    let d = decl(&c, "pair");
    let d = decl(&c, "plain");
    let d = decl(&c, "r");
    let d = decl(&c, "r");
    let d = decl(&c, "same");
    let d = decl(&c, "same");
    let d = decl(&c, "same");
    let d = decl(&c, "same");
    let d = decl(&c, "still");
    let d = decl(&c, "t");
    let d = decl(&c, "t");
    let d = decl(&c, "t");
    let d = decl(&c, "t");
    let d = decl(&c, "t");
    let d = decl(&c, "t");
    let d = decl(&c, "t");
    let d = decl(&c, "t");
    let d = decl(&c, "t");
    let d = decl(&c, "t");
    let d = decl(&c, "t");
    let d = decl(&c, "t");
    let d = decl(&c, "t");
    let d = decl(&c, "t");
    let d = decl(&c, "t");
    let d = decl(&c, "t");
    let d = decl(&c, "t");
    let d = decl(&c, "t");
    let d = decl(&c, "t");
    let d = decl(&c, "t");
    let d = decl(&c, "t");
    let d = decl(&c, "t");
    let d = decl(&c, "three");
    let d = decl(&c, "uses");
    let d = decl(c, "t");
    let dir = std::env::temp_dir().join(format!("antt-help-kept-{}", std::process::id()));
    let done = reads_two(
    let double = || "double".to_string();
    let e = &decl(&c, "t").errors[0];
    let facade = "pub mod Base\npub mod A\nmod B\npub mod C\npub mod D\nunfoldable pub from L.B use function\n";
    let face = "(i : 𝕀) → [ i = 0 ] → ";
    let families =
    let families = "abbrev after : ℕ → ℕ → ℕ\nafter zero b = b\nafter (suc a) b = after a b\n\n\
    let families = "data P : ℕ → Type 0 where\n  p : (n : ℕ) → P n\n\ndata Q : ℕ → Type 0 where\n  q : (n : ℕ) → Q n\n\ntake : {n : ℕ} → P (pick n zero) → Q n → ℕ\ntake a b = zero\n\n";
    let files = [
    let from_below = |more: &str, line: &str| {
    let from_the_parent =
    let function = |body: &str| {
    let h = help(d);
    let h = help(d);
    let h = help(d);
    let h = help(d);
    let h = help(d);
    let h = help(d);
    let h = help(d);
    let h = help(d);
    let h = help(d);
    let h = help(d);
    let h = help(d);
    let h = help(d);
    let h = help(d);
    let h = help(d);
    let h = help(d);
    let h = help(d);
    let h = help(d);
    let h = help(d);
    let h = help(d);
    let h = help(d);
    let h = help(d);
    let h = help(d);
    let h = help(d);
    let h = help(d);
    let h = help(d);
    let h = help(d);
    let h = help(d);
    let h = help(decl(&c, "pair"));
    let h = help(decl(&c, "pair"));
    let h = help(decl(&c, "pair"));
    let h = help(decl(&c, "pair"));
    let h = help(decl(&c, "t"));
    let h = help(decl(&c, "t"));
    let h = help(decl(&c, "t"));
    let h = help(decl(&c, "t"));
    let h = help(decl(&c, "t"));
    let h = help(decl(&c, "t"));
    let h = help(decl(&c, "t"));
    let h = help(decl(&c, "t"));
    let h = help(decl(&c, "t"));
    let h = help(decl(&c, "t"));
    let h = help(decl(&c, "t"));
    let h = help(decl(&c, "t"));
    let h = help(decl(&c, "t"));
    let h = help(decl(&c, "t"));
    let h = help(decl(&c, "two"));
    let h = help(n.decls.iter().find(|d| d.name == "t").expect("reported"));
    let h = help(n.decls.iter().find(|d| d.name == "t").expect("reported"));
    let hashes = |c: &Checked| {
    let help = d.unfolding_help.as_ref().expect("a trial run was made");
    let help = d.unfolding_help.as_ref().expect("a trial run was made");
    let help = |outcome: HelpOutcome, added: Vec<crate::report::Asked>| UnfoldingHelp {
    let helped = run(&format!(
    let hint = "to compute this type further antt would have to unfold `";
    let hint = lines
    let hypothesis = "(n : ℕ) → n ≡ double zero → same n ≡ same (n) → ax n ≡ ax n → n ≡ zero";
    let lets: String = (1..=20)
    let level = |k: u32| format!("Bool × (let u{} : ℕ = two u{k} u{k} in ", k + 1);
    let levels: String = (0..40).map(level).collect();
    let lib = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n
    let lib = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\npub data Bool : Type 0 where\n  true false : Bool\n\nunfoldable pub flag : Bool\nflag = true\n\nunfoldable pub Pick : Bool → Type 0\nPick true = ℕ × ℕ\nPick false = ℕ\n";
    let lib = "pub data ℕ : Type 0 where\n  zero : ℕ\n\npub data P : ℕ → Type 0 where\n  mk : (n : ℕ) → P n\n\n\
    let lib = |mark: &str| {
    let line = "unfolding A.function L.B.function";
    let line = "unfolding A.function L.B.function";
    let line = "unfolding A.function Y.function";
    let line = "unfolding L.A.function B.function";
    let line = "unfolding package.L.B.function";
    let line = "unfolding X.function B.function";
    let line = "unfolding X.function Y.function third";
    let line = "unfolding X.function\n";
    let line = format!("{} {}", h.line.as_deref().unwrap(), rest.join(" "));
    let line = help(decl(&c, "t")).line.clone();
    let line = line.expect("a line");
    let line = said.split("an `unfolding` line may name them: ").nth(1)?;
    let lines = d.errors[0].lines(0);
    let lines = d.errors[0].lines(0);
    let lines = d.errors[0].lines(0);
    let lines = d.errors[0].lines(0);
    let lines = e.lines(0);
    let lines = |c: &Checked, name: &str| {
    let lines = |c: &Checked| {
    let links = TRIAL_RUNS as usize + 4;
    let links: String = (0..n)
    let list = format!("{} ∷ []", numbers.join(" ∷ "));
    let list = format!("{} ∷ []", numbers.join(" ∷ "));
    let list = format!("{} ∷ []", numbers.join(" ∷ "));
    let list = |from: usize| {
    let low = "\
    let low = "\
    let m = "from L.Base use ℕ, zero, suc, Two, two\nuse L.A\nfrom L.C use through\n\nt : Two A.function through\nt = two (suc zero) (suc (suc zero))\n";
    let many = "(n : ℕ) → Pick flag → n ≡ double zero → n ≡ ax n → flag ≡ flag";
    let map: Map<String, String> = [("L", "pub mod A\n"), ("L.A", lib)]
    let matched = "data E : ℕ × ℕ → Type 0 where\n  e : (c d : ℕ) → E (suc c, d)\n\nt : (p : ℕ × ℕ) → E (G p) → ℕ\nt p (e c d) = d\n";
    let modules = || -> Map<String, String> {
    let modules: Map<String, String> = [
    let modules: Map<String, String> = [
    let modules: Map<String, String> = [
    let more = "axiom ax : ℕ → ℕ\n\nabbrev wrap : ℕ\nwrap = double zero\n\nsame : (n : ℕ) → n ≡ n\nsame n = refl\n\naxiom listed : (n : ℕ) → ax n ≡ twice zero\n\n";
    let mut both = private_module.clone();
    let mut cycle = with("L", &format!("{facade}from N use other\n"));
    let mut dashed = with("L", &facade.replace("use function", "use -f"));
    let mut held = with("L", facade);
    let mut imported = held.clone();
    let mut imported = held.clone();
    let mut led = help(HelpOutcome::StillRefused, Vec::new());
    let mut modules = two_functions();
    let mut modules = two_functions();
    let mut modules = two_functions();
    let mut modules = two_functions();
    let mut modules = two_functions();
    let mut names = asked(decl(&c, "t"));
    let mut one_of_a_module = of_two.clone();
    let mut one_of_two = with("L", &facade.replace("pub mod A", "mod A"));
    let mut out_of_reach = with("L", "pub mod Base\npub mod A\nmod B\npub mod C\nmod D\n");
    let mut passed_on = private_module.clone();
    let mut private_definition = with(
    let mut renamed = private_module.clone();
    let mut shut = with("L", &facade.replace("unfoldable pub from", "pub from"));
    let mut two = private_module.clone();
    let mut two_pass = with("L", facade);
    let mut with = WithUseLines::new(
    let n = (c.modules.iter().find(|m| m.name == "N")).expect("reported");
    let n = (c.modules.iter().find(|m| m.name == "N")).expect("reported");
    let n = (c.modules.iter().find(|m| m.name == "N")).expect("reported");
    let n = (c.modules.iter().find(|m| m.name == "N")).expect("reported");
    let nameless = (h.added.iter()).filter(|a| a.written_as.is_none());
    let names: Vec<String> = (0..TRIAL_RUNS).map(|k| format!("T{k}")).collect();
    let needs = |line: &str| {
    let no_child = said(
    let none_is_known = (None, vec![format!("{PRIVATE}{KNOWS_OF_NONE}")]);
    let note = (d.notes.iter().map(|(_, n)| n.as_str()))
    let numbers: Vec<String> = (100..130).map(|k| k.to_string()).collect();
    let numbers: Vec<String> = (100..300).map(|k| k.to_string()).collect();
    let numbers: Vec<String> = (from..from + n).map(|k| k.to_string()).collect();
    let of = |ty: &str, line: &str, body: &str| {
    let of_two: Map<String, String> = [
    let opened = of(hypothesis, "unfolding double\n", "cc steps 1");
    let over = |from: &str, ty: &str| {
    let passed = ("mod A\npub from L.A use T, F, G, open'\n", "L");
    let plain = run(&format!(
    let private_module = with(
    let public = "from «package».Base use ℕ, zero, suc\nunfoldable pub function : ℕ\nfunction = suc (suc zero)\n";
    let public = ("pub mod A\n", "L.A");
    let quoted = (d.notes.iter())
    let reads = |line: &str| {
    let refused = check(
    let refused = decl(&refused, "t").errors[0].words().into_owned();
    let rest: Vec<String> = (TRIAL_RUNS as usize..links)
    let row = "first_of (assumption, cc)";
    let rows = [
    let run = |above: &str, no_whole_path: bool| {
    let said =
    let said = "With `use L as X` added to the file's header, the line under this declaration's signature could read `unfolding X.function`. (This file cannot name `L.B`. `L` passes on the definitions of `L.B` that the line names.) antt has not tried these lines. (A `use` line";
    let said = d.errors[0].words();
    let said = decl(&c, "t").errors[0].message.finding();
    let said = format!(
    let said = format!("{:?}", c.stopped.as_ref().map(|e| e.message.finding()));
    let said = format!("{:?}", d.errors[0].message);
    let said = |name| decl(&c, name).errors[0].words().into_owned();
    let said: Vec<String> = antt_terms::with_large_stack(move |stack| {
    let sentence = lines
    let sentences = [
    let spares = "own : ℕ\nown = through\n\nt : Two zero own\nt = two zero through\n";
    let spelled = |c: &Checked| {
    let spelled = |uses: &str, line: &str| (Some((uses.to_string(), line.to_string())), Vec::new());
    let spelled = |uses: &str, line: &str| Some((uses.to_string(), line.to_string()));
    let still: Vec<&str> = h
    let stopped = check(
    let stopped = stopped
    let stuck = hypothesis.replace("→ n ≡ zero", "→ double zero ≡ zero");
    let sub = |ty: &str| {
    let t = n.decls.iter().find(|d| d.name == "t").expect("reported");
    let tests = format!(
    let text =
    let text = "data N : Type 0 where\n  z : N\n  s : N → N\n\ndbl : N → N\ndbl n = n\n\n\
    let text = "from L.Base use ℕ, zero, suc, Two, two\nuse L.A as X\nuse L.B as Y\n\nt : Two X.function Y.function\nunfolding X.function\n  Y.holey\nt = two (suc zero) (suc (suc zero))\n";
    let text = format!(
    let text = format!(
    let text = format!(
    let text = format!("{PRE}{text}");
    let text = |uses: &str, goal: &str, line: &str| {
    let through_d =
    let told = antt_terms::with_large_stack(move |stack| {
    let told = format!(
    let told = of(many, "", "cc (listed n) steps 1").1;
    let told: Vec<_> = d.errors.iter().map(|e| e.kind.clone()).collect();
    let two_passers = among(&[
    let under_a_cover = |uses: &str, line: &str| {
    let under_few_steps = |first: &str| {
    let uses = "from L use ℕ, P, one, other, shut\n\nt : P one → P shut → P other\nt p q = search steps 1\n";
    let uses = "use L.A as X\nuse L.B as Y\n\nfunction : ℕ\nfunction = zero\n\nthird : ℕ\nthird = suc (suc zero)\n";
    let uses = "use L.A as X\nuse L.B\n";
    let via = "from G.Via use by as through\n";
    let whole = help(d).refusal.as_deref().expect("the run was refused");
    let whole = reads_two(
    let whole = |words: &String| sentences.iter().any(|it| words.contains(it));
    let with = h.with_use_lines.as_ref().expect("use lines");
    let with = |module: &str, text: &str| {
    let with = |name: &str| {
    let with = |others: usize| {
    let with_lines = help(n.decls.iter().find(|d| d.name == "t").expect("reported"))
    let words = d.errors[0].words().into_owned();
    let words = d.errors[0].words();
    let words = d.errors[0].words();
    let words = d.errors[0].words();
    let words = d.errors[0].words();
    let words = d.errors[0].words();
    let words = decl(&c, "t").errors[0].words().into_owned();
    let words = e.words();
    let written = reads("unfolding Q.function\n");
    let written = reads_two(by_one, "A.function", "function", &format!("{line}\n"));
    let written = reads_two(by_two, "A.function", "function", &format!("{line}\n"));
    let written = reads_two(uses, "X.function", "third", &format!("{line}\n"));
    let written: Vec<Option<&str>> = h.added.iter().map(|a| a.written_as.as_deref()).collect();
    let written: Vec<Option<&str>> = h.added.iter().map(|a| a.written_as.as_deref()).collect();
    modules.insert(
    modules.insert(
    modules.insert(
    modules.insert(
    modules.insert(
    modules.insert(
    modules.insert(
    modules.insert(
    modules.insert("L.B".to_string(), b);
    modules.insert("L.B".to_string(), b);
    modules.insert("L.E".to_string(), "pub use L.B as BB\n".to_string());
    modules.insert("L.E".to_string(), "pub use L.B as BB\n".to_string());
    names.sort();
    one_of_a_module.insert(
    one_of_a_module.insert(
    one_of_a_module.insert(
    one_of_two.insert(
    out_of_reach.insert(
    out_of_reach.insert("L.C".to_string(), through_d.to_string());
    passed_on.insert(
    private_definition.insert(
    reads_two_as(uses, one, other, line, false)
    renamed.insert(
    renamed.insert(
    run(&format!(
    shut.insert("L.C".to_string(), from_the_parent.to_string());
    Some(line.lines().next()?.replace(['`', ','], ""))
    struct Gives;
    two.insert(
    two_pass.insert(
    two_pass.insert(
    use crate::elab::error::ElabErrorKind as EK;
    use crate::elab::error::ElabErrorKind as EK;
    use crate::elab::error::ElabErrorKind as EK;
    use crate::message::{ImportRefused, PathCame, WhyNot};
    use crate::plugin::{Bracket, Plugin, PluginModule, Plugins, Refusal, Scope, WithPlugins};
    use crate::report::{LineName, WithUseLines};
    use crate::{artifact::Validity::StandsAsJudged, session::CheckedFile::Held};
    use HelpOutcome::{Admitted, StillRefused};
    with.written_here("mid.P", "own", "mid.P.own");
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
    });
    });
    });
    });
    });
    });
    });
    });
    });
    });
    });
    });
    });
    });
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
  abbrev pub Both : ℕ → Type 0
  abbrev pub Ent' : ℕ → ℕ → Type 0
  Both a = E a a
  Ent' a b = E a b
  lem n = mkE (longer n zero) (barred n)
  lem n = mkE (sealed n) (sealed n)
  mkE : (a b : ℕ) → E a b
  mkE : (a b : ℕ) → E a b
  mkW : (n : ℕ) → W n
  mkW : (n : ℕ) → W n
  pub lem : (n : ℕ) → Both (sealed n)
  pub lem : (n : ℕ) → Ent' (longer n zero) (barred n)
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  zero : ℕ
  zero : ℕ
";
";
";
";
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
//! abstract definitions that it waited on, as data, and the session says what came of running the declaration again with them unfolded.
//! Which `unfolding` line does a refused declaration need? (spec §4.14, "What a refusal asked for".) A refusal holds the
///
/// "one name per module in a file".) The line writes the whole path behind `package.`, which nothing hides. Where the session cannot
/// "other" names, nor of a line to be written. Two added, one of them so, in a run that was refused. One added that has a name, where a
/// (`THE_HELP_TAKES_NO_WHOLE_PATH`).
/// (The comparison that had to WAIT is tried over the native numbers: `a_false_test_of_two_numerals_is_told_as_the_empty_type`,
/// (Where the session cannot tell whether the line may write a whole path: `THE_HELP_TAKES_NO_WHOLE_PATH`.)
/// (Where the session cannot tell whether the line may write a whole path: `THE_HELP_TAKES_NO_WHOLE_PATH`.)
/// (Where the session cannot tell whether the line may write a whole path: `THE_HELP_TAKES_NO_WHOLE_PATH`.)
/// (Where the session cannot tell whether the line may write a whole path: `THE_HELP_TAKES_NO_WHOLE_PATH`.)
/// [`reads_two`]. `no_whole_path`: the help takes no whole path for a name, as where the session cannot tell whether a line may write one
/// [`what_two_notes_spell_out_can_be_written_together`] where a module stands for another that the file cannot name: it too has one name
/// `A.B.z` is the constructor `z` of the type `B` behind the qualifier `A`, and `N.Top.z` is refused beside a type `N`. What the note writes is
/// `crates/antt/tests/cli_native_flag.rs`. Over these unary ones the solver's own record of it reads `Empty` already.)
/// `keep` and three that do not matter all four are named and tried together; with five, nothing is said, as a list of all the lemmas of
/// `mod _` block, and its head is the block's own `abbrev`, cited by its twin, which has as many arguments as the call on the other side. Beneath them
/// `package.`, not `package.package.open`, which antt refuses.
/// `pub use` there is no such path, and no line.
/// `pub`, and a definition that is not `pub` itself, can be reached through an abbreviation, and no `use` line of the file can bring either in from its own module. Written
/// `sealed` unfolded the comparison does not end within any limit here. The run stops at the share, and the help says that it came to no verdict.
/// `search` and `cc` ask as the rewriting tactics do. `search`: the goal is stuck at its head. `cc`: the goal is stuck on its way to a path
/// `t : keep (k ∷ … ∷ []) ≡ k ∷ … ∷ []` by `refl`, over the `n` numbers from `from` on, where `keep` is the identity on lists and abstract.
/// `t` of `c` is told so.
/// `vin` and `vproj` ask for what the type is stuck on.
/// A `_` stands applied to a proof for each definition on the line, so in a run's refusal it has one more than in the declaration's own.
/// a `NotStructural`, and the type of its second as a `TypeMismatch`. With the guard taken out both are told. (No text is known in which the order
/// A call asks for what its goal, its list and the types around name: a line tells that, with no trial.
/// a call of the block's own `abbrev`, cited by its twin: one argument, against the two of `E n n`. Left folded, the two are unlike, and nothing is asked for; no
/// A chain of `n` abstract types, each of which is the next, the last a pair of numbers; and a pair at the first.
/// A comparison that had to wait for a metavariable, and failed once that was solved, asks as one that fails at once does. `a` is checked
/// A composition's tube that starts at its cap only where a definition unfolds: the refusal asks for it, as a path's boundary does.
/// A declaration with a hole, refused for want of a name: with the line the refusal is gone and the hole is left.
/// A declaration with a probe is not run again.
/// A definition that the file has no name for comes in through another module's abbreviation, and no `use` line names its module. The line writes it by its
/// A definition that the module may not unfold does not end the search for what a refusal waits on. The found side comes from a lemma of a
/// A field that names a declaration which was not admitted is no wrong field: the record value ends there, and the declaration is skipped as before,
/// A large type of the part after a wrong one is looked at as a graph: as a tree this one has 2⁴⁰ nodes.
/// A lemma for the searches below, a type that is computed from a Boolean, and a second abstract Boolean behind the first.
/// A limit that is met in a field after a wrong one does not take the refusal's place: the declaration is refused for its fault. The control: with the
/// A line that the text has already is kept as it is written, also where it goes on over a second line of the text.
/// A longer spelling that cannot be written where the line stands is not advised. A block's parameter hides the library that the whole name begins with, or a qualifier whose
/// A module that the header brings in under a name can have no second one, so no `use … as` line is spelled out for it: here both that name and
/// A named pattern for which the type has no implicit argument: no line cures it, so it asks for nothing, and what is left of the type, which nothing has
/// A pattern that does not fit the type of its place, where that type is only sealed: the refusal asks for the definition that the type
/// A proof by computation over a path type, where neither side's normal form can be computed and the two sides' heads are not stuck. What a
/// A proof by computation with no line: the refusal asks for the definition that stands between the two sides, the run with it on the
/// a proof would point at nothing.
/// A real mismatch of that kind, with no abstract definition in the way, still asks for nothing and costs no run.
/// A run that is refused in the words of the declaration's own refusal does not have them said again, and the note says what antt then
/// A run that was refused too, with something unfolded for which antt knows no name: the note says what was unfolded, and why it shows no line.
/// A search that finds nothing because the goal is stuck asks for what the goal is stuck on: `simp`, `rw` by a term and by a lemma whose
/// A search that finds nothing in a goal where nothing is stuck asks for nothing, and costs no run. Nor does an abstract definition
/// A side that holds a metavariable has no normal form that a later task could compute. The two sides are then walked as the
/// A side that holds an unsolved `_` cannot be evaluated by a later task, but the half that is stuck holds none, and is computed.
/// A side that is plainly its own normal form is walked with the other like any: where the two differ for good, an abstract
/// A stuck call whose case is too large has no normal form, and is still shown computed: where nothing else is found the walk goes by that, and sees through `via` beneath the binder.
/// A tactic's refusal names what its goal waits on and the module may not unfold, if nothing can be unfolded. `rw` and `simp` with no last term ask as the others do. A trial that passes is told in front.
/// A text that has a definition under another name keeps that name on the line that it is told.
/// A trial run is advice, made when the refusal is in hand, so it gets a share of a task's steps and not all of them. With
/// A trial run that leaves only the text's own holes was refused no more, so its line leads as an admitted one's does.
/// A type that is wanted in head form and waits on a definition that the text does not mention at that place: `Pick` is on
/// A wrong proof is not helped: with the definition unfolded the two sides differ for good, nothing more is asked for, and
/// abbreviation of `L.B`'s; `L.D` passes `L.B`'s on without the right to unfold it.
/// After a tactic's refusal in a `let`'s value the body is read with a hole for it, so a comparison that needs the value is not told. It is not read where it could solve a blank, nor after plain data.
/// all the same, the first `use` line stops the check of the whole file. So no line is spelled out, and the note says what is wanting.
/// An `abbrev` is told what a line does to it.
/// An entry of `simp`'s list that does not unfold is asked for like anything else that a refusal waits on, so the line comes as the file
/// An import cycle is told by the modules' names as a text must write them.
/// and it can be written. Behind another name for the module the shorter one can.
/// Another module's `abbrev` with an `unfolding` line unfolds where the names of its line do, so those are advised, if this module may unfold them all.
/// another module, from which the line does take something, it gets its line for that.
/// antt tries what its own hint advises. A λ against a variable: neither waits on anything, so the walks find nothing, and the
/// argument apart and never looks at its second; `program` hides `flag'`, an abstract number, from whoever reads the text.
/// argument is left open. The refusal's own words do not move.
/// At such a limit the wrong parts of the tuples inside are told too.
/// behind a module that was passed on it writes `Q.AA.f`.
/// beside a `refl`. The control: a short one is
/// Beside a side that holds something undetermined, a normal form of more than 160 bytes is told by its beginning, in a clause AFTER the refusal's own
/// between those arguments is asked for, and not the definition that both wait for. (`pred` is on the line. To unfold `twice` is to unfold `double` too, which its own line names.)
/// Both sides hold a blank beneath a binder, where no head form is had, or a number that is too large to compute. They are computed around it.
/// both sides hold a call that is still folded, so the refusal is also told what the two compute to; and they differ for good.
/// Both sides wait for one abstract definition through an elimination, and differ in what its call is applied to: what stands
/// both sides: no run bore that hint out, so it does not lead.
/// by two lines is one entry, with the marks of both" (s3): in either order the name may stand on a line, and the help advises it.
/// can write it. (Guards against a known fault, in which the refusal asked for nothing, and its advice spelled the line by the name that the definition was
/// can write it: behind its module's qualifier, behind another name for the module, by the name that `as` gives it, or bare.
/// coercion to its line of types and then to the term that it carries, a composition to its type and then to its cap, and `vproj`, `cap` and `tcoe`
/// count that stands in the goal and is not waited for: beneath `double`'s stuck call, which is asked for, `flag` is not looked at.
/// declared by, `unfolding function`, which this file cannot write.)
/// definition are the same, and so is its report.
/// definition further in is not asked for, and nothing is run.
/// definition, though the file may name the module.
/// Definitions that unfold everywhere: `big n` is 2ⁿ, whose normal form takes more steps than a display may for `n = 18`; `pick` takes its first
/// does not know. (`big 18` is not `zero`, whatever unfolds.) So too where the text names `flag'`: the declaration's own refusal then goes on
/// done. One that is marked can.
/// Each run shows one link more. As many runs as [`TRIAL_RUNS`] are made: a chain of so many is told its line.
/// Each wrong field of a record value is told, in the order in which the fields are read. A field whose
/// errors with the test for an overlap taken out, and the second with the test for the place taken out of `Elab::horizon`.
/// evaluated when the constant is gone. (`big 18` has too large a normal form.)
/// every number to zero.)
/// field, and the signature that a clause's pattern binds from.
/// field, or a comparison that waited and failed at a later place.
/// first arguments differ for good, and something stands between the second.
/// first field right, the second does meet the limit.
/// first, against `P (pick ?n zero)`, which waits for `?n`; `b` decides `?n` to be `flag'`; and `pick flag' zero` is stuck.
/// for the words alone: there are no terms to look through, so the advice is about what the declaration's text mentions, the refusal
/// From another module a definition that is not marked `unfoldable` cannot be added: nothing is run, and the note says what can be
/// half is stuck on shows in its head form, which leaves `big 18` as it stands: also under a constructor, where the text does not
/// head form is computed either, since the side holds something undetermined. With the body put in it is `E (sealed ?) (sealed ?)`, and `sealed` stands against `n`.
/// heads as quoted. So a test that is false is told as the empty type that it computes to, beside a `tt`; and a name that
/// heads is asked for, and that is `flag`. So too where `Pick` unfolds because a name on the line entails it: `Pick2`'s own line names it.
/// Here neither side is stuck on the definition: it stands in a case of a call that waits for a variable.
/// holds that as what it may wait on, and the trial run is made as ever.
/// hole in a later field still shows its goal.
/// In a quoted side a definition that is on the line can stand folded. It does unfold there, so it is not said to be waited on, and the
/// In a signature no `unfolding` line counts, so the hint there advises other things, what to write first.
/// in all the notes of the file. (A second form kept, note by note, the name of the module that it stood for. Then one parent had two
/// is told after it. The control: with the first field right the second is told as ever. A comparison that failed at a LATER place of
/// its whole name: the line brings something else of the module, or a block's parameter hides the qualifier. And
/// keywords: a text has `«package».open` for the path (after a dot a name needs no marks), and `mod «open»`.
/// libraries is spelled like that name's first segment, the whole name stands behind `package.`, as it does in a printed term. Bare, it is not read as the definition there:
/// line is admitted, and the declaration is refused all the same. Nothing of the run is left in the kernel.
/// line mends that, and the sentence leads, with the constructor's type and the type that it is checked against. In `mended` the line is all that is missing, and the hint leads.
/// line that begins with what it is. So whoever sees only the beginning of each line sees what to write, where the two differ, and how each type begins.
/// longer in view, so nothing of either side is computed, as for normal forms. What the form names is asked for.
/// looked at, is not computed for it.
/// lost this.)
/// mention the definition, and where the halves are two calls of one function whose arguments differ for good.
/// module has no item of its own; a `use` line brings a name that is spelled like the library, so that the whole name is no path.
/// module's whole path, which is read with no `use` line. Written, the line is admitted.
/// Modules for the tests of how a line writes a name: `L.A` and `L.B` each have an `unfoldable` definition `function`; `L.C` has an
/// name of the text's own line could not be read.
/// names `double`; `flag`, a Boolean; `Pick`, a type that is computed from a Boolean.
/// names, or two modules one, and what two notes spelled out, written together, stopped the file.)
/// Nor is the OTHER side computed then, though it holds nothing undetermined and has another head. Were it, and did its normal form take too long, what
/// Not so where a side mentions the constant that an `unfold … in` of the declaration stands for: after the task that constant is no
/// Nothing about the message changes: it says that the sides could not be computed.
/// nothing is shown, and no raw eliminator; where it is short, it is quoted whole. The plain reading has the plain text's beginning in both cases.
/// occurs nowhere in the file's text: `X` does, here, and in the later texts `X1` does too, as a declaration, as a parameter of the block around
/// Of a run in which the search found no proof either, the note quotes the beginning alone.
/// of the two decides whether the declaration is admitted.)
/// Of two calls of one abstract definition, ALL the arguments are walked before the definition itself is thought of: the
/// Of two wrong fields of one record value the earlier is told first, though its comparison had to wait and the later one's failed at once; the later
/// On one line the advice on a definition that does not unfold stands last, after both types, as ever. In lines the tried line stands first, and each type ends a
/// on with the right to unfold, if the file's imports reach that module and the file can name it. Written, the line is admitted. With a plain
/// or by a road without the right to unfold it.
/// own module. The line writes the one that such a line may write. With the first road alone it writes the whole path of the definition's own module.
/// pasted into the file, and is read as the definition.
/// refusal quotes them: `?A × ?B` against `Pick true` asks for `Pick`.
/// refusal's words say that `both` does not unfold here. That is asked for and tried. Where the two are different whatever unfolds, the
/// sentence, whose first words stay as they were. So a long function type behind a name shows as a function type,
/// So are two sides of which one takes more steps to compute than a display may take: each holds `huge`, 2¹⁸ written out.
/// So does a tube that agrees with an earlier one only there, and a face of a system. The two sides are called by
/// So does a type that was synthesized and is then taken apart: what is applied, what is projected from by place or by
/// so they are one text.)
/// So too for a definition that has a hole, whose row is not an abstract definition's.
/// So too the hint of a refusal that wanted a type in head form and found it stuck, "to compute this type further antt would have to unfold …". That the
/// So too where the run's limit stops the call, and where the host wants no help; a name is told only if the text can write it on a line.
/// So with the components of a tuple.
/// spells the `use` line that would give it one and the `unfolding` line as it would then read. Written, the two are admitted.
/// stand two transparent calls of unlike lengths, which hide `sealed`, and a metavariable against a call of `barred`, which this module may not unfold. No line of
/// stand, differ for good, and so the function is asked for. (A first form of the change above took them for "nothing to be had", and
/// stands for a function type is told as that type, beside a `refl` whose arguments are open. The control: under one head, `◌≡◌`, nothing is computed, since it would only unfold that head on one side.
/// tell whether it may, the note falls back on its general sentence, and what that says can be done.
/// That advice is about what the text mentions, whether or not the refusal waits on it. So it is given only where few definitions would be tried: with
/// The `use` line that the note spells out is held to what a `use` line of the file is held to. A definition in a module whose `mod` line is not
/// the declaration (a first form offered that one), and in a comment. The definition came in through another module's abbreviation,
/// The file cannot name the module that declares the definition: its `mod` line is not `pub`. The line writes the definition by the whole path of a module that passes it
/// The first error keeps what is computed for its words after the task, and with that what it asks for, whatever is told after it: another wrong
/// the fixture `reject/clauses/ASiblingsSecondIndexIsTypedOverTheFieldsFirstTwin`, in which a sibling's call fails late twice: its first index as
/// the help no line, if the declaration does without it.
/// The help of a refusal that is kept is read from the record, and is not worded again. The run that made it could not tell whether a line may write a path; a later run could, and says what the first said.
/// The hint on a definition that does not unfold names what the text mentions, whether or not the refusal hangs on it. It leads the lines only where a
/// the library's are hidden where the line stands. (A third form spelled one out, and a reader who pasted it had the whole file stopped:
/// The line that it is told does admit it.
/// the line, and `Pick flag` waits on `flag`. The line is given whole: what is written first, then what is added.
/// The module `M` beside [`two_functions`]: `uses`, then `t` at `Two {one} {other}`, which is `two 1 2`, with `line` under its signature.
/// The module that passes the definition on is private too, and the file comes to it through a row of its parent. And a definition that is passed on with no right to unfold costs
/// The names on the line of `d`'s refusal that tells what is sealed.
/// The note names a definition by its whole name too, and so do the words of a refusal that wants a type in head form. Where something nearer than the
/// the note says that the trial run was refused too.
/// The note where no line is given, each sentence written out. One definition added, for which antt knows no name: nothing is said of
/// the refusal asks for would be sought in head forms over that side's context, and a part of the open side that names the constant would be
/// The rest of the note: the whole name by which it tells of a definition that it has no name for has its module as a text must write it.
/// The same where the variable is bound anew by a split on a path constructor before it, so that its type is asked for with that split's cubes opened.
/// The second text is under a binder of the term's own, the next two under a dimension and a face. In the last
/// The sentences on why a module cannot be named: each states a module as a text must write it, its head too. The last is antt's own advice for a path behind
/// The sentences on why no `use` line can be written state a module's name as a text must write it: a library called `package` and a module called `open` are spelled like
/// the session goes on to another attempt at the declaration, and it goes by the first error. The text is
/// The short names of what `d`'s first error asked for.
/// The side that holds nothing undetermined is computed for the refusal's words, though the other side holds something, if the two have different
/// The stuck part may stand below the goal's head, and one definition behind another: each run's refusal asks again.
/// The table of a plug-in's module hides a row that is not `pub`, like any other module's, so no `use` line is spelled out for such a
/// the text than the refusal is told after it, one between two refusals between them, and of two that failed both are told.
/// The trial runs add definitions, not names: so the test of a line that antt advises is to write it. Each name stands on it as the file
/// The two count as the same words, and are not said twice. (A face's proof is not written,
/// The walk between a refusal's two sides puts a twin's body in for its call. The found side comes from a lemma of a `mod _` block, and is
/// The words have steps of their own: under each step limit at which such a refusal is found, it says all that it says under none.
/// this module can name `barred`: the search goes on, and the line that is needed is tried.
/// Three cases of comparisons that waited and failed. The first was seen to give two
/// to a function that is stuck on `flag'`. What the value is stuck on is read off the value, so it is asked for all the same.
/// To unfold `twice` is to unfold what its own line names, so `double` is never asked for.
/// to what they take apart. In none of these texts does the refused declaration mention the definition, so no hint names it.
/// told whole and in front, and gets no such clause.
/// trial run that unfolded nothing but what it names was refused no more. Here the two lists differ in a number, so unfolding `keep` mends nothing:
/// trial says so. The arguments of a variable's call are no ground to give up: `g zero` and `g (suc zero)` are equal at a record type with no fields.
/// Two `use` lines bring one definition under one bare name, one of them by a road without the right to unfold it. "The same thing brought
/// Two calls of one abstract definition whose arguments differ for good: the definition itself is asked for. (`const` takes
/// Two calls of one abstract definition: what stands between their arguments is asked for first.
/// Two calls of one abstract function whose arguments are both too large to read back, and stuck on nothing: those are walked as they
/// Two calls of one function whose head forms are too large to read back are passed over, and the calls within them are computed.
/// two can differ. Here the run that is admitted unfolds `secret`, which the text does not mention, and the hint is about `double`, which stands alike on
/// Two roads to one definition: `function` through `L.D`, whose `pub use` does not pass the right to unfold on, and `Y.function` from its
/// Two types that take too long to write out are quoted as far as they were written out. Those terms are
/// type hangs on a wrong field's value is not read, so nothing is said of it that may only follow from that fault; the fields after it are read. A
/// type is stuck is known; that the cure is to make it compute is not. In `uses` a call has an argument too many, so a constructor stands where a proof is wanted: no
/// type; or it is a path, and an end of it is stuck on `double`, which computes once the hypothesis has joined `n` to `zero`. The refusals keep their kinds.
/// Under `mod _ (A : ℕ)` nothing can be written behind the qualifier `A`, on a line either: that spelling is not advised. The whole name is,
/// waits on, as the elaborator's other refusals about a type's shape do. One row for each site that asks.
/// walk finds nothing: with `Pick` on the line, `?A × ?B` against `Pick flag`. Then what the two sides' values are stuck on at their
/// What a run has built up before it is stuck can be too large to read back: `keep` takes a tree of 2²⁰ leaves apart and hands half of it on
/// What a trial run adds to the line is what stands between the two normal forms. The hint names what the text mentions and the printed terms show. The
/// What is advised is the whole path, behind `package.` where its first name is hidden. Written, it is admitted.
/// What stands below a declaration that was run again is what stands below one that was not: the content hashes of a later
/// What the `unfolding` line takes from a module, the file may come to write some other way; then that module gets no `use` line. Where it goes on to stand for
/// What the declaration's own text binds is not in scope on its line: a λ that binds `function`, or `A`, hides neither spelling there.
/// What the note without a line spells out can be written: the `use` lines into the header, the line under the signature. The name after `as`
/// what they are where the session tells what they compute to.
/// What two notes of one file spell out can be written together: a module has one name in all of them, and two modules have two.
/// whatever its later fields are.
/// Where a `use` line names a definition's module and brings the definition under no name that can be written at the place, the line writes
/// Where no abstract definition stands in the way nothing is asked for and nothing is run.
/// Where nothing in the goal is stuck they ask for nothing, and no run is made.
/// Where one of the comparisons that waited and failed is no last word on the text, the first in time is told alone: by its kind
/// Where the runs give out, the note lists all that the definitions lead to, so that one more check is enough. With those names added the declaration is admitted.
/// Where the session cannot tell whether the line may write that path, no line is advised. The note says for which definition antt knows no name, and
/// Where the walk over a mismatch's two sides finds nothing, it is made once more, and "waits on" then follows the Kan operations too: a
/// where they differ leads, and the hint follows.
/// Whether it is told goes by the text with no call shown; what is told is the text with calls shown. Where that reads as the quoted side does, `Fam n`,
/// with a hint on `flag'`, which the run's does not have; in both it says that the comparison waits for `flag'`.
/// With no line at all it takes two rounds: `Pick` first, and then what `Pick flag` waits on.
/// With one link more, what the last run waits on is told, and not tried. The note gives the bound.
/// ℕ, pairs of types by a function of a Boolean, paths with `refl`, and four abstract definitions: `double`; `twice`, whose own line
abbrev pub Ent : ℕ → ℕ → Type 0
abbrev pub longer : ℕ → ℕ → ℕ
abbrev pub shorter : ℕ → ℕ
barred n = n
const HEAVY: &str = "abbrev twofold : ℕ → ℕ\ntwofold zero = zero\ntwofold (suc n) = suc (suc (twofold n))\n\nabbrev big : ℕ → ℕ\nbig zero = suc zero\nbig (suc n) = twofold (big n)\n\nabbrev pick : ℕ → ℕ → ℕ\npick zero m = zero\npick (suc n) m = zero\n\nflag' : ℕ\nflag' = suc zero\n\nabbrev program : ℕ\nprogram = flag'\n\n";
const PRE: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata Bool : Type 0 where\n  true false : Bool\n\ninfix 4 ◌≡◌\nabbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ\n◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\nabbrev refl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a\nrefl {a = a} = λ _. a\n\ndouble : ℕ → ℕ\ndouble zero = zero\ndouble (suc n) = suc (suc (double n))\n\ntwice : ℕ → ℕ\nunfolding double\ntwice n = double n\n\nflag : Bool\nflag = true\n\nPick : Bool → Type 0\nPick true = ℕ × ℕ\nPick false = ℕ\n\n";
const SEARCHED: &str = "abbrev plus : ℕ → ℕ → ℕ\nplus zero n = n\nplus (suc m) n = suc (plus m n)\n\n\
Ent a b = E a b
fn a_call_asks_for_what_its_types_name() {
fn a_chain_as_long_as_the_bound_is_told_its_line() {
fn a_comparison_that_waited_asks_for_what_its_sides_show() {
fn a_comparison_that_waited_asks_too() {
fn a_comparison_that_waits_and_fails_is_told_before_a_later_refusal() {
fn a_declaration_with_a_hole_is_told_its_line_too() {
fn a_declaration_with_a_probe_is_not_run_again() {
fn a_definition_behind_two_private_modules_is_written_through_a_row_or_left_off() {
fn a_definition_of_a_module_out_of_reach_is_written_through_a_module_that_passes_it_on() {
fn a_definition_that_the_file_has_no_name_for_is_written_by_its_whole_path() {
fn a_field_that_names_what_was_not_admitted_ends_the_record_value() {
fn a_form_of_a_v_type_asks_for_what_its_type_is_stuck_on() {
fn a_hint_leads_only_where_a_trial_run_bore_it_out() {
fn a_hint_on_a_type_that_is_stuck_leads_only_where_a_trial_run_bore_it_out() {
fn a_late_failure_that_is_no_last_word_is_told_alone() {
fn a_limit_in_a_later_field_leaves_the_refusal() {
fn a_limit_leaves_the_refusals_of_the_inner_tuples_too() {
fn a_line_that_goes_on_over_two_lines_is_kept_as_written() {
fn a_long_normal_form_is_told_by_its_beginning_after_the_refusals_own_sentence() {
fn a_longer_spelling_that_cannot_be_written_at_the_place_is_not_advised() {
fn a_module_gets_a_use_line_only_for_what_the_line_takes_from_it() {
fn a_module_spelled_like_a_keyword_is_stated_as_a_text_writes_it() {
fn a_module_that_passes_definitions_on_has_one_name_in_all_the_notes_of_a_file() {
fn a_name_on_the_second_line_is_kept_whatever_its_row_is() {
fn a_name_that_came_by_a_road_without_the_right_is_not_advised() {
fn a_named_pattern_with_no_implicit_argument_asks_for_nothing() {
fn a_pattern_at_a_sealed_type_behind_a_path_constructor_is_told_its_line() {
fn a_pattern_at_a_sealed_type_is_told_its_line() {
fn a_plain_side_that_differs_for_good_asks_for_nothing() {
fn a_proof_by_computation_is_told_its_line() {
fn a_qualifier_that_a_block_hides_is_not_advised() {
fn a_refused_run_without_a_line_says_what_it_unfolded() {
fn a_run_in_the_same_words(c: &Checked) {
fn a_run_that_is_refused_in_the_same_words_does_not_repeat_them() {
fn a_run_whose_refusal_differs_by_a_blanks_stars_alone_does_not_repeat_it() {
fn a_search_asks_below_the_head_and_again_after_each_run() {
fn a_search_asks_for_nothing_where_nothing_is_stuck() {
fn a_search_or_a_cc_asks_for_nothing_where_nothing_is_stuck() {
fn a_search_or_a_cc_that_found_no_proof_asks_for_what_the_goal_is_stuck_on() {
fn a_search_that_found_nothing_asks_for_what_the_goal_is_stuck_on() {
fn a_search_that_found_nothing_tells_what_the_module_may_not_unfold() {
fn a_second_search_in_vain_is_quoted_in_short() {
fn a_side_that_holds_nothing_undetermined_is_computed_though_the_other_does() {
fn a_side_that_is_too_long_to_compute_is_walked_as_it_is_quoted() {
fn a_side_with_a_blank_and_an_unfold_in_is_not_computed() {
fn a_side_with_a_metavariable_is_walked_as_it_is_quoted() {
fn a_side_with_an_unsolved_blank_does_not_hide_what_the_other_half_is_stuck_on() {
fn a_stuck_type_asks_for_what_it_waits_on() {
fn a_stuck_type_that_is_taken_apart_asks_too() {
fn a_trial_run_leaves_what_follows_as_it_was() {
fn a_trial_run_that_does_not_end_stops_at_its_share_of_the_steps() {
fn a_trial_run_that_unfolded_something_else_bears_no_hint_out() {
fn a_tube_that_does_not_start_at_its_cap_is_told_its_line() {
fn a_twins_call_is_read_through() {
fn a_whole_name_whose_first_segment_is_hidden_stands_behind_package() {
fn a_wrong_proof_gets_no_line_that_helps() {
fn added(h: &UnfoldingHelp) -> Vec<&str> {
fn after_the_last_run_what_is_still_asked_for_is_told() {
fn an_abbreviation_is_told_what_a_line_does_to_it() {
fn an_abbreviation_with_a_line_is_opened_by_what_its_line_names() {
fn an_entry_of_simps_list_that_does_not_unfold_is_asked_for() {
fn an_import_cycle_states_its_modules_as_a_text_writes_them() {
fn an_ordinary_mismatch_costs_no_run() {
fn arguments_too_large_to_read_back_are_walked_as_they_stand() {
fn asked(d: &DeclReport) -> Vec<String> {
fn beside_an_open_side_with_an_unfold_in_the_other_side_is_not_computed_either() {
fn calls_whose_head_forms_are_too_large_are_passed_over() {
fn chain(n: usize) -> String {
fn decl<'c>(c: &'c Checked, name: &str) -> &'c DeclReport {
fn each_round_adds_what_the_last_refusal_asked_for() {
fn each_wrong_component_of_a_tuple_is_told() {
fn each_wrong_field_of_a_record_value_is_told() {
fn each_wrong_part_is_told_under_a_type_that_doubles() {
fn help(d: &DeclReport) -> &UnfoldingHelp {
fn in_a_signature_the_hint_advises_unfold_in() {
fn in_lines_what_to_do_comes_before_two_long_types() {
fn kept(from: usize, n: usize) -> Checked {
fn no_line_is_advised_that_the_file_cannot_write() {
fn no_second_name_is_spelled_out_for_a_module_that_has_one() {
fn no_step_limit_cuts_the_words_of_a_tubes_refusal() {
fn no_use_line_is_spelled_out_for_a_private_definition_of_a_plug_ins_module() {
fn no_use_line_is_spelled_out_that_the_file_cannot_write() {
fn of_two_calls_of_one_definition_the_arguments_come_first() {
fn of_two_calls_whose_arguments_differ_the_definition_is_asked_for() {
fn reads_two(uses: &str, one: &str, other: &str, line: &str) -> Checked {
fn reads_two_as(uses: &str, one: &str, other: &str, line: &str, no_whole_path: bool) -> Checked {
fn run(text: &str) -> Checked {
fn sealed(d: &DeclReport) -> Option<String> {
fn sides_are_computed_as_far_as_they_go() {
fn sides_that_are_only_shown_computed_are_walked_so() {
fn the_advice_for_types_that_are_not_written_out_is_bounded() {
fn the_arguments_of_a_call_are_taken_together() {
fn the_first_error_keeps_what_it_asks_for() {
fn the_help_of_a_kept_refusal_is_not_worded_again() {
fn the_line_of_a_trial_run_that_leaves_only_holes_leads() {
fn the_line_that_is_advised_can_be_written() {
fn the_line_that_is_told_is_enough() {
fn the_line_writes_a_name_the_long_way_where_there_is_no_shorter() {
fn the_note_without_a_line_says_nothing_that_is_not_so() {
fn the_notes_whole_names_state_a_module_as_a_text_writes_it() {
fn the_right_to_unfold_counts_whichever_use_line_brings_it() {
fn the_written_names_stay_as_they_are_written() {
fn two_functions() -> Map<String, String> {
fn two_heavy_sides_that_differ_for_good_ask_for_nothing() {
fn two_terms_that_wait_for_one_definition_are_walked_on() {
fn two_types_that_are_not_written_out_still_get_their_advice() {
fn what_a_name_entails_is_not_added() {
fn what_a_refusals_own_hint_advises_to_unfold_is_tried() {
fn what_a_side_is_stuck_on_below_its_head_is_asked_for() {
fn what_a_stuck_kan_operation_waits_on_is_asked_for() {
fn what_a_value_is_stuck_on_is_asked_for_though_its_head_form_is_too_large() {
fn what_follows_a_let_whose_proof_was_not_found_is_told() {
fn what_is_sealed_is_told_where_no_trial_runs() {
fn what_may_not_be_unfolded_does_not_end_the_search() {
fn what_the_body_binds_hides_nothing_on_the_line() {
fn what_the_module_may_not_unfold_is_told_and_not_tried() {
fn what_the_note_without_a_line_spells_out_can_be_written() {
fn what_two_notes_spell_out_can_be_written_together() {
fn what_unfolds_at_the_refusal_is_not_asked_for_and_what_the_value_is_stuck_on_is() {
fn where_the_runs_give_out_all_that_the_definitions_lead_to_is_told() {
fn which_late_failures_are_told() {
fn why_a_module_cannot_be_named_states_it_as_a_text_writes_it() {
from L.Low use ℕ, E, W, sealed, lem
from L.Low use ℕ, zero, E, mkE, W, Ent, trans, barred, sealed, shorter, lem
infix 4 ◌≡◌\nabbrev pub ◌≡◌ : ℕ → ℕ → Type 0\na ≡ b = (i : 𝕀) → ℕ [ i = 0 ↦ a | i = 1 ↦ b ]\n
longer n _ = sealed n
mod _ (k : ℕ) (w : W k) where
mod _ (k : ℕ) (w : W k) where
pub barred : ℕ → ℕ
pub data E : ℕ → ℕ → Type 0 where
pub data E : ℕ → ℕ → Type 0 where
pub data W : ℕ → Type 0 where
pub data W : ℕ → Type 0 where
pub data ℕ : Type 0 where
pub data ℕ : Type 0 where
pub shut : ℕ → ℕ\nshut n = n\n\nunfoldable pub ajar : ℕ → ℕ\najar n = n\n
pub trans : {a b c : ℕ} → Ent a b → Ent b c → Ent a c
sealed n = n
sealed n = n
shorter n = n
t : (k : ℕ) (w : W k) (n : ℕ) → E n n
t : (k : ℕ) (w : W k) (n : ℕ) → Ent (shorter n) (barred n)
t k w n = lem k w _
t k w n = trans (lem k w n) (mkE _ _)
trans {a} {b} {c} _ _ = mkE a c
unfoldable pub off : ℕ → ℕ\noff n = n\n\nabbrev pub far : ℕ → Type 0\nfar n = off n ≡ zero\n";
unfoldable pub sealed : ℕ → ℕ
unfoldable pub sealed : ℕ → ℕ
use antt_text::digest::Hashed as _;
use crate::elab::error::Related;
use crate::hash::Map;
use crate::report::{HelpOutcome, TRIAL_RUNS, TRIAL_SHARE, UnfoldingHelp};
use crate::session::{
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
}
}
};
