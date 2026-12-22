



















































                    "A",
                    "pub data Un : Type 0 where\n  u : Un\n\npub one : Un\none = u\n",
                    hint: Some(hint), ..
                "`A` is already a name of this module (a `mod` line declares a child module of that name), {ONE} or the child module (only a definition or an axiom may be spelled like a child)"
                "`A` is already a name of this module (a `use` line brings a module under it), {ONE}, or bring the other in `as` another name"
                "`A` is already a name of this module (the library has a child module of that name), {ONE} or the child module"
                "`Low.N.z` is a constructor of data type `Low.N`, and a constructor has no body to unfold: {}",
                "`N.below` is a name for a definition that antt derives for a data type, and such a definition computes everywhere, so it needs no `unfold`: {}",
                "`N.z` is a constructor of data type `N`, and a constructor has no body to unfold: {}",
                "`Prim.Axiom`: module `Prim` has no `Axiom` that can be named from here (`Prim.Axiom`, the built-in axiom module, is brought in here as `{under}`: write `{under}.…`)"
                "`R.f` is generated for record `R` and computes everywhere, so it needs no `unfolding`: {}",
                "`x` is already a name of this module (a `use` line brings it), {ONE}, or bring the other in `as` another name"
                "`{name}` is not a definition: only a definition has a body to unfold, so `unfoldable` has nothing to pass on here; remove the word"
                "the field `snd` of record `{stated}` is private to the record's module and the modules below it; to be named from here it wants `pub` in the record's declaration (`pub snd : …`)"
                "ui",
                "{entry}: {matter}"
                &*marks,
                &*refused.written,
                &*write.module,
                &*write.path,
                &why_is
                (
                ("B", "pub from A use one as uno\n"),
                (None, None, "L"),
                (None, None, "L.Nat.P"),
                (None, None, "P")
                (Some("L.A"), "L.A"),
                (Some("L.A"), "L.A"),
                (Some(stood), stood),
                (whole, whole.map(|_| "L.A"), name)
                (whole.as_deref(), whole.as_ref().map(|_| "L.A"), member_is),
                ),
                ..
                ..CheckOptions::on(stack)
                ..CheckOptions::on(stack)
                ..GuestScope::default()
                ..GuestScope::default()
                .by_the_path("L.A")
                .collect();
                .collect();
                .expect(&entry);
                .expect_err("a definition has no such member");
                .map(|e| code(e).map_or_else(|| e.words().into_owned(), String::from))
                .map(|e| e.words());
                .map(|module| ImportLine::new(*module, Span::default()))
                .or_else(|| c.decls.iter().find_map(|d| d.errors.first()))
                .or_else(|| c.decls.iter().find_map(|d| d.errors.first()))
                .renamed("…"),
                .then(|| format!("{entry}SAID {}", told(&package, "M", entry))),
                Finding::NoSuchNameBehindAModule {
                flags,
                it_is: Is::ADerivedName,
                matter.contains(&format!(r#""line":"{line}""#)),
                name
                name: "Prim.Native.Lends",
                name: "Prim.Native.Lends",
                natives,
                natives: antt_terms::native::NativeSet::none_of(registry),
                other => panic!("{other:?}"),
                panic!("no matter: {}", refused.message)
                panic!("no matter: {}", refused.message)
                panic!("{finding:?}")
                path,
                refused.from.as_deref(),
                refused.why.name()
                remove("unfold")
                remove("unfold")
                remove("unfolding")
                remove("unfolding")
                source: "pub data Lent : Type 0 where\n  lent : Lent\n",
                source: "pub data Lent : Type 0 where\n  lent : Lent\n",
                uses: super::leaves(&["B.{uno.more}"]),
                uses: tree.unwrap_or_default(),
                write.module_as.as_deref()
                written,
                } => ((**hint).clone(), refused.message.finding()),
            " (a binder's dot is followed by a space: `nothing. t`)"
            "; a `use` line of this file names the module `L.B.Nat`, which is brought in as `N`: write `N.b2`",
            "; a `use` line of this file names the module `L.B.Nat`: write `L.B.Nat.b2`",
            "; a `use` line of this file names the module `Prim.Axiom`: add `use Prim.Axiom`, if `Axiom` names nothing else in this file",
            "; {}",
            "`(x → h)` names the induction hypothesis of a recursive constructor field, and a part of a tuple or a record is not one — write a name there (and match it with `elim` on the right if needed)",
            "`(← e)` is no term here: to turn an equation round, write `sym e`, from a path library (`←` does that only to an entry of a tactic's list, `rw (← e) t`); to run an action first, write it in a statement of a `do` block. (The name `←` is written `«←»`.)",
            "`(← t)` is a nested action of a `do` statement, and `←` is also a name in scope here, which this text could be meant to apply: for the name write `(«←» t)`; for the action write `x ← t` as a statement of its own, or rename what is called `←`",
            "`A.hid` cannot be named here: it is private to `L.A` and the modules below it; to be named from here it wants `pub` where `L.A` declares it or brings it in",
            "`A` is already a name of this module (a `mod` line declares a child module of that name); bring the module in under another name (`use L.A as …`)",
            "`A` is already a name of this module (a `use` line brings a module under it), so the child module `A` cannot have it too; rename one of the two",
            "`A` is already a name of this module (the library has a child module of that name); bring the module in under another name (`use L.A as …`)",
            "`f` is applied to arguments in a pattern, but `f` is not a constructor, nor declared `pattern abbrev` (a pattern is made of constructors, variables and `_`); a constructor that it hides is written `T.c`",
            "`L.A.helper` is no module: `use a.b` brings a module, and anything else is brought by `from a use b`. Write `from L.A use helper`",
            "`L.A.N.s` is no module: `use a.b` brings a module, and anything else is brought by `from a use b`. Write `from L.A use N.s`",
            "`L.A.open-two` is no module: `use a.b` brings a module, and anything else is brought by `from a use b`. Write `unfoldable pub from package.L.A use open-two as o`",
            "`L.A.Sub` is a module, which cannot stand here: name something in it, `L.A.Sub.…`"
            "`L.A` is a module, and a name in a list is an item: a module is brought by a line of its own. Write `use L.A`; or, for an item of that name in the module, `from L.A use A`",
            "`L.Mid.AA` is a module, and a name in a list is an item: a module is brought by a line of its own. Write `use L.Mid.AA as A`",
            "`L.Mid.AA` is a module, and a name in a list is an item: a module is brought by a line of its own. Write `use L.Mid.AA as max_len`",
            "`L.Mid.AA` is a module, and a name in a list is an item: a module is brought by a line of its own. Write `use L.Mid.AA`",
            "`L.Top.MM` is a module, and a name in a list is an item: a module is brought by a line of its own. Write `pub use package.L.Top.MM as X`",
            "`later` is not in scope: the file declares it further down",
            "`Low.N` is not a definition that can be named here: `unfold` names definitions",
            "`Low.N` is not a definition that can be named here: `unfolding` names definitions",
            "`M.s` in module `L.A` {}: data type `M` has no constructor `s`",
            "`N.nope` names nothing: data type `N` has no such member".to_string(),
            "`N.s` in module `L.Mid` {}: `N` has a constructor `s`, but this module does not pass it on under that name. Bring `N` in and write `N.s` where it is used",
            "`one` is applied to arguments in a pattern, but no constructor `one` is in scope: add `from L.A use one` (module `L.A`, which a `use` line of this file names, has one, but no line brings it in) (a pattern is made of constructors, variables and `_`)",
            "`package.L.Main.f.x`: `f` is a definition, not a record or data type, so it has no member `x`",
            "`package.L.Main.Id`: this module brings `Id` in and does not declare it, and a module's own path names only what it has declared: write `Id`; if a nearer name hides it, write the path of the module that declares it",
            "`package.L.Main.later`: no `later` is declared above this line in this module, and a module's own path names only what it has declared so far: move the declaration up, or check the spelling",
            "`package.L.Main.R.a.b`: too many segments after `R`",
            "`package.L.Main.t`: `t` is being declared here, and a module's own path names only what it has declared already: write `t`; if a nearer name hides it, give that one another name",
            "`package.L.Main.zero.x`: `zero` is a constructor, which has no members",
            "`package.«package».A.K.D.y`: no module is found by the path `«package».A.K.D`. Behind `package.` stands",
            "`Prim.Axiom` is a module, which cannot stand here: name something in it, `Prim.Axiom.…`"
            "`Prim.Id.a.b`: too many segments after `Id`",
            "`Prim.Native.«--x»`: a `Prim.Native.…` module belongs to a native extension, and this session was offered none that ships it (`antt --help` lists those that `--allow-native-ext` and the project file's \"native-extensions\" take)",
            "`Prim.refl.x`: `refl` in module `Prim` is a constructor, which has no members",
            "`Prim.rw.x`: `rw` is neither a record nor a data type, so it has no member `x`",
            "`q.d.z`: `d` in module `«package».B` is a constructor, which has no members",
            "`Q.nosuch.y`: this file's own `Q` hides the module name `Q`; rename it, or bring the module in under another name (`use … as …`)",
            "`R.g` in module `L.A` is no item that a {line} can bring in: record `R` has no field `g`"
            "`R.g` in module `L.A` {}: record `R` has no field `g`",
            "`r` is not in scope: `a`",
            "`shut-two.x` in module `L.A` {}: `shut-two` has no member `x`. Such a line ends in a name of a module, a record's field or a data type's constructor",
            "`shut` cannot be unfolded from here, so `unfoldable` has nothing to pass on: module `«package».M` does not mark it `unfoldable`. Give it a line of its own, without the mark",
            "`succ` is applied to arguments in a pattern, but no constructor `succ` is in scope (a pattern is made of constructors, variables and `_`)",
            "`T.mk.nope`: `mk` in module `F.T` is a constructor, which has no members".into(),
            "`the_recrd` is not in scope",
            "`use` needs a project file: module `«package».K` can only be found through an "
            "`W.Below` in module `L.A` {}: it is a name for a definition that antt derives wherever it is written, if the type has one, so no module holds it. Bring `W` in and write `W.Below` where it is used",
            "`X.shut` is ambiguous in module `L.X` (2 declarations)",
            "`x` is already a name of this module (a `use` line brings it), so the child module `x` cannot have it too; rename one of the two",
            "`{stands_at}`: no module, record or data type `{}` is in scope",
            "`«in».z` is already brought in as `t`, so `«in».s` cannot be brought in as `t` too: both are constructors of `N`, and only the expected data type tells apart constructors that share a name; bring one of them in `as` another name, or leave one out and write it qualified",
            "`«in»` already names module `L.A` here; choose another name (`use L.B as …`)",
            "`«in»` is a module here, since `use a.b` brings a module, and only a definition has a body to unfold. For the item `«in»` that module `L.Mid` has too, write `unfoldable from L.Mid use «in»`",
            "`«in»` is already a name of this module (a `use` line brings it), so the child module `«in»` cannot have it too; rename one of the two",
            "`«let»` is a module: only a definition has a body to unfold, so `unfoldable` has nothing to pass on here; remove the word",
            "`«let»` is a module: only a definition has a body to unfold, so `unfoldable` has nothing to pass on here; remove the word",
            "`«package».B` is a module: only a definition has a body to unfold, so `unfoldable` has nothing to pass on here; remove the word",
            "`ℓ` is a level parameter; levels appear only in `Type ℓ` and in level arguments `{ℓ}`",
            "`ℕ.one`: data type `ℕ` has no constructor `one` and no derived definition `one` — its constructors are `zero`, `suc`",
            "`ℕ.rec`: data type `ℕ` has no constructor `rec` and no derived definition `rec` — its constructors are `zero`, `suc`. The derived names are `ℕ.NoConfusion`, `ℕ.no_confusion`, `ℕ.diag`, `ℕ.set_by_fields`, `ℕ.discrete_by_fields`, `ℕ.ap_c` for each constructor `c`, and `ℕ.tail_c_d` where a later field's type mentions constructor `c`'s field `d` (counted from 0) and two or more fields come after it — all for an unindexed type only — and `ℕ.Below`, `ℕ.below`, `ℕ.rec_below`, indexed or not",
            "`∷` was read as a variable in this pattern, because the constructor `◌∷◌` is not in scope: add `from L.A use ◌∷◌` (module `L.A`, which a `use` line of this file names, has it, but no line brings it in)",
            "a : (r : R) → Type 0\na = λ s. r.f\n",
            "a : Type 0\na = ?h.f\n",
            "a : Type 0\na = later.f\n\nlater : R\nlater = ?\n",
            "a : Type 0\na = the_recrd.f\n",
            "a case's left side must be a constructor applied to patterns, or, after the first case, a name or `_`; `one` is not a constructor in scope here, so it would only bind a variable. Check the constructor's spelling and that its data type is in scope. If the scrutinee's type is a record with no fields, such as Prim's `Unit` (whose `tt` is a definition, not a constructor), there is nothing to match: drop the `elim` and write the body directly",
            "a case's left side must be a constructor applied to patterns, or, after the first case, a name or `_`; write a case for each constructor, and take a tuple apart first: `let (a, b) = e in elim b [ … ]`",
            "a hypothesis pattern is `(x → h)` with two names",
            "a line further left has ended the `do` block above, and only the next part of an operator that began before the block, such as `else`, goes on behind it: for a new statement, start the line at its block's column; to go on with the term, put the block in parentheses",
            "a line further left has ended the `do` block above, and only the next part of an operator that began before the block, such as `else`, goes on behind it: for a new statement, start the line at its block's column; to go on with the term, put the block in parentheses",
            "a nested action `(← t)` runs just before the statement of the `do` block that it stands in, so nothing around it may bind or assume anything. Write `x ← t` as a statement, or a `do` block here. Only these may lie between it and the statement: an application, brackets, a tuple, an implicit argument, a record's value, an arrow `A → B`, and an `elim` whose scrutinee the action stands in. Here something else does: a binder, a case, a face, a probe's `{! !}`, another keyword's argument or a tactic's call. (The name `←` is written `«←»`.)",
            "a numeral cannot stand in a pattern: for a number write its constructors, or bind a name and test it in the body; for a dimension bind a name",
            "a part of a tuple's or a record's pattern is a pattern: a name, `_`, a constructor applied to patterns, a tuple or a record's pattern",
            "a quoted text cannot stand in a pattern: bind a name and test it in the body, a character by `compare (code c) b'a'` (`Prim.Native.Nat`; `code` of `Prim.Native.Char`), a text by `compare s \"a\"` (`Prim.Native.String`)",
            "a tuple pattern or a record's pattern holds names, `_` and nested patterns of those two kinds",
            "A",
            "A",
            "A",
            "A",
            "A",
            "A.Low.t",
            "A.Low.t",
            "A.Low.t",
            "A.Low.t",
            "AA",
            "AA",
            "AA",
            "AA.nope",
            "abbrev ∣◌∣ : ℕ → ℕ\n∣ n ∣ = n\n\nt : (ℕ → ℕ → ℕ) → ℕ\nt f = f do\n      zero\n    ∣ zero ∣\n",
            "add `from «package».A use k` (module `«package».A`, which a `use` line of this file names, has one, but no line brings it in)",
            "add `from «package».A use ◌∷◌` (module `«package».A`, which a `use` line of this file names, has it, but no line brings it in)",
            "an implicit pattern is `{x}` or `{x = p}`",
            "b",
            "b",
            "Below",
            "binds nothing"
            "binds nothing"
            "c.Set.Basic",
            "data L : Type 0 where\n  l : L\n",
            "data N : Type 0 where\n  z : N\n  s : N → N\n\nrecord L : Type 0 where\n  infixl 6 ◌∙◌\n  ◌∙◌ : N → N → N\n\nmod _ (m : _) where\n  mutual\n    a : N → N\n    a z = z ∙ z\n      where\n        open m use ◌∙◌\n    a (s n) = a n\n\n    b : N → Id L m m\n    b z = refl\n    b (s n) = b n\n",
            "data Prim : Type 0 where\n  p : Prim\n",
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nt : ℕ\nunfolding package.L.Main.t\nt = zero\n",
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nt : ℕ\nunfolding package.L.Main.ℕ\nt = zero\n",
            "expected a pattern",
            "F",
            "from L use A\n",
            "from L.A use M.s",
            "from L.A use P\n\nx : P → Type 0\nx = P.snd\n",
            "from L.A use R.g",
            "from L.A use shut-two.x",
            "from L.A use tight",
            "from L.A use tight",
            "from L.A use W, shut\n\nt : W\nt = shut\n  where\n    shut : W\n    shut = unfold shut in L.A.w\n",
            "from L.A use W, shut\n\nt : W\nunfolding shut\nt = shut\n",
            "from L.A use W, tight as snug\n\nt : W\nt = tight\n",
            "from L.A use W, w, shut\n\nt : W\nunfolding shut\nt = w\n\nopen w use f as shut\n",
            "from L.A use W.Below",
            "from L.A use W.f\n\npub ruleset S = (f)\n",
            "from L.A use W\n\ng : W → W\ng w = w\n  where\n    open w use f as g\n",
            "from L.A use x\n\nx : Type 1\nx = Type 0\n".to_string(),
            "from L.A use x\nmod x\n",
            "from L.A use «in»\nmod «in»\n",
            "from L.B.Nat use Q\n\n{ops}x : Type 0\nx = {term}\n"
            "from L.Mid use AA as A\n",
            "from L.Mid use AA as max_len\n",
            "from L.Mid use AA\n",
            "from L.Mid use N.s",
            "from L.Ops use N, tight\n\ndata All : N → Type 0 where\n  tight : All tight\n",
            "from L.Ops use N, z\n\nt : N\nt = z + z\n",
            "from L.Ops use ◌+◌",
            "from package.L.A use tight",
            "from package.L.A use tight",
            "from package.L.Ops use M, y\n\nt : M\nt = y + y\n",
            "from package.L.Ops use ◌+◌",
            "from package.Prim.Axiom use Lem",
            "from package.Prim.Axiom use Lem",
            "from Prim use Lem\n",
            "from Prim.Axiom use Lem",
            "from Prim.Axiom use Lem",
            "from «package».M use nope\n",
            "from «package».Set.Basic use *\nfrom «package».Set.Image use *\n"
            "g",
            "give it a type first: `let x : A = ? in x.f`",
            "helper",
            "helper",
            "hid : Type 1\nhid = Type 0\n\npub record P : Type 1 where\n  pub fst : Type 0\n  snd : Type 0\n\npub mk : Type 0 → P\nmk X = record { fst = X; snd = X }\n",
            "i".into(),
            "in-words"
            "L : A.N\nL = A.z\n",
            "L : A.N\nL = A.z\n",
            "L : M\nL = y\n",
            "L",
            "L.A",
            "L.A",
            "L.A",
            "L.A",
            "L.A",
            "L.A",
            "L.A",
            "L.A",
            "L.A",
            "L.A",
            "L.A",
            "L.A",
            "L.A.Low",
            "L.A.Low",
            "L.B.Nat",
            "L.Hid",
            "L.Low",
            "L.Main",
            "L.Main",
            "L.Mid",
            "L.Mid",
            "L.Mid",
            "L.Mid",
            "L.Mid",
            "L.Nat",
            "L.Ops",
            "L.Ops",
            "L.Q",
            "L.Q",
            "L.X",
            "L.X",
            "lends"
            "lends"
            "Low.N.z",
            "M",
            "M",
            "M",
            "M",
            "M",
            "MM",
            "MM.AA",
            "mod _ (n : ℕ) where\n  infixl 6 ◌+◌\n  t : ℕ\n  t = n\n",
            "mod _ (n : ℕ) where\n\nt : ℕ\nt = zero\n",
            "mod A\n\nrecord A : Type 0 where\n".to_string(),
            "mod A\nuse L.A\n",
            "mod Defs\npub use F.Defs.TD as T\npub from F.Defs.TD use T\n",
            "mod K\n",
            "mod «in»\n",
            "module `L.A` is already brought in as `«in»`: one name per module in a file",
            "module `M.in`: not found (no module `M.in` in this library). `mod «in»` declares the child whose text stands in this module's folder, as `in.antt` or `in/Lib.antt` (the folder is named after this file; a `Lib.antt` lies in it)",
            "module `«package».K`: not found (no module `«package».K` in this library). `mod K` declares the child whose text stands in this module's folder, as `K.antt` or `K/Lib.antt` (the folder is named after this file; a `Lib.antt` lies in it)",
            "module `«package».M` has no `nope` that can be named from here",
            "N",
            "N.below",
            "N.nope",
            "N.s",
            "N.z",
            "neither-child-nor-name",
            "Nope.K",
            "Nope.K",
            "nothing.t",
            "open-two",
            "P",
            "P.snd",
            "package",
            "package.A",
            "package.A",
            "package.L.Hid.Deep.t",
            "package.L.Hid.Deep.t",
            "package.Set",
            "package.X",
            "pb".into(),
            "pi",
            "pi".into(),
            "Prim : Type 1\nPrim = Type 0\n",
            "Prim.Native.Lends",
            "Prim.Native.Lends.Lent",
            "private",
            "private",
            "private",
            "pub data D : Type 0 where\n  d0 : D\n\npub Image : D\nImage = d0\n",
            "pub data D : Type 0 where\n  z : D\n  k : D → D\n  ◌∷◌ : D → D → D\n",
            "pub data K : Type 0 where\n  k : K\n\npub shut : K\nshut = k\n",
            "pub data M : Type 0 where\n  y : M\n\npub ◌+◌ : M → M → M\na + b = a\n",
            "pub data N : Type 0 where\n  z : N\n  s : N → N\n\npub record VR : Type 0 where\n  pub 0 : N\n  pub 1 : N\n",
            "pub data N : Type 0 where\n  z : N\n\npub tight : N\ntight = z\n",
            "pub data N : Type 0 where\n  z : N\n\npub ◌+◌ : N → N → N\na + b = a\n\npub tight : N\ntight = z\n",
            "pub data P : Type 0 where\n  a : P\n\npub a2 : P\na2 = a\n",
            "pub data Q : Type 0 where\n  b : Q\n\npub b2 : Q\nb2 = b\n",
            "pub from L.A use N\npub use L.A as AA\nuse L.two\n",
            "pub from L.A use shut\n\npub shut : Type 1\nshut = Type 0\n",
            "pub from package.L.Top use MM as X\n",
            "pub mod A\npub mod Mid\npub mod Q\npub mod Top\npub mod two\n",
            "pub record W : Type 0 where\n  pub f : Type 1\n\npub w : W\nw = record { f = Type 0 }\n\npub shut : W\nshut = w\n\npub tight : W\ntight = w\n",
            "pub use L.A as «in»\npub use L.B as «let»\n\nunfoldable pub «in» : Type 1\n«in» = Type 0\n",
            "pub",
            "pub".into(),
            "R",
            "R.f",
            "record `R` has no field `b`",
            "record Q : Type 0 where\n  q : ℕ\n\nt : ℕ\nt = Q.nosuch.y\n",
            "s",
            "s",
            "shut-two",
            "shut-two",
            "t : (ℕ → ℕ) → ℕ\nt «←» = do\n  f (← zero)\n",
            "t : A.L → ℕ\nt (one x) = zero\n",
            "t : A.L → ℕ\nt (x ∷ xs) = zero\n",
            "t : R → ℕ\nt r = R.b r\n",
            "t : Type 1\nt = Lem\n",
            "t : Type 1\nt = package.«package».A.K.D.y\n",
            "t : {n : ℕ} → ℕ → ℕ\nt {0} x = x\n",
            "t : ℕ × ℕ → ℕ\nt ((x → h), y) = y\n",
            "t : ℕ × ℕ → ℕ\nt (λ x. x, y) = y\n",
            "t : ℕ × ℕ → ℕ\nt = λ (suc x, y). y\n",
            "t : ℕ → ℕ\nt (f x) = x\n",
            "t : ℕ → ℕ\nt (let x = zero in x) = zero\n",
            "t : ℕ → ℕ\nt (succ x) = x\n",
            "t : ℕ → ℕ\nt (Type 0) = zero\n",
            "t : ℕ → ℕ\nt (← x) = x\n",
            "t : ℕ → ℕ\nt 0 = zero\n",
            "t : ℕ → ℕ\nt \"a\" = zero\n",
            "t : ℕ → ℕ\nt n = elim n [ _ ↦ zero ]\n",
            "t : ℕ → ℕ\nt n = elim n [ one ↦ zero ]\n",
            "t : ℕ → ℕ\nt n = elim n [ zero ↦ zero | suc (suc k → h) ↦ h ]\n",
            "t : ℕ → ℕ\nt package.L.Main.f.x = zero\n",
            "t : ℕ → ℕ\nt x = (← x)\n",
            "t : ℕ\nt = do\n  f (λ x. (← x))\n",
            "t : ℕ\nt = package.L.Main.Id\n",
            "t : ℕ\nt = package.L.Main.later\n",
            "t : ℕ\nt = package.L.Main.R.a.b\n",
            "t : ℕ\nt = package.L.Main.t\n",
            "t : ℕ\nt = package.L.Main.zero.x\n",
            "t : ℕ\nt = Prim.Id.a.b\n",
            "t : ℕ\nt = Prim.refl.x\n",
            "t : ℕ\nt = Prim.rw.x\n",
            "t : ℕ\nt = suc do\n      zero\n    zero\n",
            "t : ℕ\nt = X.shut\n",
            "t : ℕ\nt = ℕ.one\n",
            "t : ℕ\nt = ℕ.rec\n",
            "t {ℓ} : ℕ\nt = ℓ\n",
            "this `mod _` block has parameters, but it holds no definition, axiom or type to take them; add one, or remove the parameters",
            "this fixity names `◌+◌`, which is not declared in this block",
            "this is not a pattern: `(← t)` is a nested action of a `do` statement (a constructor or a variable called `←` is written `«←»` first in a bracket)",
            "this is not a pattern: a pattern is a constructor applied to patterns, a name, `_`, `(x → h)`, a tuple pattern or a record's pattern",
            "two",
            "two",
            "two",
            "ub",
            "unfoldable from L.Mid use «let»\n",
            "unfoldable from «package».M use shut\n",
            "unfoldable pub from L.A use open-two as two\npub use L.two\n",
            "unfoldable pub use package.L.A.open-two as o\n",
            "unfoldable use L.Mid.«in»\n",
            "unfoldable use L.Mid.«let»\n",
            "unfoldable use «package».B\n",
            "use L.A as Q\nuse L.Ops as Q\n",
            "use L.A as «in»\nfrom L.A use z as t, s as t\n",
            "use L.A as «in»\nuse L.A as Y\n",
            "use L.A as «in»\nuse L.B as «in»\n",
            "use L.A.helper\n",
            "use L.A.N.s\n",
            "use L.A\n",
            "use L.A\n\nf : A.W\nf = A\n  where\n    A : A.W\n    A = A.w\n",
            "use L.A\n\nf : A.W\nf = A\n  where\n    A : A\n    A = A.w\n",
            "use L.A\n\nt : A.W\nt = tight\n",
            "use L.A\n\nt : A.W\nt = tihgt\n",
            "use L.A\n\nx : Type 1\nunfolding A.hid\nx = Type 0\n",
            "use L.A\n\nx : Type 1\nunfolding A.Low.t\nx = Type 0\n",
            "use L.A\n\nx : Type 1\nx = A.Low.t\n",
            "use L.A\n\nx : Type 1\nx = unfold A.hid in Type 0\n",
            "use L.A\nfrom L.A use W, shut\n\nt : W\nt = unfold shut A.tight shut in shut\n",
            "use L.A\nmod A\n",
            "use L.A\npub from L.A use shut\n\npub shut : A.W\nshut = A.w\n",
            "use L.A\nuse L.Ops\n\nt : A.W\nt = tight\n",
            "use L.Ops as z\nfrom L.Ops use N, z\n\nf : N → N\nf n = z n\n  where\n    z : N → N\n    z m = h m\n      where\n        h : N → N\n        h z = m\n",
            "use L.Ops as …",
            "use Nope.K\n",
            "use package.L.A\n\nt : A.N\nt = tight\n",
            "use package.L.A\n\nt : A.N\nt = tihgt\n",
            "use package.L.Ops as …",
            "use Prim.Native.«--x»\n",
            "use «package».A as «in»\nuse «package».X as «open»\nfrom «package».X use shut\n\nx : «in».K\nx = shut\n"
            "use «package».A\n\nf : A.D → Type 1\nf (k x) = Type 0\n",
            "use «package».A\n\nf : A.D → Type 1\nf (x ∷ xs) = Type 0\n",
            "use «package».A\npub from «package».A use shut\n\npub shut : A.K\nshut = A.k\n",
            "use «package».B as q\n\nx : Type 1\nx = q.d.z\n",
            "W",
            "x : N\nunfolding Low.N\nx = N.z\n",
            "x : N\nunfolding N.nope\nx = N.z\n",
            "x : N\nunfolding N.z\nx = N.z\n",
            "x : N\nunfolding R.f\nx = N.z\n",
            "x : N\nx = unfold Low.N in N.z\n",
            "x : N\nx = unfold Low.N.z in N.z\n",
            "x : N\nx = unfold N.below in N.z\n",
            "x : Type 1\nx = package.L.Hid.Deep.t\n",
            "x",
            "x",
            "x",
            "{entry}"
            "{entry}"
            "{entry}"
            "{entry}"
            "{entry}"
            "{entry}"
            "{entry}"
            "{entry}"
            "{entry}"
            "{entry}"
            "{entry}"
            "{entry}"
            "{entry}"
            "{entry}"
            "{entry}"
            "{entry}"
            "{entry}"
            "{entry}: {before:?} {last:?}"
            "{entry}: {}",
            "{line}"
            "{text}"
            &**finding,
            &*add.module,
            &*add.path,
            &*bars.module,
            &*refused.written,
            &*write.module,
            &*write.path,
            &add.module_as
            &entry,
            &lower[..],
            &lower[..],
            &mut MemoryModules(map),
            &mut MemoryModules(Map::default()),
            &mut MemoryModules(Map::default()),
            &name,
            &twice,
            &two,
            &with_a_child[..],
            &with_a_child[..],
            (
            (
            (
            (
            (
            (
            ("", "L.A", "L.A", Some("A")),
            ("", "L.A", "L.Mid.AA", Some("A")),
            ("", "L.A", "L.Mid.AA", Some("AA")),
            ("", "L.A", "L.Mid.AA", Some("max_len")),
            ("", ("L.A", "L.A"), "helper", None),
            ("", ("L.A", "L.A"), "N.s", None),
            ("A.hid", "named-to-unfold-is-private"),
            ("L.Nat.P", "declaration-hides-a-library"),
            ("Low.N", "named-to-unfold-is-no-definition-of-its-module"),
            ("p", "L.Mid", "package.L.Top.MM", Some("X")),
            ("up", ("L.A", "package.L.A"), "open-two", Some("o")),
            (&*stands_at, code),
            (&*stands_at, code),
            (&*stands_at, code),
            (&*stands_at, code),
            (&*stands_at, code),
            (&[][..], &None, &None)
            (&write.names[..], &write.renamed, &write.name_as),
            ((None, None, "Low.N"), &word),
            ((Some(stood), stood), (Some(&*whole), Some("L.A"), head)),
            (at, "use-line-for-an-item-ends-at-a-module"),
            (before.0, before.1, last.0, last.1),
            (format!("{header}\n{covers}"), behind_package),
            (header.to_string(), plain),
            (item(&what.name), item(&what.first), item(&what.rest)),
            (item(member), why),
            (item(name), after),
            (l.0, l.1, &*l.3, l.5, l.6),
            (l.1, &*l.3, l.5, l.6),
            (l.5, l.6),
            (name, "named-to-unfold-is-written-like-a-member"),
            (None, None, "AA")
            (None, None, "nope"),
            (None, None, "Prim.Native.Lends.Lent"),
            (None, None, "t")
            (None, None, "two")
            (None, None, "two"),
            (None, None, None, None)
            (of.item.whole(), of.item.spelled()),
            (OwnerKind::DataType, "Low.N", Some("L.Low.N")),
            (OwnerKind::DataType, "N", Some("L.Low.N")),
            (OwnerKind::DataType, "N", Some("L.Low.N")),
            (OwnerKind::DataType, "N", Some("L.Low.N")),
            (OwnerKind::Record, "R", Some("M.R")),
            (Some("L.A"), "L.A"),
            (Some("L.A"), "L.A"),
            (Some("L.A"), "L.A"),
            (Some("L.A"), "L.A"),
            (Some("L.A"), "L.A"),
            (Some("L.A"), "L.Mid.AA"),
            (Some("L.A"), "L.Mid.AA"),
            (Some("L.A"), "L.Mid.AA"),
            (Some("L.A.helper"), Some("L.A"), "helper"),
            (Some("L.A.helper"), Some("L.A"), "helper"),
            (Some("L.A.open-two"), Some("L.A"), "open-two"),
            (Some("L.A.open-two"), Some("L.A"), "two"),
            (Some("L.A.P"), Some("L.A"), stated),
            (Some("L.A.P.snd"), Some("L.A"), "snd"),
            (Some("L.A.s"), Some("L.A"), "Q.s"),
            (Some("L.A.s"), Some("L.A"), "s"),
            (Some("L.A.shut-two"), Some("L.A"), "shut-two")
            (Some("L.A.shut-two"), Some("L.A"), "shut-two")
            (Some("L.A.z"), Some("L.A"), "Q.z"),
            (Some("L.Mid"), "L.Mid"),
            (Some("L.Mid"), "L.Mid"),
            (Some("L.Mid"), "L.Mid"),
            (Some("L.Mid"), "L.Mid"),
            (Some("L.Mid"), "L.Mid"),
            (Some("L.Mid"), "L.Mid"),
            (Some("L.Mid"), "L.Top.MM"),
            (Some("L.Q"), "L.Q"),
            (Some("L.Q"), "L.Q"),
            (Some("L.Top"), "L.Top"),
            (stands_at, code, words)
            (told(&package, "M", entry) != said)
            (whole, owner),
            (written, Some(name), why),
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
            **write,
            .decls
            .expect("refused");
            .expect("refused");
            .expect("the one extension");
            .flat_map(|d| &d.errors)
            .iter()
            .map(|e| e.words().into_owned());
            .or_else(|| c.decls.iter().find_map(|d| d.errors.first()))
            .or_else(|| c.decls.iter().find_map(|d| d.errors.first()))
            .or_else(|| c.decls.iter().find_map(|d| d.errors.first()))
            .or_else(|| c.decls.iter().rev().find_map(|d| d.errors.first()))
            .select("lends")
            .strip_prefix(&begins)
            .strip_prefix(begins)
            .unwrap_or_else(|| panic!("not refused: {entry}"));
            .unwrap_or_else(|| panic!("not refused: {entry}"));
            .unwrap_or_else(|| panic!("{words}"));
            .unwrap_or_else(|| panic!("{words}"));
            // (the modules have theirs in either case)
            ];
            _ => None,
            a_block: false,
            add.names.is_empty(),
            after,
            after,
            assert!(
            assert!(e.words().contains(&format!("`{line}`")), "{}", e.words());
            assert_eq!(item(&leaf.name), whole, "{listed:?}");
            assert_eq!(module(&leaf.stood_in), (Some("B"), "B"));
            assert_eq!(module(&leaf.taken_from), (Some("B"), "B"));
            assert_eq!(wrong, None, "{entry}");
            bars.why.name()
            before.2
            Box::leak(format!("pub mod Sub\n{A}").into_boxed_str()),
            By::AModLineDeclaresAChild,
            By::AModLineDeclaresAChild,
            By::AUseLineBringsAModuleUnderIt,
            By::AUseLineBringsAModuleUnderIt,
            By::AUseLineBringsIt,
            By::AUseLineBringsIt,
            By::TheLibraryHasAChild,
            By::TheLibraryHasAChild,
            CheckOptions {
            CheckOptions {
            CheckOptions::on(stack),
            continue;
            crate::habits::way_of_an_opener("λy").expect("an opener")
            crate::message::Import::module("L.A")
            DECLARES.to_string(),
            e.kind,
            e.message.matter().expect("it has a code").kind(),
            e.span.text(entry),
            e.words()
            entry,
            entry,
            field,
            Finding::NamedToUnfoldIsWrittenLikeAMember {
            format!(
            format!(
            format!(
            format!(
            format!(
            format!(
            format!(
            format!(
            format!(
            format!(
            format!(
            format!("`G.T.nope`: {has_no}"),
            format!("`package.F.T.nope`: {has_no}"),
            format!("`T.nope`: {has_no}"),
            format!("`U.nope`: {has_no}"),
            format!("from {module} use N.s"),
            format!("from {module} use N.s\nfrom {module}.N use s"),
            format!("from {module}.N use s"),
            format!("use L.A\n\n{DECLARES}"),
            format!("{}.{}", before.2, last.2),
            found(&[], "M", &entry).2,
            hint: PrimHint::AxiomIsBroughtInAs { alias },
            home.as_deref().map(module),
            instead: ToBringTheModule::Write { write, .. },
            Is::AConstructor,
            Is::AConstructor,
            Is::ADerivedName,
            Is::Generated,
            Is::NoMember,
            it_is: is,
            item(field),
            item(name),
            item(record),
            leaf: l,
            let (stands_at, code, words, _) = found(&files, "M", &format!("use L.A\n\n{text}\n"));
            let c = run_as(&files, "L.Main", &entry);
            let c = run_as(&files, "M", &entry);
            let e = (c.stopped.as_ref())
            let entry = format!("use L.A as Q\n{bring}\n\nt : Q.N → Q.N\nt = s\n");
            let files = [
            let files = files.map(|(n, s)| (n.to_string(), s.to_string()));
            let Finding::EndsInNoItem { leaf, .. } = &**finding else {
            let lines = [ImportLine::new("Prim.Axiom", Span::default())];
            let lines: Vec<_> = (listed.iter())
            let matter = super::matter_term::short(e, &entry).to_string();
            let mut entry = Entry::open("Host", &lines, &mut resolve, opts).expect("it opens");
            let mut entry = Entry::open("Host", &lines, &mut resolve, opts).expect("it opens");
            let mut g = entry.builder().group(&[], &[]);
            let mut g = entry.builder().group(&[], &[]);
            let mut names = crate::names::NameTable::unbranded(&host);
            let mut names = crate::names::NameTable::unbranded(src);
            let mut resolve = MemoryModules(files.into_iter().collect());
            let mut resolve = MemoryModules(Map::default());
            let opts = CheckOptions::on(stack);
            let opts = CheckOptions::on(stack);
            let refused = (entry.term(&mut names, &mut g, Span::new(0, 6), &scope))
            let refused = (entry.term(&mut names, &mut g, term, &scope)).expect_err(&host);
            let scope = GuestScope {
            let scope = GuestScope {
            let semicolon = host.find(';').expect("a semicolon");
            let Some(Matter::Scope(finding)) = refused.message.matter() else {
            let Some(Matter::Scope(finding)) = refused.message.matter() else {
            let src = "Type 0";
            let term = Span::new(semicolon + 1, host.len());
            let told: Vec<_> = all()
            let tree = crate::plugin::use_tree_at(&host, Span::new(0, semicolon), stack);
            let wrong = (c.stopped.as_ref())
            made_by,
            made_by,
            made_by,
            match &**finding {
            member,
            module: home,
            name,
            name,
            name,
            name,
            name: n,
            NoItem::ConstructorNotPassedOn,
            NoItem::Derived,
            NoItem::NoConstructor,
            NoItem::NoField,
            NoItem::NoMember,
            None,
            None,
            None,
            None,
            of,
            other => panic!("{other:?}"),
            other => panic!("{other:?}"),
            panic!("{entry}: {finding:?}")
            panic!("{entry}: {finding:?}")
            panic!("{entry}: {finding:?}")
            panic!("{entry}: {finding:?}")
            panic!("{entry}: {finding:?}")
            panic!("{entry}: {finding:?}")
            panic!("{entry}: {finding:?}")
            panic!("{entry}: {finding:?}")
            panic!("{entry}: {finding:?}")
            panic!("{entry}: {finding:?}")
            panic!("{entry}: {further:?}")
            panic!("{finding:?}")
            panic!("{finding:?}")
            panic!("{finding:?}")
            panic!("{finding:?}")
            panic!("{finding:?}")
            panic!("{finding:?}")
            panic!("{finding:?}")
            panic!("{finding:?}")
            panic!("{finding:?}")
            panic!("{hint:?}")
            Part::Notion(Notion::ImportLine { plural: false }) => line.map(Into::into),
            path: p,
            private_to,
            r#"{"a_variable":false,"after":{"form":"unfolding"},"code":"named-to-unfold-is-no-definition","name":"package.L.Main.ℕ"}"#,
            r#"{"after":{"form":"unfold"},"code":"cannot-be-unfolded-here","definitions":["shut = L.A.shut","A.tight = L.A.tight"]}"#,
            r#"{"after":{"form":"unfolding"},"code":"cannot-be-unfolded-here","definitions":["shut = L.A.shut"]}"#,
            r#"{"code":"ambiguous-in-a-module","declarations":2,"module":"L.X = L.X","written":"X.shut"}"#,
            r#"{"code":"component-of-a-tuple-pattern-is-no-pattern"}"#,
            r#"{"code":"constructor-has-no-members","constructor":"refl","of_module":"Prim = Prim","written":"Prim.refl.x"}"#,
            r#"{"code":"constructor-has-no-members","constructor":"zero","of_module":null,"written":"package.L.Main.zero.x"}"#,
            r#"{"code":"fixity-of-what-the-block-does-not-declare","name":"◌+◌"}"#,
            r#"{"code":"goes-on-behind-a-do-block"}"#,
            r#"{"code":"goes-on-behind-a-do-block"}"#,
            r#"{"code":"hypothesis-pattern-in-a-tuple"}"#,
            r#"{"code":"hypothesis-pattern-of-another-form"}"#,
            r#"{"code":"implicit-pattern-of-another-form"}"#,
            r#"{"code":"left-side-of-a-case-is-no-constructor","name":"one"}"#,
            r#"{"code":"left-side-of-a-case-is-no-constructor","name":null}"#,
            r#"{"code":"level-parameter-as-a-term","name":"ℓ"}"#,
            r#"{"code":"module-block-declares-nothing"}"#,
            r#"{"code":"name-part-of-a-constructor-read-as-a-variable","constructor":"◌∷◌","name_part":"∷","not_brought":{"add":{"line":"from L.A use ◌∷◌","module":"L.A","names":["◌∷◌"]},"module":"L.A"}}"#,
            r#"{"code":"nested-action-cannot-be-lifted"}"#,
            r#"{"code":"nested-action-in-a-pattern"}"#,
            r#"{"code":"nested-action-where-the-arrow-is-a-name"}"#,
            r#"{"code":"nested-action-with-no-do-block"}"#,
            r#"{"code":"no-such-member","member":"b","of":"R = L.Main.R","of_is":{"form":"record"},"written":"R.b"}"#,
            r#"{"code":"no-such-member","member":"one","of":"ℕ = L.Main.ℕ","of_is":{"constructors":["zero","suc"],"form":"data-type","like_a_derived_name":false},"written":"ℕ.one"}"#,
            r#"{"code":"no-such-member","member":"rec","of":"ℕ = L.Main.ℕ","of_is":{"constructors":["zero","suc"],"form":"data-type","like_a_derived_name":true},"written":"ℕ.rec"}"#,
            r#"{"code":"no-such-member","member":"x","of":"f = L.Main.f","of_is":{"form":"definition"},"written":"package.L.Main.f.x"}"#,
            r#"{"code":"no-such-member","member":"x","of":"rw = Prim.rw","of_is":{"form":"something-else"},"written":"Prim.rw.x"}"#,
            r#"{"code":"not-a-pattern"}"#,
            r#"{"code":"not-in-scope","since":"says-more","what":{"also":{"form":"a-module","name":"A"},"guess":null,"name":"A.W","option_of":null,"why":{"form":"in-its-own","name_part":null,"owner":"A","part":{"form":"signature"}}}}"#,
            r#"{"code":"not-in-scope","what":{"also":null,"guess":null,"name":"+","option_of":null,"why":{"add":{"line":"from L.Ops use ◌+◌","module":"L.Ops","names":["◌+◌"]},"form":"name-part-of-an-operator-not-brought","module":"L.Ops","name_part":"+","operator":"◌+◌"}}}"#,
            r#"{"code":"not-in-scope","what":{"also":null,"guess":null,"name":"Image","option_of":null,"why":{"form":"a-child-module-is-so-named","of_module":"c.Set.Basic"}}}"#
            r#"{"code":"not-in-scope","what":{"also":null,"guess":null,"name":"Lent","option_of":null,"why":{"add":{"line":"from Prim.Native.Lends use Lent","module":"Prim.Native.Lends","names":["Lent"]},"form":"a-native-module-has-it","module":"Prim.Native.Lends"}}}"#
            r#"{"code":"not-in-scope","what":{"also":null,"guess":null,"name":"tight","option_of":null,"why":{"add":{"line":"from L.A use tight","module":"L.A","names":["tight"]},"also":["L.Ops"],"form":"a-module-has-it","group":"L.A","module":"L.A"}}}"#,
            r#"{"code":"not-in-scope","what":{"also":null,"guess":null,"name":"tight","option_of":null,"why":{"add":{"line":"from L.A use tight","module":"L.A","names":["tight"]},"also":[],"form":"a-module-has-it","group":"L.A","module":"L.A"}}}"#,
            r#"{"code":"not-in-scope","what":{"also":null,"guess":null,"name":"tight","option_of":null,"why":{"alias":"snug","form":"brought-under-another-name","from":"L.A"}}}"#,
            r#"{"code":"not-in-scope","what":{"also":null,"guess":{"add":{"line":"from L.A use tight","module":"L.A","names":["tight"]},"form":"did-you-mean","marks":null,"name":"tight"},"name":"tihgt","option_of":null,"why":{"form":"nothing-more-is-known"}}}"#,
            r#"{"code":"not-in-scope","what":{"also":{"form":"a-module","name":"A"},"guess":null,"name":"A","option_of":null,"why":{"form":"in-its-own","name_part":null,"owner":"A","part":{"form":"signature"}}}}"#,
            r#"{"code":"not-in-scope","what":{"also":{"form":"brought-with-its-module-so-named","name":"z"},"guess":null,"name":"z","option_of":null,"why":{"form":"in-a-where-block","function":"z","in_a_pattern":true,"name_part":null,"whose":{"form":"its-own"}}}}"#,
            r#"{"code":"not-in-scope","what":{"also":{"form":"brought-without-its-module","name":"shut"},"guess":null,"name":"shut","option_of":null,"why":{"form":"opened-further-down","line":7}}}"#,
            r#"{"code":"not-in-scope","what":{"also":{"form":"brought-without-its-module","name":"shut"},"guess":null,"name":"shut","option_of":null,"why":{"form":"unfolded-in-its-own-declaration"}}}"#,
            r#"{"code":"not-in-scope","what":{"also":{"form":"brought-without-its-module","name":"tight"},"guess":null,"name":"tight","option_of":null,"why":{"form":"in-its-own","name_part":null,"owner":"tight","part":{"form":"type"}}}}"#,
            r#"{"code":"numeral-in-a-pattern"}"#,
            r#"{"code":"opened-name-is-being-declared","name":"g"}"#,
            r#"{"code":"own-item-hides-a-module","module":"Q","own":"Q","written":"Q.nosuch.y"}"#,
            r#"{"code":"own-path-names-nothing-declared","name":"Id","why":{"form":"brought-in"},"written":"package.L.Main.Id"}"#,
            r#"{"code":"own-path-names-nothing-declared","name":"later","why":{"form":"nothing-above"},"written":"package.L.Main.later"}"#,
            r#"{"code":"own-path-names-nothing-declared","name":"t","why":{"form":"being-declared"},"written":"package.L.Main.t"}"#,
            r#"{"code":"path-goes-on-behind-a-member","item":"Id = Prim.Id","written":"Prim.Id.a.b"}"#,
            r#"{"code":"path-goes-on-behind-a-member","item":"R = L.Main.R","written":"package.L.Main.R.a.b"}"#,
            r#"{"code":"pattern-expected"}"#,
            r#"{"code":"pattern-of-a-lambda-or-a-let-of-another-form"}"#,
            r#"{"code":"public-ruleset-with-a-private-member","member":"f = L.A.W.f","set":"S","to_mark":{"form":"the-member"}}"#,
            r#"{"code":"quoted-text-in-a-pattern"}"#,
            r#"{"code":"record-of-an-open-is-not-told","operator":"◌∙◌"}"#,
            r#"{"code":"unfolding-of-itself","name":"package.L.Main.t","one_of_several":false}"#,
            r#"{"code":"variable-applied-in-a-pattern","name":"f","why":{"form":"a-definition-has-the-name"}}"#,
            r#"{"code":"variable-applied-in-a-pattern","name":"one","why":{"form":"a-module-has-one","not_brought":{"add":{"line":"from L.A use one","module":"L.A","names":["one"]},"module":"L.A"}}}"#,
            r#"{"code":"variable-applied-in-a-pattern","name":"succ","why":{"form":"none-in-scope"}}"#,
            record,
            refused.from.as_deref(),
            refused.why.name()
            Some("h"),
            Some("helper"),
            Some("L.B.Nat")
            Some("L.B.Nat")
            Some("Prim.Axiom")
            Some((Some("L.A"), "L.A")),
            Some((Some("L.Mid"), "L.Mid")),
            Some((Some("L.Mid"), "L.Mid")),
            Some((Some("L.Mid"), "L.Mid")),
            Some((Some("L.Top"), "L.Top")),
            Some(antt_terms::native::NativeModule {
            Some(antt_terms::native::NativeModule {
            Some(Hint::OfPrim { hint }) => (hint, words),
            Some(Hint::OfPrim { hint }) => (hint, words),
            stands_at,
            super::matter_term::short(e, entry),
            table: t,
            term("", "package.F.T.nope"),
            term("use F as G", "G.T.nope"),
            term("use F.T as U", "U.nope"),
            term("use F.T", "T.mk.nope"),
            term("use F.T\nfrom F use T", "T.nope"),
            told(format!("open {value} use fld")),
            told(format!("t : A.R\nt = {value}"))
            UnfoldWord::Unfold,
            UnfoldWord::Unfold,
            UnfoldWord::Unfold,
            UnfoldWord::Unfold,
            UnfoldWord::Unfolding,
            UnfoldWord::Unfolding,
            UnfoldWord::Unfolding,
            UnfoldWord::Unfolding,
            UnfoldWord::Unfolding,
            wanted,
            wanted_for: For::ADeclaration,
            wanted_for: For::AModLine,
            wanted_for: For::AModuleBrought { write },
            why,
            words,
            words,
            words,
            words,
            words,
            write.behind_package,
            write.path_is_text
            written,
            wrong.push(format!("ROW {k} FOUND {found}\nROW {k} WANTED {wanted}"));
            wrong.push(format!("ROW {k} NOT FOUND AMONG {told:?}"));
            wrong.push(format!("ROW {k} {found} {}", e.message));
            wrong.push(format!("ROW {k} {found} {}", e.message));
            }
            }
            })
            })
            },
            },
            };
            };
            };
            };
            };
        "`AA` is a module: only a definition has a body to unfold, so `unfoldable` has nothing to pass on here; remove the word"
        "`helper` is already a name of this module (it has a child module of that name); bring this name in `as` another, or rename the child module"
        "`helper` is private to `L.A` and the modules below it, so `pub use` cannot pass it on: it wants `pub` where `L.A` declares it or brings it in"
        "`Mid.AA.helper`: module `L.Mid.AA` has no `helper` that can be named from here: it is private to `L.A` and the modules below it; to be named from here it wants `pub` where `L.A` declares it or brings it in"
        "`mod «in»` is written twice"
        "`Ops.◌+◌` is already brought in as `◌+◌`, so `Ops.◌*◌` cannot be brought in as `◌+◌` too: `Ops.◌+◌` has `infixl 6` and `Ops.◌*◌` has no declared fixity, and one name has only one fixity; bring one of them in `as` another name, or leave one out and write it qualified"
        "`Other` comes by two globs and means two modules: the glob of `«package».Set.Basic` brings one and that of `«package».Set.Image` brings `«package».Far`. Name the one that is meant, which covers both: `use «package».Set.Image.Other`"
        "`Own.ph` cannot be named here: it is private to `«package».Own` and the modules below it; to be named from here it wants `pub` where `«package».Own` declares it or brings it in"
        "`Prim.Axiom.Lem`: module `Prim` has no `Axiom` that can be named from here (`Prim.Axiom` is the built-in axiom module, which — unlike `Prim` — is not open: add `use Prim.Axiom` to write `Axiom.…`, or `from Prim.Axiom use …`)"
        "`Prim.Native.Nat`: module `Prim` has no `Native` that can be named from here (a `Prim.Native.…` module belongs to a native extension, and antt found none by this path: bring it in by a line, as in `use Prim.Native.Nat`, and write its names as `Nat.…`)"
        "`Q.z` is already brought in as `t`, so `Q.s` cannot be brought in as `t` too: both are constructors of `N`, and only the expected data type tells apart constructors that share a name; bring one of them in `as` another name, or leave one out and write it qualified"
        "`shut-two` cannot be unfolded from here, so `unfoldable` has nothing to pass on: module `L.A` does not mark it `unfoldable`. Give it a line of its own, without the mark"
        "`shut-two` is already brought in and names something else; bring this one in `as` another name"
        "`shut-two`: remove `unfoldable` from this line, or mark it `unfoldable` in module `L.A` (`L.A` does not mark it, so only `L.A` and the modules below it may unfold it; this module may do so without the word, and cannot pass that right on)"
        "`shut` is ambiguous: brought in from `«in»` and `«open»` (2 declarations); write it qualified, or bring one of them in `as` another name"
        "`two` is a module here, since `use a.b` brings a module, and only a definition has a body to unfold. For the item `two` that module `L.Q` has too, write `unfoldable pub from L.Q use two`"
        "`X` already names module `L.A` here; choose another name (`use L.two as …`)"
        "`z` in module `L.A` is a constructor, which has no members"
        "`«in»` is already a name of this module (the library has a child module of that name); bring the module in under another name (`use L.A as …`)"
        "a-module"
        "abbrev mutual\n  data A : Type 0 where\n    a : A\n",
        "add `use package.L.Nat as X`, with a name `X` that is free here, and write `X.P`"
        "axiom t : ℕ\nt = zero\n",
        "c.Set",
        "c.W",
        "data D (a : D) : Type 0 where\n  c : D a\n",
        "data D : Type 0 where\n  c : c\n",
        "data D : Type 0 where\n  c : D\n  c : D\n",
        "f : ℕ → ℕ\nf n = zero n\n  where\n    zero : ℕ → ℕ\n    zero m = h m\n      where\n        h : ℕ → ℕ\n        h zero = m\n        h (suc k) = k\n",
        "f : ℕ\nf = zero\n\na : ℕ\na = zero\nunfolding f\n",
        "f : ℕ\nf = zero\n\naxiom a : ℕ\nunfolding f\n",
        "f : ℕ\nf = zero\n\nmutual\n  a : ℕ\n  a = zero\n  unfolding f\n  b : ℕ\n  b = zero\n",
        "f : ℕ\nf = zero\n\nmutual\n  a : ℕ\n  unfolding f\n  a = zero\n  b : ℕ\n  b = zero\n",
        "f : ℕ\nf = zero\n\nmutual\n  unfolding f\n  data A : Type 0 where\n    a : A\n",
        "f : ℕ\nf = zero\n\nt : ℕ\nunfolding f f\nt = zero\n",
        "f : ℕ\nf = zero\n\nunfoldable abbrev mutual\n  unfolding f\n  data A : Type 0 where\n    a : A\n",
        "from c.Set.Basic use *\nfrom c.Set.Alias use *\n",
        "from L use List\n\ndata T : Type 0 where\n  leaf : T\n  node : List T → T\n",
        "from package.L.Nat use a2\n\n{OWN}x : Type 0\nx = L.Nat.P\n"
        "infix 4 foo\nfoo : ℕ\nfoo = zero\n",
        "infix 4 «in»\n«in» : ℕ\n«in» = zero\n",
        "infix 9 t◌\nt◌ : ℕ → ℕ\nt◌ a = a\n\nt : Id ℕ (t zero) zero → ℕ\n(t) p = zero\n",
        "infixl 6 ◌+◌\n\npub data P : Type 0 where\n  p : P\n  ◌+◌ : P → P → P\n\npub data Q : Type 0 where\n  q : Q\n  ◌*◌ : Q → Q → Q\n",
        "infixl 6 ◌steps◌\n◌steps◌ : ℕ → ℕ → ℕ\n◌steps◌ a b = a\n\nt : ℕ\nt = cc steps 2\n",
        "infixl 6 ◌«←»◌\n◌«←»◌ : ℕ → ℕ → ℕ\na «←» b = a\n\nt : ℕ → ℕ\nt = λ «←». zero\n",
        "infixl 6 ◌⊕◌\ndata B : Type 0 where\n  ◌⊕◌ : B → B → B\n  e : B\n\nt : B → ℕ\nt (e ⊕◌) = zero\n",
        "infixl 6 ◌⊕◌\ninfixl 7 ◌⊕◌\n◌⊕◌ : ℕ → ℕ → ℕ\na ⊕ b = a\n",
        "infixl 6 ◌⊕◌\nmod _ (n : ℕ) where\n  infixl 7 ◌⊕◌\n  ◌⊕◌ : ℕ → ℕ → ℕ\n  a ⊕ b = a\n",
        "infixl 6 ◌⊕◌\nt : ℕ\nt = zero\n",
        "infixl 6 ◌⊕◌\n◌⊕◌ : ℕ → ℕ → ℕ\na ⊕ b = a\n\nt : ℕ → ℕ\nt = λ ⊕. zero\n",
        "infixl 6 ◌⊕◌\n◌⊕◌ : ℕ → ℕ → ℕ\na ⊕ b = a\n\n⊕ : ℕ\n(⊕) = zero\n\nt : ℕ\nt = zero ⊕ zero\n",
        "infixl 6 ◌⊕◌\n◌⊕◌ : ℕ → ℕ → ℕ\nzero ⊕ m = m\nsuc n ⊕ m = h zero\n  where\n    h : ℕ → ℕ\n    h k = suc (n ⊕ k)\n",
        "L",
        "L.A",
        "lem : ℕ\nlem = zero\n\npub ruleset S = (lem)\n",
        "lemma : ℕ\nlemma = zero\n\nt : ℕ\nt = lemna\n",
        "lemma : ℕ\nlemma = zero\n\nt : ℕ\nunfolding lemna\nt = zero\n",
        "M",
        "max_len : ℕ\nmax_len = zero\n\nt : ℕ\nt = max◌len\n",
        "mod _ (a : ℕ) where\n  data D (a : ℕ) : Type 0 where\n    c : D a\n",
        "mod _ (a : ℕ) where\n  mod _ (a : ℕ) where\n    t : ℕ\n    t = zero\n",
        "mod _ (a : ℕ) where\n  record R (a : ℕ) : Type 0 where\n    f : ℕ\n",
        "mod _ (a : ℕ) where\n  record R : Type 0 where\n    a : ℕ\n",
        "mod _ (m : ℕ) where\n  m : ℕ\n  m = zero\n",
        "mod _ (m : ℕ) where\n  t : ℕ\n  t = m\n    where\n      m : ℕ\n      m = zero\n",
        "mod _ (zero : ℕ) where\n  t : ℕ → ℕ\n  t zero = zero\n",
        "mod _ (◌⊕◌ : ℕ → ℕ → ℕ) where\n  mod _ (k : ℕ) where\n    infixl 6 ◌⊕◌\n    t : ℕ\n    t = zero\n",
        "module `L.A` has no `*` that can be named from here. Here `*` is a name like any other. A glob is written `from L.A use *`, and is for a module below the file's own"
        "module `L.A` has no `helper` that can be named from here: it is private to `L.A` and the modules below it; to be named from here it wants `pub` where `L.A` declares it or brings it in"
        "module `L.A` is already brought in as `X`: one name per module in a file"
        "module `L.Mid.AA` has no `nope` that can be named from here"
        "module `Prim` has no `Lem` that can be named from here (`Lem` is the built-in module `Prim.Axiom`'s, not `Prim`'s: `from Prim.Axiom use Lem`)"
        "module `Prim` has no `Native` that can be named from here (a `Prim.Native.…` module belongs to a native extension, and antt found none by this path: bring it in by a line, as in `use Prim.Native.Nat`, and write its names as `Nat.…`)"
        "module `Prim` has no `nope` that can be named from here (`Prim` is the built-in prelude, open in every file; a library cannot have a module of that name — a `src/Prim.antt` is refused)"
        "mutual\n  a : ℕ → ℕ\n  a n = h\n    where\n      h : ℕ\n      h = b n\n  b : ℕ → ℕ\n  b n = n\n",
        "mutual\n  a : ℕ\n  a = zero\n    where\n      b : ℕ\n      b = zero\n  b : ℕ\n  b = zero\n",
        "mutual\n  a : ℕ\n  a = zero\n  a : ℕ\n  a = zero\n",
        "mutual\n  abbrev a : ℕ\n  a = zero\n  b : ℕ\n  b = zero\n",
        "mutual\n  axiom a : ℕ\n  b : ℕ\n  b = zero\n",
        "mutual\n  data A : Type 0 where\n    c : A\n  data B : Type 0 where\n    c : B\n",
        "mutual\n  mod _ (n : ℕ) where\n    a : ℕ\n    a = zero\n",
        "mutual\n  mutual\n    a : ℕ\n    a = zero\n",
        "mutual\n  record W : Type 0 where\n    f : ℕ\n  a : ℕ\n  a = zero\n",
        "mutual\n  ruleset S = (zero)\n  a : ℕ\n  a = zero\n",
        "mutual\n  unfoldable a : ℕ\n  a = zero\n  b : ℕ\n  b = zero\n",
        "mutual\n  unfolding a\n  a : ℕ\n  a = zero\n  b : ℕ\n  b = zero\n",
        "mutual\n  unfolding a\n  a : ℕ\n  a = zero\n",
        "Ops",
        "pick◌k : ℕ\npick◌k = zero\n\nt : ℕ\nt = pick_k\n",
        "pub data L : Type 0 where\n  one : L → L\n  ◌∷◌ : L → L → L\n",
        "pub data List (A : Type 0) : Type 0 where\n  nil : List A\n  cons : A → List A → List A\n",
        "pub data W : Type 0 where\n  w : W\n\nunfoldable pub diag : Type 1\ndiag = Type 0\n",
        "pub ruleset S = (zero)\n",
        "record R (a : ℕ) : Type 0 where\n  a : ℕ\n",
        "record R : Type 0 where\n  a : ℕ\n  a : ℕ\n",
        "record R : Type 0 where\n  f : R\n",
        "record R : Type 0 where\n  infixl 5 ◌⊕◌\n  a : ℕ\n",
        "record R : Type 0 where\n  tt : ℕ\n\nmod _ (r : R) where\n  t : ℕ\n  t = tt\n\n  open r use tt\n",
        "record R : Type 1 where\n  A as B : Type 0\n  a : (B : Type 0) → A\n",
        "record R : Type 1 where\n  A as B : Type 0\n  a : A\n",
        "record R : Type 1 where\n  f : Type 0\n\nthe_record : R → R\nthe_record r = r\n\n";
        "record Unit : Type 0 where\n  f : Unit\n",
        "record W : Type 0 where\n  f : ℕ\n  g : ℕ\n\nw : W\nw = record { f = zero; g = zero }\n\nmod _ (f : ℕ) where\n  open w use f\n",
        "record W : Type 0 where\n  f : ℕ\n  g : ℕ\n\nw : W\nw = record { f = zero; g = zero }\n\nopen w use f, g as f\n",
        "record W : Type 0 where\n  f : ℕ\n\nt : W → ℕ\nt = λ record { f = a; f = b }. a\n",
        "record W : Type 0 where\n  f : ℕ\n\nw : W\nw = record { f = zero }\n\nmutual\n  open w use f\n  a : ℕ\n  a = zero\n",
        "ruleset S = (S)\n",
        "t : (a : ℕ) → ℕ\nt b = a\n",
        "t : (a a : ℕ) → ℕ\nt a b = zero\n",
        "t : (k n : ℕ) → ℕ\nt k n = search depth n\n",
        "t : (n : ℕ) → Type n\nt n = ℕ\n",
        "t : (φ : 𝔽) → ℕ [ φ = 0 ↦ zero ]\nt φ = zero\n",
        "t : (∨ : ℕ) (i : 𝕀) → ℕ [ i = 0 ∨ i = 1 ↦ zero ]\nt n i = zero\n",
        "t : t\nt = zero\n",
        "t : Type 0\nt = (a a : ℕ) × ℕ\n",
        "t : Type 0\nt = record { f : ℕ; f : ℕ }\n",
        "T : Type 0\nT = ℕ\n\nf : ℕ\nf = zero\n  where\n    T : T\n    T = zero\n",
        "t : Type 1\nt = Lem\n",
        "t : Type 1\nt = record {0 as B : Type 0; a : «0»}\n",
        "t : {a : ℕ} → ℕ\nt = a\n",
        "t : {two : ℕ} → ℕ → ℕ\nt two = two'\n",
        "t : {two : ℕ} → ℕ\nt = two'\n",
        "t : ℕ [ k = 0 ↦ zero ]\nt = zero\n",
        "t : ℕ [ k ↦ zero ]\nt = zero\n",
        "t : ℕ × ℕ → ℕ\nt = λ (zero, b). b\n",
        "t : ℕ → {a : ℕ} → ℕ\nt b = a\n",
        "t : ℕ → ℕ → ℕ\nt = λ a a. a\n",
        "t : ℕ → ℕ → ℕ\nt = λ n. λ n. n'\n",
        "t : ℕ → ℕ → ℕ\nt a a = zero\n",
        "t : ℕ → ℕ → ℕ\nt n t = n\n",
        "t : ℕ → ℕ\nt ((a, b) c) = zero\n",
        "t : ℕ → ℕ\nt (Prim.tt zero) = zero\n",
        "t : ℕ → ℕ\nt (x → h) = zero\n",
        "t : ℕ → ℕ\nt = elim [ zero ↦ zero | suc (zero → h) ↦ h ]\n",
        "t : ℕ → ℕ\nt = elim [ zero ↦ zero | suc a a ↦ zero ]\n",
        "t : ℕ → ℕ\nt = elim [ zero ↦ zero | suc n ↦ _] ]\n",
        "t : ℕ → ℕ\nt = fun\n",
        "t : ℕ → ℕ\nt n = go\n  where\n    go : ℕ\n    go = t n\n",
        "t : ℕ → ℕ\nt n = n\n  where\n    n : ℕ\n    n = zero\n",
        "t : ℕ → ℕ\nt n = unfold n in n\n",
        "t : ℕ → ℕ\nt Prim.tt = zero\n",
        "t : ℕ → ℕ\nt step = assumption steps 3\n",
        "t : ℕ → ℕ\nt steps = rw steps at steps steps 2\n",
        "t : ℕ\n",
        "t : ℕ\nt = [ zero ]\n",
        "t : ℕ\nt = do\n  suc (← zero)\n",
        "t : ℕ\nt = do\n  x ← zero\n  x\n",
        "t : ℕ\nt = do\n  zero\n  zero\n",
        "t : ℕ\nt = go\n  where\n    go {ℓ} : ℕ\n    go = zero\n",
        "t : ℕ\nt = grind depth 3\n",
        "t : ℕ\nt = later\n\nlater : ℕ\nlater = zero\n",
        "t : ℕ\nt = package.Prim.search depth 1 depth 2\n",
        "t : ℕ\nt = qqqqqqqq\n",
        "t : ℕ\nt = rw {0} zero\n",
        "t : ℕ\nt = search depth 1 depth 2\n",
        "t : ℕ\nt = search depth 99999999999999999999999\n",
        "t : ℕ\nt = simp [ zero ] zero\n",
        "t : ℕ\nt = simp steps 3\n",
        "t : ℕ\nt = unfold zero in zero\n",
        "t : ℕ\nt = zero\n  where\n    go : ℕ\n",
        "t : ℕ\nt = zero\n  where\n    go = zero\n",
        "t : ℕ\nt = zero\n  where\n    t : ℕ\n    t = zero\n",
        "t : ℕ\nt = zero\n\nt : ℕ\nt = zero\n",
        "t : ℕ\nt = ‹out\n",
        "t : ℕ\nt = ‹private\n",
        "t : ℕ\nt = ⟨i⟩\n",
        "t : ℕ\nunfolding t\nt = zero\n",
        "t : ℕ\nunfolding ℕ\nt = zero\n",
        "t {h ≥ _} : ℕ\nt = zero\n",
        "t {ℓ ℓ} : ℕ\nt = zero\n",
        "t {ℓ} : ℕ → ℕ\nt ℓ = zero\n",
        "the glob of `c.Set.Alias` brings the module `«package».M` as `Oth`: module `«package».M` is already brought in as `M`: one name per module in a file. A line that names the module covers what the globs bring: `use c.Set.Alias.Oth`"
        "the glob of `«package».A` is refused: `*` brings every name of a module below the file's own, and `«package».A` does not stand below `«package».X`. Name what is wanted, `from «package».A use …`, or bring the module in, `use «package».A`"
        "unfoldable abbrev mutual\n  a : ℕ\n  a = zero\n  b : ℕ\n  b = zero\n",
        "unfoldable abbrev t : ℕ\nt = zero\n",
        "unfoldable mutual\n  data A : Type 0 where\n    a : A\n",
        "use package.L.Nat as N\n\n{OWN}x : Type 0\nx = L.Nat.P\n"
        "{entry}: {:?}: {}",
        "{finding:?}"
        "{further:?}"
        "{further:?}"
        "{said}"
        "{why}"
        "{write:?}"
        "◌+◌ : ℕ → ℕ → ℕ\na + b = a\n\nt : ℕ → ℕ\nt n = n+n\n",
        "◌>>=◌ : ℕ → (ℕ → ℕ) → ℕ\na >>= f = f a\n\nt : ℕ\nt = do\n  (a, a) ← zero\n  a\n",
        "◌>>=◌ : ℕ → (ℕ → ℕ) → ℕ\na >>= f = f a\n\nt : ℕ\nt = do\n  zero ← zero\n  zero\n",
        "◌⊕◌ : ℕ ⊕ ℕ\na ⊕ b = zero\n",
        &files,
        &files,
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
        ("AA", "ui", (Some("L.Mid"), "L.Mid"), (None, None, "AA"))
        ("c.Set.Alias", "pub use «package».M as Oth\n"),
        ("c.Set.Basic", "pub use «package».M\n"),
        ("c.Set.Image", "pub data I : Type 0 where\n  i : I\n"),
        ("F.Defs", "pub mod TD\n"),
        ("F.Defs.TD", "pub data T : Type 0 where\n  mk : T\n"),
        ("from F use T.nope\n".into(), has_no.into()),
        ("from F.T use nope\n".into(), has_no.into()),
        ("from L.A use P.snd\n", "P.snd", "P"),
        ("L", "pub mod A\n"),
        ("L", "pub mod A\n"),
        ("L", "pub mod A\n"),
        ("L", "pub mod A\n"),
        ("L", "pub mod A\nmod Hid\n"),
        ("L", "pub mod A\nmod Hid\npub mod X\n"),
        ("L", "pub mod A\npub mod B\nmod Hid\n"),
        ("L", "pub mod A\npub mod B\npub mod Mid\n"),
        ("L", "pub mod A\npub mod B\npub mod N\n"),
        ("L", "pub mod Low\n"),
        ("L", "pub mod Mid\npub mod two\n"),
        ("L", "pub mod Nat\n"),
        ("L.A", "mod Low\n"),
        ("L.A", "pub data N : Type 0 where\n  z : N\n  s : N → N\n"),
        ("L.A", "pub data N : Type 0 where\n  z : N\n  s : N\n"),
        ("L.A", "pub mod Nat\n"),
        ("L.A", "pub mod Sub\n"),
        ("L.A", "pub record R : Type 1 where\n  pub fld : Type 0\n"),
        ("L.A", "pub shut : Type 1\nshut = Type 0\n"),
        ("L.A", "pub x : Type 1\nx = Type 0\n"),
        ("L.A", "pub «in» : Type 1\n«in» = Type 0\n"),
        ("L.A", None, "no-plugin")
        ("L.A.Low", "pub t : Type 1\nt = Type 0\n"),
        ("L.A.Nat", "pub data P : Type 0 where\n  a : P\n"),
        ("L.A.Sub", ""),
        ("L.A.Sub", "L.A.Sub", true, false)
        ("L.A.Sub", "pub mod Deep\n"),
        ("L.A.Sub.Deep", ""),
        ("L.B", "pub data M : Type 0 where\n  y : M\n"),
        ("L.B", "pub from L.A use N, z, s\npub use L.N\n"),
        ("L.B", "pub mod Nat\n"),
        ("L.Hid", ""),
        ("L.Hid", "pub mod Deep\n"),
        ("L.Hid", "pub mod Deep\n"),
        ("L.Hid.Deep", "pub t : Type 1\nt = Type 0\n"),
        ("L.Hid.Deep", "pub t : Type 1\nt = Type 0\n"),
        ("L.Hid.Deep.t", "L.Hid", "private")
        ("L.Mid", "pub mod Sub\nuse L.two\n"),
        ("L.Mid.AA", Some("M"), &WhyNot::no_such_name("L.A", "nope"))
        ("L.Mid.Sub", ""),
        ("L.N", ""),
        ("L.Nat", true, Some("X"))
        ("L.Q.two", "unfoldable-use-of-a-module-that-shares-its-name")
        ("L.Top", "pub use L.Mid as MM\n"),
        ("L.two", ""),
        ("L.two", "pub data two : Type 0 where\n"),
        ("L.X", ""),
        ("L.X", "pub use L.Hid\n", "L.Hid", "L.Hid", "not-passed-on"),
        ("M", "from L.A use syntax ⟦◌⟧\n", "L.A", "L.A", "no-plugin"),
        ("M", "use L.Hid\n", "L.Hid", "L.Hid", "private"),
        ("Mid.AA.helper", "module-has-no-such-name-for-a-term")
        ("N", "N", Some("L.A.N")),
        ("Nat.b2", "write `L.B.Nat.b2`"),
        ("on.a", "is followed by a space: `on. a`)"),
        ("package", "pub mod A\n"),
        ("package", "pub mod A\npub mod X\n"),
        ("package", "pub mod B\n"),
        ("package", "pub mod M\n"),
        ("package", "pub mod Own\n"),
        ("package", "pub mod Own\n"),
        ("package.A", "pub y : Type 1\ny = Type 0\n"),
        ("package.B", "pub data D : Type 0 where\n  d : D\n"),
        ("package.Far", "pub data F : Type 0 where\n  f : F\n"),
        ("package.M", "pub shut : Type 1\nshut = Type 0\n"),
        ("package.Other", "pub data O : Type 0 where\n  a : O\n"),
        ("package.Own", "ph : Type 1\nph = Type 0\n"),
        ("package.Own", "pub mod K\n"),
        ("package.Own.K", "hk : Type 1\nhk = Type 0\n"),
        ("package.Set.Basic", "pub use «package».Other\n"),
        ("package.Set.Image", "pub use «package».Far as Other\n"),
        ("Prim.Axiom as Ax", "Ax"),
        ("Prim.Axiom as «in»", "«in»"),
        ("Prim.Axiom", "Axiom"),
        ("Prim.Axiom", "Prim.Axiom", true, &None)
        ("R.f", "f", Some("L.A.R.f")),
        ("s", Some("t"), (Some("L.A.s"), Some("L.A"), "s"))
        ("shut-two", "import-under-a-name-that-is-taken")
        ("use L.A\n\nx : A.P → Type 0\nx = A.P.snd\n", "A.P.snd", "P"),
        ("X", "module-under-the-name-of-another-module")
        ("Y", "module-is-brought-in-under-another-name")
        ("z", "z", None),
        ("z.more", (Some("L.A"), "L.A"), (None, None, "z"))
        ("⟨ ⊥ ⟩.0", "put that in parentheses: `(… ⟩).0`"),
        (&*add.module, add.behind_package, add.renamed.as_deref()),
        (&*at, &*bars.module, bars.why.name()),
        (&*at, &*rest),
        (&*at, code),
        (&*at, code),
        (&*at, code),
        (&*at, code),
        (&*at, code),
        (&*refused.written, refused.from.as_deref(), &refused.why),
        (&*rest, whole.as_deref()),
        (&*rest, whole.as_deref()),
        (&*rest, whole.as_deref()),
        (&["A", "B"][..], (Some("A.one"), Some("A"), "uno")),
        (&["B"][..], (None, None, "uno")),
        (&line.module, &line.path),
        (&None, Some((Some("L.A"), "L.A")))
        (**finding).clone(),
        (e.kind.clone(), "no-plug-in-for-an-imported-syntax", false)
        (flags.iter().filter(|(on, _)| *on).map(|(_, c)| *c)).collect(),
        (hint, glob.as_deref().map(module)),
        (item(&clash.was), item(&clash.is), item(&clash.under)),
        (l.0, l.1, &*l.3, l.5, l.6),
        (l.0, l.1, &*l.3, l.5, l.6),
        (l.1, &*l.3, l.5, l.6),
        (l.1, l.2, l.6),
        (l.1, l.2, l.6),
        (l.1, l.5, l.6),
        (leaf(l, entry).5, leaf(l, entry).6),
        (leaf.came == Came::AsData, 'd'),
        (leaf.name.whole(), named.whole()),
        (leaf.public, 'p'),
        (leaf.syntax, 's'),
        (leaf.to_bring == Some(ToBring::AModule), 'b'),
        (leaf.to_bring == Some(ToBring::AnItem), 'i'),
        (leaf.unfoldable, 'u'),
        (marks.iter().filter(|(on, _)| *on).map(|(_, c)| *c)).collect(),
        (matter.kind(), matter.code(), e.reclassed()),
        (rest, module(&m).0.map(str::to_string), write)
        (rest.to_string(), what.write.clone())
        (Some("L.A.open-two"), Some("L.A"), "open-two")
        (Some("L.A.shut-two"), Some("L.A"), "shut-two")
        (Some("L.A.shut-two"), Some("L.A"), "shut-two")
        (Some("L.List"), Some("L.List"))
        (Some("Prim.Axiom.Lem"), Some("Prim.Axiom"), "Lem")
        (stands_at.clone(), rest.to_string(), what.further.clone())
        (term("", "F.T.nope"), format!("`F.T.nope`: {has_no}")),
        (term("use F.T", "T.nope"), format!("`T.nope`: {has_no}")),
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
        )
        )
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
        **write,
        ..
        ..
        .collect();
        .map(|(n, s)| (n.to_string(), s.to_string()))
        .or_else(|| c.decls.iter().find_map(|d| d.errors.first()))
        .unwrap_or_else(|| panic!("not refused: {entry}"));
        // (a member of another module: a field, whose whole name has its record's)
        // (a name that is being declared, and what else has its spelling: a module, first with a remark in words behind the finding, "; what `A` hides is written `package.L.A.W`"; an
        // (a name that nothing binds, and a module at hand has it)
        // (a name that nothing binds: a module has it; the axiom module has it; it is a part of an operator that a module has; the nearest name is a module's)
        // (a name to unfold that is being declared, or that a line further down takes)
        // (a new name that wants its marks keeps them)
        // (an item `N`, with its constructors, and a module's row `N`)
        // (an item and a module of one spelling)
        // (behind a module's name the sentence states the record by its own name)
        // (by the file's own whole path)
        // (in a `where` block)
        // (it passes a type on alone, a module under another name, and a module without `pub`)
        // (It passes on one `shut` and declares another. It is refused for that, and its table has two rows under one spelling.)
        // (It passes on one `shut` and declares another. It is refused for that, and its table has two rows under one spelling.)
        // (under the module's own last name, which the path does not end in)
        // item whose module is brought in under the spelling too)
        ] {
        ] {
        antt_syntax::message_spelling(message, &|part| match part {
        antt_terms::with_large_stack(move |stack| {
        antt_terms::with_large_stack(move |stack| {
        around: Around::Data { named, .. },
        assert!(c.globals.lookup(whole).is_some(), "{whole}");
        assert!(rest.ends_with(ends), "{term}: {rest}");
        assert!(said.contains(says), "{entry}{said}");
        assert!(words.contains(said), "{words}");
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
        assert_eq!((&*at, code), ("L.A.Sub", "name-is-a-module"));
        assert_eq!((&*b.module, b.why.name()), (bars, why), "{entry}");
        assert_eq!((&*marks, before, last, renamed), written, "{entry}");
        assert_eq!((&*stands_at, code), ("L.A", CODE), "{entry}");
        assert_eq!((&*stands_at, code), (at, "import-refused"), "{entry}");
        assert_eq!((&*stands_at, code), (at, "module-bars-a-path"), "{entry}");
        assert_eq!((&*stands_at, code), (at, "private-field"), "{entry}");
        assert_eq!((&*stands_at, code), (at, CODE), "{entry}");
        assert_eq!((&*stands_at, code), (at, CODE), "{entry}");
        assert_eq!((after, is, &of.kind), (&word, &it_is, &kind), "{entry}");
        assert_eq!((item(name), made_by), ((None, None, "A"), &by), "{entry}");
        assert_eq!((item(name), made_by), ((None, None, at), &by), "{entry}");
        assert_eq!((item(name), made_by), ((None, None, at), &by), "{entry}");
        assert_eq!((module(p), t.as_deref().map(module)), (path, table));
        assert_eq!(*after, word, "{entry}");
        assert_eq!(by_a_glob, &None, "{entry}");
        assert_eq!(code, "nothing-before-the-dot-is-in-scope", "{entry}");
        assert_eq!(code, "unfoldable-use-of-no-definition");
        assert_eq!(code, "use-line-for-a-module-ends-at-no-module");
        assert_eq!(code, "use-path-ends-in-no-item");
        assert_eq!(found(&files, "M", &entry).2, says, "{entry}");
        assert_eq!(item(alias), (None, None, under));
        assert_eq!(item(n), (None, None, name), "{entry}");
        assert_eq!(item(n), (None, None, name), "{entry}");
        assert_eq!(item(name), (None, None, "A.hid"), "{entry}");
        assert_eq!(item(written), (None, None, "L.A.Sub"));
        assert_eq!(module(&what.module), (Some("L.Nat"), "L.Nat"), "{entry}");
        assert_eq!(module(m), (Some("L.A.Sub"), "L.A.Sub"));
        assert_eq!(module(private_to), (Some("L.A"), "L.A"), "{entry}");
        assert_eq!(name, (None, None, &*stands_at), "{entry}");
        assert_eq!(told(&lower, module, entry), said, "{module}: {entry}");
        assert_eq!(whole_of(written), whole);
        assert_eq!(words, format!("`{name}`: {}", b.words()), "{entry}");
        assert_eq!(words, refused.words(), "{entry}");
        assert_eq!(words, said, "{entry}");
        assert_eq!(words, said, "{entry}");
        assert_eq!(words, said, "{entry}");
        assert_eq!(words, said, "{entry}");
        assert_eq!(words, said, "{entry}");
        assert_eq!(words, says);
        assert_eq!(words, says);
        assert_eq!(words, says, "{entry}");
        assert_eq!(words, says.replace("{}", no_item));
        c.stopped.as_ref().expect("it stopped").message.finding(),
        check_with(
        check_with(
        check_with(
        crate::message::Import::module("L.two").renamed("…")
        e.message.changed_by(),
        e.message.finding(),
        e.message.since(),
        e.span.text(entry).to_string(),
        e.words()
        else {
        else {
        else {
        else {
        else {
        else {
        else {
        else {
        else {
        ends_so("from L.A.Nat use P\nfrom L.B.Nat use Q\nx : Q\nx = Nat.b2\n");
        files[4],
        files[5],
        first(&c, entry),
        first(&run_as(&files, "c.Set", entry), entry),
        first(&run_as(&files, "c.Set", entry), entry)["what"]["why"]["form"],
        fn module(&self) -> Option<antt_terms::native::NativeModule> {
        fn module(&self) -> Option<antt_terms::native::NativeModule> {
        fn name(&self) -> &'static str {
        fn name(&self) -> &'static str {
        fn summary(&self) -> &'static str {
        fn summary(&self) -> &'static str {
        for (entry, line) in [
        for bring in [
        format!(
        format!(
        given,
        glob,
        hint,
        hint,
        if found != wanted {
        if found != wanted || e.message.to_string() != said {
        if found != wanted || e.message.to_string() != said {
        instead: ToBringTheModule::Write { write, .. },
        item(&leaf.name),
        item(name),
        item(taken_by),
        leaf(l, entry),
        leaf(l, entry),
        leaf(l, entry),
        leaf(l, entry),
        leaf(l, entry).6,
        leaf(l, entry).6,
        leaf.module_at.text(entry),
        leaf.name.whole().expect("one row answers").to_string()
        leaf.path.spelled(),
        leaf.renamed.as_ref().map(|new| item(new).2),
        leaf: l,
        leaf: l,
        leaf: l,
        leaf: l,
        leaf: l, module: m, ..
        leaf: l, module: m, ..
        leaf: l, module: m, ..
        let (_, _, _, finding) = found(&lib(), "M", &format!("use L.A.{written}\n"));
        let (_, _, words, _) = found(&[], "M", &format!("{record}{text}"));
        let (_, _, words, _) = found(&files, "M", entry);
        let (_, _, words, finding) = found(&[], "M", entry);
        let (_, _, words, finding) = found(&[], "M", entry);
        let (_, code, words, finding) = found(&lib(), "L.A.Sub", entry);
        let (_, code, words, finding) = found(&lib(), "M", &entry);
        let (_, code, words, finding) = found(&lib(), "M", &entry);
        let (_, rest, _) = drawn(&format!(
        let (_, rest, further) = drawn(entry);
        let (at, code, words, finding) = found(&lib(), "M", &entry);
        let (hint, words) = of_prim(format!("{tree};Prim.Axiom"));
        let (marks, before, last, renamed) = line(write.as_ref().expect("it is written"));
        let (name, before, last) = (item(&what.name), item(&what.before), item(&what.last));
        let (stands_at, code, words, finding) = found(&files, "M", &entry);
        let (stands_at, code, words, finding) = found(&files, "M", &entry);
        let (stands_at, code, words, finding) = found(&files, "M", entry);
        let (stands_at, code, words, finding) = found(&files, "M", entry);
        let (stands_at, code, words, finding) = found(&files, "M", entry);
        let (stands_at, code, words, finding) = found(&files, "M", entry);
        let (stands_at, code, words, finding) = found(&files, "M", entry);
        let (stands_at, code, words, finding) = found(&files, name, entry);
        let (stands_at, code, words, finding) = found(&lib(), "M", entry);
        let (stands_at, code, words, finding) = found(&lower, "M", entry);
        let (stands_at, code, words, finding) = found(&with_a_child, "M", entry);
        let (stands_at, code, words, finding) = found(files, "M", &entry);
        let all = || (c.stopped.iter()).chain(c.decls.iter().flat_map(|d| d.errors.iter()));
        let begins = "`L.Nat.P`: `L` is a declaration of this file here, and hides the library of that name, so `L.Nat` is not read as a module's whole path; ";
        let begins = format!(
        let c = check(src.clone());
        let c = run_as(&files, "L.Main", &entry);
        let c = run_as(&files, "L.Main", &entry);
        let c = run_as(&files, "L.Main", entry);
        let c = run_as(files, module, entry);
        let code = |e: &crate::elab::error::ElabError| e.message.matter().map(|found| found.code());
        let e = (c.stopped.as_ref())
        let e = (c.stopped.as_ref())
        let e = (c.stopped.as_ref())
        let e = (c.stopped.as_ref())
        let entry = format!("unfoldable from L.A use {written}\n");
        let entry = format!("x : Type 0\nx = L.A.Sub\n{more}");
        let entry = format!("{header}x : Type 0\nx = Prim.Axiom\n");
        let entry = format!("{HEAD}{rest}");
        let entry = format!("{HEAD}{rest}");
        let entry = format!("{line}\n");
        let entry = format!("{PRE}{text}");
        let entry = format!("{PRE}{text}");
        let Finding::AlreadyANameOfThisModule {
        let Finding::AlreadyANameOfThisModule {
        let Finding::AlreadyANameOfThisModule {
        let Finding::DeclarationHidesALibrary { what } = finding else {
        let Finding::EndsAtAModule {
        let Finding::EndsAtNoModule { leaf, .. } = finding else {
        let Finding::EndsAtNoModule { leaf: l, write } = &finding else {
        let Finding::EndsInNoItem {
        let Finding::ImportRefused { refused, by_a_glob } = &finding else {
        let Finding::ModuleBarsAPath { name: n, bars: b } = &finding else {
        let Finding::NamedToUnfoldIsNoDefinitionOfItsModule { name, after } = &finding else {
        let Finding::NamedToUnfoldIsPrivate {
        let Finding::NamedToUnfoldIsWrittenLikeAMember {
        let Finding::NameIsAModule { written, module: m } = &finding else {
        let Finding::NoSuchName { hint, .. } = finding else {
        let Finding::NoSuchNameBehindAModule { hint, .. } = finding else {
        let Finding::NothingBeforeTheDotIsInScope { what } = finding else {
        let Finding::PrivateField {
        let Finding::UnfoldableNoDefinition { leaf: l } = &finding else {
        let found = short(e, &src);
        let found = super::matter_term::short(e, &entry);
        let found = super::matter_term::short(e, &entry);
        let Further::LastNameOfAModule { module: m, write } = further else {
        let Hint::OfPrim {
        let l = leaf(l, &entry);
        let l = leaf(l, &entry);
        let l = leaf(l, entry);
        let marks = [(write.unfoldable, "u"), (write.public, "p")];
        let marks: String = (marks.iter().filter(|(on, _)| *on).map(|(_, c)| *c)).collect();
        let natives = antt_terms::native::NativeRegistry::new(&ALL)
        let refused = c
        let registry = antt_terms::native::NativeRegistry::new(&ALL);
        let rest = words
        let rest = words
        let said = told(&cons, "M", entry);
        let Some(e) = all().find(|e| code(e) == wanted["code"].as_str()) else {
        let src = format!("{NUMBERS}{text}");
        let stopped = c.stopped.iter().map(|e| e.words().into_owned());
        let told = |text: String| {
        let wanted: serde_json::Value = serde_json::from_str(matter).expect("it is JSON");
        let wanted: serde_json::Value = serde_json::from_str(matter).expect("it is JSON");
        let wanted: serde_json::Value = serde_json::from_str(matter).expect(matter);
        let wanted: serde_json::Value = serde_json::from_str(matter).expect(matter);
        let whole = (why_is == NoItem::ConstructorNotPassedOn).then(|| format!("L.A.{member_is}"));
        let whole = format!("L.A.{head}");
        line.name_as.as_deref(),
        local,
        local,
        match hint.map(|hint| *hint) {
        match hint.map(|hint| *hint) {
        matches!(
        matches!(further, Further::AnOpenerOfAnotherLanguage),
        matches!(further, Further::PerhapsABindersDot),
        matches!(write, ThroughTheModule::ByItsWholePath),
        matter.code(),
        module(&leaf.stood_in),
        module(&leaf.taken_from),
        module: m,
        name,
        name,
        panic!("no matter of the parser's: {}", e.words())
        panic!("no matter of the scope checker's: {}", e.words())
        panic!("no matter: {}", e.words())
        panic!("no matter: {}", e.words())
        panic!("no matter: {}", e.words())
        panic!("no matter: {}", t.errors[0].words())
        panic!("no module can be had without a project");
        panic!("{clash:?}")
        panic!("{clash:?}")
        panic!("{finding:?}")
        panic!("{finding:?}")
        panic!("{finding:?}")
        panic!("{finding:?}")
        panic!("{finding:?}")
        panic!("{finding:?}")
        panic!("{finding:?}")
        panic!("{finding:?}")
        panic!("{finding:?}")
        panic!("{finding:?}")
        panic!("{finding:?}")
        panic!("{finding:?}")
        panic!("{finding:?}")
        panic!("{finding:?}")
        panic!("{finding:?}")
        panic!("{finding:?}")
        panic!("{finding:?}")
        panic!("{finding:?}")
        panic!("{finding:?}")
        panic!("{finding:?}")
        panic!("{finding:?}")
        panic!("{finding:?}")
        panic!("{finding:?}")
        panic!("{finding:?}")
        panic!("{further:?}")
        panic!("{further:?}")
        panic!("{hint:?}")
        panic!("{hint:?}")
        panic!("{hint:?}")
        panic!("{line:?}")
        panic!("{nested:?}")
        panic!("{path:?}")
        panic!("{path:?}")
        panic!("{write:?}")
        panic!("{write:?}")
        panic!("{write:?}")
        panic!("{write:?}")
        r#"{"a_variable":false,"after":{"form":"unfold"},"code":"named-to-unfold-is-no-definition","name":"zero"}"#,
        r#"{"a_variable":false,"after":{"form":"unfolding"},"code":"named-to-unfold-is-no-definition","name":"ℕ"}"#,
        r#"{"a_variable":true,"after":{"form":"unfold"},"code":"named-to-unfold-is-no-definition","name":"n"}"#,
        r#"{"added":[{"form":"noted-by-the-scope-checker","note":{"form":"a-list-asks-for-it"}}],"code":"not-in-scope","what":{"also":null,"guess":null,"name":"[]","option_of":null,"why":{"form":"nothing-more-is-known"}}}"#,
        r#"{"after":{"form":"unfolding"},"code":"named-twice-to-unfold","name":"f = scratch.T.f"}"#,
        r#"{"axiom":"a","code":"unfolding-line-under-an-axiom"}"#,
        r#"{"axiom":"t","code":"axiom-with-clauses"}"#,
        r#"{"code":"atomic-expression-expected"}"#,
        r#"{"code":"axiom-in-a-mutual-block"}"#,
        r#"{"code":"bound-of-a-level-parameter","name":"h"}"#,
        r#"{"code":"bound-twice","in_one":{"form":"bind"},"name":"a"}"#,
        r#"{"code":"bound-twice","in_one":{"form":"lambda"},"name":"a"}"#,
        r#"{"code":"bound-twice","in_one":{"form":"left-hand-side"},"name":"a"}"#,
        r#"{"code":"bound-twice","in_one":{"form":"pattern"},"name":"a"}"#,
        r#"{"code":"bound-twice","in_one":{"form":"record"},"name":"a"}"#,
        r#"{"code":"bound-twice","in_one":{"form":"sigma-binder"},"name":"a"}"#,
        r#"{"code":"bound-twice","in_one":{"form":"telescope"},"name":"a"}"#,
        r#"{"code":"bound-variable-in-a-pattern"}"#,
        r#"{"code":"clause-of-a-where-block-before-its-signature"}"#,
        r#"{"code":"cofibration-where-a-dimension-is-read","name":"φ"}"#,
        r#"{"code":"constructor-application-expected"}"#,
        r#"{"code":"constructor-declared-twice","constructor":"c"}"#,
        r#"{"code":"constructor-expected-at-the-head-of-a-pattern"}"#,
        r#"{"code":"constructor-where-names-are-bound","constructor":"zero","pattern_abbrev":false,"place":{"form":"hypothesis-pattern"}}"#,
        r#"{"code":"constructor-where-names-are-bound","constructor":"zero","pattern_abbrev":false,"place":{"form":"left-of-a-bind"}}"#,
        r#"{"code":"constructor-where-names-are-bound","constructor":"zero","pattern_abbrev":false,"place":{"form":"pattern-of-a-lambda-or-a-let"}}"#,
        r#"{"code":"declared-already-in-this-block","name":"t"}"#,
        r#"{"code":"declared-already-in-this-group","name":"a"}"#,
        r#"{"code":"declared-but-not-defined","in_a_where_block":false,"name":"t"}"#,
        r#"{"code":"declared-but-not-defined","in_a_where_block":true,"name":"go"}"#,
        r#"{"code":"declared-twice-in-a-mutual-block","constructor":"c"}"#,
        r#"{"code":"field-named-like-a-parameter-of-its-record","name":"a"}"#,
        r#"{"code":"field-stands-twice-in-a-pattern","field":"f"}"#,
        r#"{"code":"field-stands-twice-in-a-record-type","field":"f"}"#,
        r#"{"code":"fixity-of-a-module-block-declared-outside","name":"◌⊕◌"}"#,
        r#"{"code":"fixity-of-a-parameter-of-an-enclosing-block","parameter":"◌⊕◌"}"#,
        r#"{"code":"fixity-of-no-field-of-the-record","name":"◌⊕◌"}"#,
        r#"{"code":"fixity-of-no-operator","name":"foo"}"#,
        r#"{"code":"fixity-of-no-operator","name":"«in»"}"#,
        r#"{"code":"fixity-of-what-is-not-declared-here","name":"◌⊕◌"}"#,
        r#"{"code":"fixity-twice-in-a-block","first_at":"◌⊕◌","name":"◌⊕◌"}"#,
        r#"{"code":"hypothesis-pattern-as-an-argument"}"#,
        r#"{"code":"item-in-a-pattern"}"#,
        r#"{"code":"level-parameter-already-in-scope","name":"ℓ"}"#,
        r#"{"code":"level-parameter-bound-again","name":"ℓ"}"#,
        r#"{"code":"list-of-a-tactic-in-square-brackets"}"#,
        r#"{"code":"mark-on-a-member-of-a-mutual-block","mark":{"form":"abbrev"}}"#,
        r#"{"code":"mark-on-a-member-of-a-mutual-block","mark":{"form":"unfoldable"}}"#,
        r#"{"code":"mark-on-a-mutual-block-of-data-types","word":{"form":"abbrev"}}"#,
        r#"{"code":"mark-on-a-mutual-block-of-data-types","word":{"form":"unfoldable"}}"#,
        r#"{"code":"mark-on-a-mutual-block-of-data-types","word":{"form":"unfoldable"}}"#,
        r#"{"code":"mark-on-a-mutual-block-of-data-types","word":{"form":"unfolding"}}"#,
        r#"{"code":"name-being-declared-in-a-pattern"}"#,
        r#"{"code":"name-part-cannot-be-bound","name":"«←»"}"#,
        r#"{"code":"name-part-cannot-be-bound","name":"⊕"}"#,
        r#"{"code":"name-part-is-a-name-too","name":"t","operator":"t◌","the_name_is_refused_here":true}"#,
        r#"{"code":"name-part-is-a-name-too","name":"⊕","operator":"◌⊕◌","the_name_is_refused_here":false}"#,
        r#"{"code":"named-like-a-parameter-of-an-enclosing-block","it_is":{"form":"field-of-a-record"},"name":"a"}"#,
        r#"{"code":"named-like-a-parameter-of-an-enclosing-block","it_is":{"form":"parameter-of-a-data-declaration"},"name":"a"}"#,
        r#"{"code":"named-like-a-parameter-of-an-enclosing-block","it_is":{"form":"parameter-of-a-record"},"name":"a"}"#,
        r#"{"code":"named-like-a-parameter-of-an-enclosing-block","it_is":{"form":"parameter-of-an-inner-block"},"name":"a"}"#,
        r#"{"code":"no-connective","name":"∨","hidden":true}"#,
        r#"{"code":"no-operator-for-a-do-block","operator":"◌>>=◌","wanted_by":{"form":"binding"}}"#,
        r#"{"code":"no-operator-for-a-do-block","operator":"◌>>=◌","wanted_by":{"form":"nested-action"}}"#,
        r#"{"code":"no-operator-for-a-do-block","operator":"◌>>◌","wanted_by":{"form":"sequence"}}"#,
        r#"{"code":"no-such-cofibration","name":"k"}"#,
        r#"{"code":"no-such-dimension","name":"k"}"#,
        r#"{"code":"not-a-level","name":"n"}"#,
        r#"{"code":"not-for-a-mutual-block","what":{"form":"module"}}"#,
        r#"{"code":"not-for-a-mutual-block","what":{"form":"mutual"}}"#,
        r#"{"code":"not-for-a-mutual-block","what":{"form":"open"}}"#,
        r#"{"code":"not-for-a-mutual-block","what":{"form":"record"}}"#,
        r#"{"code":"not-for-a-mutual-block","what":{"form":"ruleset"}}"#,
        r#"{"code":"not-in-scope","what":{"also":null,"guess":null,"name":"_]","option_of":null,"why":{"form":"glued-punctuation","part":"]","written":"_]"}}}"#,
        r#"{"code":"not-in-scope","what":{"also":null,"guess":null,"name":"A","option_of":null,"why":{"binder":"B","form":"a-label-before-as"}}}"#,
        r#"{"code":"not-in-scope","what":{"also":null,"guess":null,"name":"a","option_of":null,"why":{"form":"bound-by-the-signature","function":"t","remedy":{"bound":"a","form":"at-its-place-among-the-arguments","function":"t","written":"a"}}}}"#,
        r#"{"code":"not-in-scope","what":{"also":null,"guess":null,"name":"a","option_of":null,"why":{"form":"bound-by-the-signature","function":"t","remedy":{"bound":"a","form":"on-the-left","function":"t","written":"a"}}}}"#,
        r#"{"code":"not-in-scope","what":{"also":null,"guess":null,"name":"a","option_of":null,"why":{"form":"bound-by-the-signature","function":"t","remedy":{"form":"use-what-the-left-writes"}}}}"#,
        r#"{"code":"not-in-scope","what":{"also":null,"guess":null,"name":"A","option_of":null,"why":{"form":"nothing-more-is-known"}}}"#,
        r#"{"code":"not-in-scope","what":{"also":null,"guess":null,"name":"b","option_of":null,"why":{"form":"in-a-where-block","function":"b","in_a_pattern":false,"name_part":null,"whose":{"form":"of-a-function-of-its-mutual-block"}}}}"#,
        r#"{"code":"not-in-scope","what":{"also":null,"guess":null,"name":"c","option_of":null,"why":{"form":"in-its-own","name_part":null,"owner":"c","part":{"form":"type"}}}}"#,
        r#"{"code":"not-in-scope","what":{"also":null,"guess":null,"name":"D","option_of":null,"why":{"form":"in-its-own","name_part":null,"owner":"D","part":{"form":"header"}}}}"#,
        r#"{"code":"not-in-scope","what":{"also":null,"guess":null,"name":"depth","option_of":"search","why":{"form":"nothing-more-is-known"}}}"#,
        r#"{"code":"not-in-scope","what":{"also":null,"guess":null,"name":"depth","option_of":null,"why":{"form":"no-option-of-this-tactic","options":["steps"],"tactic":"grind"}}}"#,
        r#"{"code":"not-in-scope","what":{"also":null,"guess":null,"name":"fun","option_of":null,"why":{"form":"written-so-elsewhere","written":"fun"}}}"#,
        r#"{"code":"not-in-scope","what":{"also":null,"guess":null,"name":"later","option_of":null,"why":{"form":"declared-further-down","line":8}}}"#,
        r#"{"code":"not-in-scope","what":{"also":null,"guess":null,"name":"Lem","option_of":null,"why":{"add":{"line":"from Prim.Axiom use Lem","module":"Prim.Axiom","names":["Lem"]},"form":"the-axiom-module-has-it"}}}"#,
        r#"{"code":"not-in-scope","what":{"also":null,"guess":null,"name":"lemna","option_of":null,"why":{"form":"nothing-more-is-known"}}}"#,
        r#"{"code":"not-in-scope","what":{"also":null,"guess":null,"name":"n+n","option_of":null,"why":{"form":"read-as-one-name","part":"+","several":false,"write":"n + n"}}}"#,
        r#"{"code":"not-in-scope","what":{"also":null,"guess":null,"name":"qqqqqqqq","option_of":null,"why":{"form":"nothing-more-is-known"}}}"#,
        r#"{"code":"not-in-scope","what":{"also":null,"guess":null,"name":"R","option_of":null,"why":{"form":"in-its-own-fields","record":"R"}}}"#,
        r#"{"code":"not-in-scope","what":{"also":null,"guess":null,"name":"S","option_of":null,"why":{"form":"in-its-own","name_part":null,"owner":"S","part":{"form":"list"}}}}"#,
        r#"{"code":"not-in-scope","what":{"also":null,"guess":null,"name":"steps","option_of":null,"why":{"form":"nothing-more-is-known"}}}"#,
        r#"{"code":"not-in-scope","what":{"also":null,"guess":null,"name":"t","option_of":null,"why":{"form":"in-a-where-block","function":"t","in_a_pattern":false,"name_part":null,"whose":{"form":"its-own"}}}}"#,
        r#"{"code":"not-in-scope","what":{"also":null,"guess":null,"name":"t","option_of":null,"why":{"form":"in-its-own","name_part":null,"owner":"t","part":{"form":"signature"}}}}"#,
        r#"{"code":"not-in-scope","what":{"also":null,"guess":null,"name":"«0»","option_of":null,"why":{"binder":"B","form":"a-label-before-as"}}}"#,
        r#"{"code":"not-in-scope","what":{"also":null,"guess":null,"name":"‹out","option_of":null,"why":{"form":"mark-of-what-is-out-of-reach"}}}"#,
        r#"{"code":"not-in-scope","what":{"also":null,"guess":null,"name":"‹private","option_of":null,"why":{"form":"mark-of-a-private-item"}}}"#,
        r#"{"code":"not-in-scope","what":{"also":null,"guess":null,"name":"⊕","option_of":null,"why":{"form":"in-a-where-block","function":"◌⊕◌","in_a_pattern":false,"name_part":"⊕","whose":{"form":"its-own"}}}}"#,
        r#"{"code":"not-in-scope","what":{"also":null,"guess":null,"name":"⊕","option_of":null,"why":{"form":"in-its-own","name_part":"⊕","owner":"◌⊕◌","part":{"form":"signature"}}}}"#,
        r#"{"code":"not-in-scope","what":{"also":null,"guess":null,"name":"⟨i⟩","option_of":null,"why":{"dimension":"i","form":"the-core-texts-abstraction","next":"j"}}}"#,
        r#"{"code":"not-in-scope","what":{"also":null,"guess":{"add":null,"form":"did-you-mean","marks":null,"name":"lemma"},"name":"lemna","option_of":null,"why":{"form":"nothing-more-is-known"}}}"#,
        r#"{"code":"not-in-scope","what":{"also":null,"guess":{"add":null,"form":"did-you-mean","marks":null,"name":"step"},"name":"steps","option_of":null,"why":{"form":"nothing-more-is-known"}}}"#,
        r#"{"code":"not-in-scope","what":{"also":null,"guess":{"add":null,"form":"did-you-mean","marks":{"form":"that-name"},"name":"pick◌k"},"name":"pick_k","option_of":null,"why":{"form":"nothing-more-is-known"}}}"#,
        r#"{"code":"not-in-scope","what":{"also":null,"guess":{"add":null,"form":"did-you-mean","marks":{"form":"this-name"},"name":"max_len"},"name":"max◌len","option_of":null,"why":{"form":"nothing-more-is-known"}}}"#,
        r#"{"code":"not-in-scope","what":{"also":null,"guess":{"bound":"n","form":"hidden","nearer":"n"},"name":"n'","option_of":null,"why":{"form":"nothing-more-is-known"}}}"#,
        r#"{"code":"not-in-scope","what":{"also":null,"guess":{"bound":"two","form":"from-a-goal","function":"t","remedy":{"bound":"two","form":"on-the-left","function":"t","written":"two'"}},"name":"two'","option_of":null,"why":{"form":"nothing-more-is-known"}}}"#,
        r#"{"code":"not-in-scope","what":{"also":null,"guess":{"bound":"two","form":"passed-over","function":"t","written":"two'"},"name":"two'","option_of":null,"why":{"form":"nothing-more-is-known"}}}"#,
        r#"{"code":"not-in-scope","what":{"also":{"form":"a-constructor","name":"zero","write":["ℕ.zero"]},"guess":null,"name":"zero","option_of":null,"why":{"form":"in-a-where-block","function":"zero","in_a_pattern":true,"name_part":null,"whose":{"form":"its-own"}}}}"#,
        r#"{"code":"not-in-scope","what":{"also":{"form":"another-of-the-file","name":"T"},"guess":null,"name":"T","option_of":null,"why":{"form":"in-its-own","name_part":null,"owner":"T","part":{"form":"signature"}}}}"#,
        r#"{"code":"not-in-scope","what":{"also":{"form":"brought","name":"tt","write":["Prim.tt"]},"guess":null,"name":"tt","option_of":null,"why":{"form":"opened-further-down","line":12}}}"#,
        r#"{"code":"not-in-scope","what":{"also":{"form":"brought","name":"Unit","write":["Prim.Unit"]},"guess":null,"name":"Unit","option_of":null,"why":{"form":"in-its-own-fields","record":"Unit"}}}"#,
        r#"{"code":"number-of-an-option-too-large","most":18446744073709551615,"option":"depth"}"#,
        r#"{"code":"opened-name-is-a-variable","name":"f"}"#,
        r#"{"code":"opened-twice","name":"f"}"#,
        r#"{"code":"option-of-a-tactic-twice","option":"depth","tactic":"package.Prim.search"}"#,
        r#"{"code":"option-of-a-tactic-twice","option":"depth","tactic":"search"}"#,
        r#"{"code":"option-or-argument","option":"steps","tactic":"cc"}"#,
        r#"{"code":"option-or-argument","option":"steps","tactic":"rw"}"#,
        r#"{"code":"public-ruleset-with-a-private-member","member":"lem = scratch.T.lem","set":"S","to_mark":{"form":"the-member"}}"#,
        r#"{"code":"public-ruleset-with-a-private-member","member":"zero = scratch.T.zero","set":"S","to_mark":{"form":"its-data-type"}}"#,
        r#"{"code":"redeclares-a-parameter-of-the-module","name":"m"}"#,
        r#"{"code":"section-as-a-pattern"}"#,
        r#"{"code":"unfoldable-on-an-abbreviated-block"}"#,
        r#"{"code":"unfoldable-on-an-abbreviation-with-no-line","name":"t"}"#,
        r#"{"code":"unfolding-line-of-a-member-of-a-mutual-block"}"#,
        r#"{"code":"unfolding-line-of-a-member-of-a-mutual-block"}"#,
        r#"{"code":"unfolding-line-out-of-place"}"#,
        r#"{"code":"unfolding-of-itself","name":"a","one_of_several":false}"#,
        r#"{"code":"unfolding-of-itself","name":"a","one_of_several":true}"#,
        r#"{"code":"unfolding-of-itself","name":"t","one_of_several":false}"#,
        r#"{"code":"where-function-declares-levels","function":"go"}"#,
        r#"{"code":"where-function-named-like-a-member-of-the-group","function":"b"}"#,
        r#"{"code":"where-function-named-like-a-variable","function":"m","of_a_module":true}"#,
        r#"{"code":"where-function-named-like-a-variable","function":"n","of_a_module":false}"#,
        r#"{"code":"where-function-named-like-the-function-above","function":"t"}"#,
        refused,
        rest,
        rest,
        said.ends_with("module `«package».Own.K` has no `hk` that can be named from here: it is private to `«package».Own.K` and the modules below it; to be named from here it wants `pub` where `«package».Own.K` declares it or brings it in"),
        Since::Whole,
        stood_in,
        stopped.chain(refused).collect::<Vec<_>>().join("\n")
        super::matter_term::short(e, entry)
        taken_by,
        told(
        told(
        told(&with_a_child, "M", "mod «in»\nmod «in»\n"),
        told(&with_a_child, "M", "use L.A as «in»\n"),
        told(&within, "package.X", "from «package».A use *\n"),
        wanted(
        wanted(
        why.starts_with(
        words,
        words,
        words,
        words,
        words,
        words,
        words,
        words,
        words,
        words,
        words,
        words,
        words,
        words,
        words,
        words,
        words,
        words,
        words,
        words,
        words,
        words,
        write,
        written,
        wrong.extend(
        |matter: &str| -> serde_json::Value { serde_json::from_str(matter).expect("JSON") };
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
        } = &finding
        } = &finding
        } = &finding
        } = &finding
        } = &finding
        } = &finding
        } = &finding
        } = &finding
        } = &hint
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
    #[derive(Debug)]
    #[derive(Debug)]
    &'l str,
    &'l str,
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
    (item.whole(), item.module(), item.spelled())
    (module(&line.module), item(&line.under).2)
    (module.0.whole(), module.0.spelled())
    (Option<&'l str>, &'l str),
    (Option<&'l str>, &'l str),
    (Option<&'l str>, Option<&'l str>, &'l str),
    )
    )
    )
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
    );
    );
    );
    );
    );
    );
    );
    );
    );
    )];
    )];
    )];
    )];
    .enumerate()
    .enumerate()
    .into_iter()
    .into_iter()
    // (`by_a_glob`, which takes a project's files: `super::modules::no_use_path_begins_with_a_name_that_only_a_glob_brings`)
    // (`host`: the host's text, a `use` tree or nothing, then a semicolon, then the term)
    // (a constructor, and an operator, of a module that a `use` line names and no line brings in; a path behind `package.` that finds no module)
    // (a library called `package`: its modules' names in what is said of a `use` line and of a path)
    // (A module's name that wants an escape is stated with it: a text reads `package.Own` as the root `package` and then `Own`, another module.)
    // (a name that is all a native extension's module's path: the walk passes `Prim.Native`, of which there is no table)
    // (a name that two modules bring: `package.X` passes on one `shut` and declares another; it is refused for that, and its table keeps both)
    // (after `unfolding`: no guess is made there)
    // (from a module of that library: a glob over a module that does not stand below it)
    // (in a pattern nothing is called; and the file has a constructor of that spelling)
    // (not where the call still needs its list, nor beside a near name in scope)
    // (one function in the block: the line belongs to one definition)
    // (So does the one sentence with this ending that is still words alone, a glob's.)
    // (the axioms' module is named by its path in every file, whatever a line brings it in as)
    // (the clause that a glob puts before a finding spells the module as the finding does)
    // (the control)
    // (the name is looked at before the child's file is: there is none here)
    // (the name under which the module is brought in may be its own)
    // (two globs that bring two modules under one name)
    // (Where a module has the type's name, and has such a definition, the way to that one follows as advice, which is still words: the message says more than its matter.)
    // (with the child's file there: the line twice; a module brought under the child's name)
    // a definition that is not marked, from outside and from below
    // a leaf's member; `R.f` in a term
    // a module alone, asked for in a list
    // a module alone, reached through a row
    // a module by its own path; a row that denotes a module, behind `package.`, with `pub` and a new name; a row that passes a module on under another name, which is the name that the line
    // a module that the file may not name; a path that leads nowhere; a module that is not passed on; syntax of a module that has no plug-in
    // a module, beside a definition of its spelling
    // a name that nothing binds: a row for each form of `Unbound` and of `Guess` that a text by itself can reach
    // A path through a name of the file's own scope, in a file that covers the library's name: the line begins at the library, and is spelled for the file. (The sentence goes on, in
    // a row that denotes a module, which the file sees since it stands below
    // a star in marks
    // a whole path that a module bars; one by which no module is found
    // an item
    // an item of a module; a member of an item, which goes into the list with its item, so that a module stands before it; behind `package.`, with marks and a new name
    // an opener of another language; and nothing more
    // and the module has a name already
    // at a leaf
    // behind `package.`; below a module that a line brings; the same on an `unfolding` line
    // below `Prim`, the module of a native extension that is known and off: the one road through `Scoper::barred_below` that is known
    // by a child that a `mod` line declares
    // by another module
    // by what an earlier line brought
    // gives it
    // it is private
    // no definition: a type; two constructors of one spelling, which have no one whole name; a field, which is a member
    // no line brings the module in under a name; one does
    // nothing is known of it
    // of one type
    // of two types, with two fixities
    // the last name of a module that a line names: by its whole path; by the name under which it is brought in; by a line to add
    // the last part of an operator
    // the same row asked for in a list, where the table has no item of that spelling: told first of what the line with no list would be refused for
    // Where the text uses the syntax, the lexer refuses first, and the error and its finding are the parser's: the refusal in it makes no message by itself.
    // words, with what `Q` stands for.)
    /// An extension that binds nothing, and ships a module.
    /// An extension that binds nothing, and ships a module.
    [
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
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    antt_terms::with_large_stack(move |stack| {
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(!e.reclassed(), "{entry}");
    assert!(!item.is_out_of_reach());
    assert!(!module.0.is_out_of_reach());
    assert!(c.globals.lookup("L.A.f").is_none() && c.globals.lookup_data("L.N").is_none());
    assert!(c.globals.lookup_data("L.A.N").is_some());
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    assert!(e.message.advice().is_some(), "{}", e.words());
    assert!(e.message.finding().starts_with(says), "{}", e.words());
    assert!(words.starts_with("`two` is private to `L.Mid`"), "{words}");
    assert!(wrong.is_empty(), "\n{}", wrong.join("\n"));
    assert!(wrong.is_empty(), "\n{}", wrong.join("\n"));
    assert!(wrong.is_empty(), "\n{}", wrong.join("\n"));
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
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
    assert_eq!(&*at, "λy.y");
    assert_eq!((&*at, code), ("AA", "unfoldable-use-of-a-module"));
    assert_eq!((&*at, code), ("helper", "import-under-the-name-of-a-child"));
    assert_eq!((&*at, code), ("helper", "pub-use-of-what-is-private"));
    assert_eq!((&*at, code), ("L.Top.MM.AA", "unfoldable-use-of-a-module"));
    assert_eq!((&*at, code), ("nope", "module-has-no-such-name"));
    assert_eq!((&*at, code), ("z.more", "use-path-through-a-constructor"));
    assert_eq!((&*at, item(path)), ("L.Nope.t", (None, None, "L.Nope")));
    assert_eq!((&line.renamed, &line.module_as), (&None, &None));
    assert_eq!((&was.assoc, was.level, is), (&Assoc::Left, 6, &None));
    assert_eq!((hint, glob), (&None, &None));
    assert_eq!((item(local), *given), ((None, None, "helper"), false));
    assert_eq!((module(m), glob), ((Some("L.A"), "L.A"), &None));
    assert_eq!(*add, crate::message::Import::of("Prim.Axiom", "Lem"));
    assert_eq!(*m, None);
    assert_eq!(at, "L.Mid.two");
    assert_eq!(at, "two");
    assert_eq!(brought(line), ((Some("L.A"), "L.A"), "Y"));
    assert_eq!(brought(line), ((Some("L.two"), "L.two"), "X"));
    assert_eq!(code, "imports-clash");
    assert_eq!(code, "unfoldable-use-of-what-does-not-unfold-here");
    assert_eq!(code, "unfoldable-use-of-what-unfolds-only-below");
    assert_eq!(e.message.finding(), refused.words());
    assert_eq!(e.message.since(), Since::SaysMore);
    assert_eq!(e.message.since(), Since::SaysMore, "{}", e.words());
    assert_eq!(hint, hint_of(PrimHint::AxiomIsNotOpen { add }));
    assert_eq!(hint, PrimHint::NoSuchExtension);
    assert_eq!(hint, PrimHint::NoSuchExtension);
    assert_eq!(hint, PrimHint::PrimIsThePrelude);
    assert_eq!(item(&leaf.path).0, None);
    assert_eq!(item(already_as), (None, None, "X"));
    assert_eq!(item(data_type), (Some("L.A.N"), Some("L.A"), "N"));
    assert_eq!(item(local), (None, None, "shut-two"));
    assert_eq!(item(member), (None, None, "more"));
    assert_eq!(item(name), (None, None, "helper"));
    assert_eq!(item(name), (None, None, "N"));
    assert_eq!(item(name), (None, None, "N"));
    assert_eq!(item(written), (None, None, "Mid.AA.helper"));
    assert_eq!(line(write), ("up".into(), ("L.Q", "L.Q"), "two", None));
    assert_eq!(m.as_ref().map(module), Some((Some("L.two"), "two")));
    assert_eq!(m.as_ref().map(module), Some((Some("L.two"), "two")));
    assert_eq!(matter.kind(), e.kind, "{entry}");
    assert_eq!(module(holds), (Some("L.A"), "L.A"));
    assert_eq!(module(m), (Some("L.A"), "AA"));
    assert_eq!(module(m), (Some("L.A"), "AA"));
    assert_eq!(module(m), (Some("L.A"), "L.A"));
    assert_eq!(module(m), (Some("L.two"), "two"));
    assert_eq!(module(private_to), (Some("package.Own"), "«package».Own"));
    assert_eq!(module(stood_in), (Some("L.A"), "L.Mid.AA"));
    assert_eq!(module.0.module(), None);
    assert_eq!(rest, "write `N.P`");
    assert_eq!(says, words);
    assert_eq!(says, words);
    assert_eq!(spelled(None), says("`use` line"));
    assert_eq!(spelled(Some("`ghost use` item")), says("`ghost use` item"));
    assert_eq!(whole_of("N"), "L.A.N");
    Assoc, Came, Finding, Hint, Leaf, ModuleBrought, NoItem, PrimHint, ToBring, ToBringTheModule,
    const CODE: &str = "already-a-name-of-this-module";
    const DECLARES: &str = "A : Type 1\nA = Type 0\n";
    const HEAD: &str = "use L.Low\nfrom L.Low use N\n\nrecord R : Type 0 where\n  f : N\n\n";
    const ONE: &str = "and a module has one thing under one name; rename this declaration";
    const OWN: &str = "pub data L : Type 0 where\n  mk : L\n\n";
    const PRE: &str = "use L.A\n\ndata ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nrecord R : Type 0 where\n  a : ℕ\n\ninfixl 1 ◌>>=◌\n◌>>=◌ : ℕ → (ℕ → ℕ) → ℕ\nm >>= f = f m\n\nf : ℕ → ℕ\nf n = n\n\n";
    const PRE: &str = "use L.X\nuse L.A as Q\n\ndata ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nrecord R : Type 0 where\n  a : ℕ\n\nf : ℕ → ℕ\nf n = g n\n  where\n  g : ℕ → ℕ\n  g k = k\n\n";
    else {
    else {
    else {
    else {
    else {
    else {
    else {
    else {
    else {
    else {
    else {
    entry: &'l str,
    entry: &str,
    files: &[(&str, &str)],
    for (entry, at, by, said) in [
    for (entry, at, name, bars, why) in [
    for (entry, at, path, table, written, says) in [
    for (entry, at, stated) in [
    for (entry, by, said) in [
    for (entry, matter) in [
    for (entry, path, flags, stood, name, written, says) in [
    for (entry, said) in [
    for (entry, says) in [
    for (entry, says) in [
    for (entry, says) in [
    for (entry, word) in [
    for (files, entry, at, by, said) in [
    for (header, covers, plain, behind_package) in [
    for (k, (text, matter)) in DECLARATIONS_AND_PATTERNS.iter().enumerate() {
    for (k, (text, matter, said)) in [
    for (k, (text, matter, said)) in [
    for (line, stood, head, member_is, why_is, says) in [
    for (listed, whole) in [
    for (module, entry, said) in [
    for (name, entry, at, written, why) in [
    for (rest, name, word, (kind, owner, whole), it_is, said) in [
    for (rest, word, said) in [
    for (term, ends) in [
    for (text, said) in [
    for (tree, under) in [
    for (written, name, whole) in [
    for (written, whole) in [("shut-two", "L.A.shut-two"), ("R.f", "L.A.R.f")] {
    for header in ["", "use Prim.Axiom as Ax\n\n"] {
    for module in ["L.A", "L.B"] {
    for more in ["", "\ny : Type 0\ny = L.A.N\n"] {
    for value in ["nope", "A.nope", "lib.Nope.v", "A.R.none"] {
    impl antt_terms::native::NativeExtension for Lends {
    impl antt_terms::native::NativeExtension for Lends {
    leaf: &'l Leaf,
    let (_, _, _, finding) = found(&files, "M", "unfoldable from L use List\n");
    let (_, _, words, finding) = found(&escaped, "M", entry);
    let (_, _, words, finding) = found(&files, "M", "from Ops use ◌+◌, ◌*◌ as ◌+◌\n");
    let (_, _, words, finding) = found(&lib(), "M", "from L.A use helper\n");
    let (_, _, words, finding) = found(&lib(), "M", "from L.A use «*»\n");
    let (_, code, words, finding) = found(&lib(), "L.A.Sub", entry);
    let (_, code, words, finding) = found(&lib(), "M", entry);
    let (_, code, words, finding) = found(&lib(), "M", entry);
    let (at, _, further) = drawn("x : Type 1\nx = L.Hid.Deep.t\n");
    let (at, _, further) = drawn("x : Type 1\nx = L.Nope.t\n");
    let (at, _, says, finding) = found(&files, "L.Mid.Sub", entry);
    let (at, _, words, finding) = found(&files, "L.Mid.Sub", entry);
    let (at, code, says, finding) = found(&lib(), "M", entry);
    let (at, code, words, finding) = found(&files, "M", entry);
    let (at, code, words, finding) = found(&lib(), "L.A.Sub", entry);
    let (at, code, words, finding) = found(&lib(), "M", entry);
    let (at, code, words, finding) = found(&lib(), "M", entry);
    let (at, code, words, finding) = found(&lib(), "M", entry);
    let (at, code, words, finding) = found(&lib(), "M", entry);
    let (at, code, words, finding) = found(&lib(), "M", entry);
    let (at, code, words, finding) = found(&lib(), "M", entry);
    let (at, code, words, finding) = found(&lib(), "M", entry);
    let (at, code, words, finding) = found(&lib(), "M", entry);
    let (at, rest, further) = drawn("x : Type 0 → Type 0\nx = λy.y\n");
    let (at, rest, further) = drawn("x : Type 1\nx = nothing.t\n");
    let (entry, name) = (entry.to_string(), name.to_string());
    let (hint, words) = of_prim(";Prim.Axiom.Lem".into());
    let (hint, words) = of_prim("from Prim use Lem\n");
    let (hint, words) = of_prim("from Prim use Native\n");
    let (hint, words) = of_prim("from Prim use nope\n");
    let (hint, words) = of_prim("x : Type 0\nx = Prim.Native.Nat\n");
    let (rest, whole, write) =
    let (rest, whole, write) = ends_so("from Prim.Axiom use Ac\nx : Type 1\nx = Axiom.Lem {0}\n");
    let (rest, whole, write) = ends_so("use L.B.Nat as N\nx : N.Q\nx = Nat.b2\n");
    let (rest, write) = drawn(&format!(
    let (rest, write) = drawn(&format!(
    let [name] = &line.names[..] else {
    let add = crate::message::Import::module("Prim.Axiom");
    let c = antt_terms::with_large_stack(move |stack| {
    let c = antt_terms::with_large_stack(move |stack| {
    let c = run_as(
    let c = run_as(
    let c = run_as(&deeper, "M", "from «package».Own.K.hk use *\n");
    let c = run_as(&files, "M", entry);
    let c = run_as(&lib(), "M", "from L.A use R.g\n");
    let c = run_as(&lib(), "M", "use L.A\n");
    let c = run_as(&lib(), "M", entry);
    let c = run_as(&shared, "c.App", entry);
    let c = run_as(files, name, entry);
    let cons = [
    let crate::matter::parse::Finding::NoPlugInForAnImportedSyntax { refused, .. } = &**finding
    let deeper = [
    let drawn = |entry: &str| {
    let drawn = |entry: &str| {
    let e = (c.decls.iter().find_map(|d| d.errors.first())).expect("refused");
    let e = (c.decls.iter().find_map(|d| d.errors.first())).expect("refused");
    let e = (c.stopped.as_ref())
    let e = c.stopped.as_ref().expect(entry);
    let e = c.stopped.as_ref().expect(entry);
    let ends_so = |entry: &str| {
    let entry = "from c.W use W\n\nx : Type 1\nunfolding W.diag\nx = Type 0\n";
    let entry = "from L.A use shut-two\nfrom L.A use open-two as shut-two\n";
    let entry = "from L.A use syntax ⟦◌⟧\n\nt : Type 0\nt = ⟦ x ⟧\n";
    let entry = "from L.A use z.more\n";
    let entry = "from L.Mid.AA use nope\n";
    let entry = "mod helper\nfrom L.A use shut-two as helper\n";
    let entry = "mod Image\nfrom c.Set.Basic use *\n\nno : D\nno = Image\n";
    let entry = "mod Image\nopen Image use i\n";
    let entry = "pub from L.A use helper as h\n";
    let entry = "pub from L.Mid use two\n";
    let entry = "pub use L.Mid.two\n";
    let entry = "t : Type 0\nt = Lent\n";
    let entry = "t : Type 0\nt = Prim.Native.Lends.Lent\n";
    let entry = "unfoldable from L.A use shut-two\n";
    let entry = "unfoldable from L.Mid use AA\n";
    let entry = "unfoldable pub use L.Q.two\n";
    let entry = "unfoldable use L.Top.MM.AA\n";
    let entry = "use L.A as Q\nfrom L.A use N.z as t, s as t\n";
    let entry = "use L.A as X\nuse L.A as Y\n";
    let entry = "use L.A as X\nuse L.two as X\n";
    let entry = "use L.Mid\n\nx : Type 0\nx = Mid.AA.helper\n";
    let entry = "use package.L.A as Q\nfrom Q use Sub\n\nL : Type 1\nL = Type 0\n";
    let entry = "use «package».Own\n\nu : Type 1\nunfolding Own.ph\nu = Type 0\n";
    let Err(why) = NoModules.read("package.K") else {
    let escaped = [
    let files = [
    let files = [
    let files = [
    let files = [
    let files = [
    let files = [
    let files = [
    let files = [
    let files = [
    let files = [
    let files = [
    let files = [
    let files = [
    let files = [
    let files = [
    let files = [
    let files = [(
    let files = [(
    let files = [(
    let files = [("L", "pub mod A\n"), ("L.A", A), ("M.helper", "")];
    let Finding::EndsAtAModule {
    let Finding::ImportsClash { clash, .. } = &finding else {
    let Finding::ImportsClash { leaf: l, clash } = &finding else {
    let Finding::ModuleBarsAPath { name, bars } = &**finding else {
    let Finding::ModuleHasAnotherName { line, already_as } = &finding else {
    let Finding::ModulesNameNamesAnother { line, holds, write } = &finding else {
    let Finding::NamedToUnfoldIsPrivate { private_to, .. } = &finding else {
    let Finding::NoSuchName {
    let Finding::NoSuchName { hint, glob, .. } = &finding else {
    let Finding::NoSuchName { hint, glob, .. } = &finding else {
    let Finding::NoSuchNameBehindAModule {
    let Finding::PrivateIsNotPassedOn {
    let Finding::PrivateIsNotPassedOn {
    let Finding::PrivateIsNotPassedOn {
    let Finding::ThroughAConstructor { leaf: l, member } = &finding else {
    let Finding::UnderAChildsName {
    let Finding::UnderATakenName {
    let Finding::UnfoldableModule { leaf: l, module: m } = &finding else {
    let Finding::UnfoldableModule { leaf: l, module: m } = &finding else {
    let Finding::UnfoldableModuleBesideAnItem {
    let Finding::UnfoldableNoDefinition { leaf } = &finding else {
    let Finding::UnfoldableNotFromHere { leaf: l } = &finding else {
    let Finding::UnfoldableOnlyBelow { leaf: l } = &finding else {
    let first = |c: &Checked, entry: &str| {
    let flags = [
    let Further::MayBeAWholePath { path } = &further else {
    let Further::MayBeAWholePath { path } = &further else {
    let has_no = "module `F.T` has no `nope` that can be named from here";
    let hint_of = |hint| Hint::OfPrim { hint };
    let l = leaf(l, entry);
    let l = leaf(l, entry);
    let l = leaf(l, entry);
    let l = leaf(l, entry);
    let l = leaf(l, entry);
    let l = leaf(l, entry);
    let lower = [
    let lower = [
    let map: Map<String, String> = (files.iter())
    let marks = [(line.unfoldable, 'u'), (line.public, 'p')];
    let message = &c.stopped.as_ref().expect("refused").message;
    let mut wrong = Vec::new();
    let mut wrong = Vec::new();
    let mut wrong = Vec::new();
    let mut wrong = Vec::new();
    let Nested::InsideAnotherType {
    let no_item = "is no item that a `use` line can bring in";
    let of_prim = |entry: &str| {
    let of_prim = |entry: &str| {
    let of_prim = |host: String| {
    let ops = "⟨◌⟩ : Type 0 → Type 0\n⟨ a ⟩ = a\n\n◌on◌ton : Type 0 → Type 0 → Type 0\n◌on◌ton a b = a\n\n◌Nat : Type 0 → Type 0\n◌Nat a = a\n\n";
    let package = [
    let PastWhatHidesIt::AddALine { add } = &write else {
    let PastWhatHidesIt::ByTheNameOfTheModule { name } = &write else {
    let PrimHint::BelongsToTheAxiomModule { name, add } = &hint else {
    let record =
    let remove = |word: &str| format!("remove it, and the `{word}` too if it names nothing else");
    let said = c.stopped.as_ref().expect("stopped").words().into_owned();
    let says = "`L.A.Sub` is a module, and a name in a list is an item: a module is brought by a line of its own. Write `use package.L.A.Sub`; or, for an item of that name in the module, `from package.L.A.Sub use Sub`. Here `Q` stands for";
    let says = |line: &str| {
    let shared = [(
    let Some(Hint::PrivateTo { module: m }) = hint.as_deref() else {
    let Some(Hint::PrivateTo { module: m }) = hint.as_deref() else {
    let Some(matter @ Matter::Parse(finding)) = e.message.matter() else {
    let Some(matter @ Matter::Scope(finding)) = e.message.matter() else {
    let Some(Matter::NestedRecursion(nested)) = t.errors[0].message.matter() else {
    let Some(Matter::Scope(finding)) = e.message.matter() else {
    let Some(Matter::Scope(finding)) = e.message.matter() else {
    let Some(Matter::Scope(finding)) = e.message.matter() else {
    let spelled = |line: Option<&'static str>| {
    let t = (c.decls.iter()).find(|d| d.name == "T").expect("declared");
    let term = |header: &str, term: &str| format!("{header}\n\nx : Type 0\nx = {term}\n");
    let ThroughTheModule::AddALine { add } = &write else {
    let ThroughTheModule::BroughtInAs { name } = &write else {
    let told = |files: &[(&str, &str)], module: &str, entry: &str| {
    let twice = [
    let two = [
    let wanted =
    let was = was.as_ref().expect("declared");
    let whole_of = |written: &str| {
    let WholePath::AModuleBarsIt { bars } = &**path else {
    let WholePath::OfNoModule { path } = &**path else {
    let WhyTheyClash::Fixities { was, is } = &clash.why else {
    let WhyTheyClash::OneType { data_type } = &clash.why else {
    let with_a_child = [lower[0], lower[1], ("M.A", "")];
    let with_a_child = [lower[0], lower[1], ("M.in", "")];
    let within = [
    name: &str,
    Option<&'l str>,
    static ALL: [antt_terms::native::ExtensionRef; 1] = [&LENDS];
    static ALL: [antt_terms::native::ExtensionRef; 1] = [&LENDS];
    static LENDS: Lends = Lends;
    static LENDS: Lends = Lends;
    String,
    struct Lends;
    struct Lends;
    use crate::matter::nested_recursion::{Around, Finding as Nested};
    use crate::matter::scope::PastWhatHidesIt;
    use crate::matter::scope::UnfoldWord;
    use crate::matter::scope::{FurtherOfADottedName as Further, ThroughTheModule, WholePath};
    use crate::matter::scope::{MadeARow as By, WantedFor as For};
    use crate::matter::scope::{OwnerKind, UnfoldWord, WrittenLikeAMember as Is};
    use crate::message::{Notion, Part, antt_syntax};
    use crate::session::entry::{Entry, GuestScope, ImportLine};
    use crate::session::entry::{Entry, GuestScope, ImportLine};
    use crate::session::{Modules as _, NoModules};
    use crate::span::Span;
    use crate::span::Span;
    use super::matter_term::{NUMBERS, check, short};
    WhyTheyClash,
    {
    {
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
    } = &**finding
    } = &**nested
    } = &finding
    } = &finding
    } = &finding
    } = &finding
    } = &finding
    } = &finding
    } = &finding
    } = &finding
    })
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
#[expect(clippy::type_complexity, reason = "a row of a table in a test")]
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
#[track_caller]
#[track_caller]
) -> (
) -> (String, &'static str, String, Finding) {
) {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! binder or term. EVERY FIELD OF EACH VARIANT IS ASSERTED: nothing else reads those that no word prints. (Those of a plug-in's syntax: `super::plugin`. That of a `use` line that is given as data: `super::attack_priv`.)
//! The scope checker's findings as data (`crate::matter::scope`): what a Rust caller gets of a refused leaf of a `use` line, and, in the table at the end, of a refused declaration, pattern,
/// (module, under)
/// (whole, module, spelled)
/// (whole, spelled)
/// `d`ata, and else is written.
/// `F` passes on a type and the module of its name from below a private `mod` line. A refusal names that module by the path that led to it, which the file can write.
/// `super::scope`, `super::entry`, `super::attack_priv` hold their words.)
/// A `use` line that a refusal says to write is spelled once the whole text has been read: behind `package.` where the text's own scope covers the line's first name.
/// A dotted name before whose last dot nothing that has members is in scope: the three pieces of the author's text, and what else is known. (The forms that only a host's term draws:
/// A dotted name that begins with a module's whole path, behind a data type of the file's own that is spelled like the library.
/// A dotted name whose way a module bars, in a term and after `unfolding`: the finding holds the name, the module by its whole name, and the reason.
/// A leaf's fields in the order in which they are declared, the flags as letters: `p`ublic, `u`nfoldable, `s`yntax; it is to bring a module (`b`, as a bare path does) or an `i`tem; it came as
/// A line that is refused for its module: the finding holds the refusal, which says all of it.
/// A module's name stands in a sentence as a text writes it: a child called `in` is `«in»`, and a library called `package` is `«package»`, or the reader who
/// A name that a text must escape is stated with its escape, so that what a message shows can be written.
/// A name that is a row of the module's table already, wanted a second time: by a declaration, by a `mod` line, by a `use` line for the module that it brings. Each with every maker
/// A name that nothing binds, where what antt knows of it takes a child module or a native extension to reach.
/// A projection from a name that nothing binds is told what the name alone would be told.
/// A whole name is the one by which the kernel holds the item: a definition, a field's projection function, a data type.
/// brings it under. So too where the table has an item and a module's row of the item's spelling: the item's members come first.
/// Check `entry` as the module `name` beside the modules `files`.
/// converted.
/// copies the name gets a parse error. A file's name stays as the folder has it.
/// elaborator makes the second finding too, of a projection, and does not know the module: `super::visibility`.)
/// error that has the row's code, EVERY FIELD, as the report writes it ([`super::matter_term::short`]).
/// matter of the first error, every field ([`super::matter_term::short`]).
/// numbered field that a leaf brings under no name. Every field, and the sentence whole.
/// Of a line that brings one name: (marks as letters, the module and the path by which the line names it, the name, its new name).
/// of a row that can be set against it: every field, and the sentence whole. (`with_a_child`: the library has a module `M.A`, whether or not a `mod` line declares it.)
/// opened with. With that module among them the item has its name.
/// The line that [`a_path_with_no_braces_names_a_module`] says to write for a member is admitted, and brings the member under the spelling that the line with the item before the list
/// The line that the finding holds is spelled with the sentence's. Each row: a text that is refused; a declaration more, which covers the first name of the line to
/// The one case in which an item that a row denotes has no whole name: the line came with a host's term, and the module that declares the item is not among the lines that the host's entry was
/// The resolver for a text with no project file states the module that it cannot find as a text must write it.
/// The scope checker's makers and the elaborator's give one item one whole name.
/// The two forms of the hint on `Prim` that only a host's term meets: there a path leads into `Prim.Axiom` only if a line names that module.
/// The value of an `open` line is a term, and is refused as a term is.
/// What an `open` line and an `unfolding` line are refused for that takes a module's name, or another module, to reach. Each row: the text of the module `L.Main`, beside `L.A`, `L.Ops` and `L.X`; the
/// What another module keeps to itself: a definition that is named after `unfolding` or `unfold … in`, and a record's field, by the three roads on which the scope checker meets one. (The
/// What is named after `unfolding` or `unfold` and has no body to open: a name that is written like a member, in its four kinds, and what a module has that is no definition. And a
/// What is refused of a pattern's form, and of a nested action's place: the matter, every field, and the whole message.
/// What stands behind the first names of a dotted name and is no member, and three more refusals. Of the last declaration that is refused: the matter, every field, and the whole message as the program said it before these places were
/// What stopped `entry`, or else the first error of its first declaration that has one: the text at the error's place, its code, its words, and the finding.
/// What the scope checker refuses of a declaration, a pattern, a level, a dimension or a fixity line. Each row: a text, which stands after the natural numbers; the matter of the first
/// Where a refusal names "a `use` line" in passing, a host whose text calls such a line otherwise spells those words its own way.
/// With and without a declaration more that has the module before the last name fetched: the same finding.
/// write; that line without the declaration, and with it.
];
const A: &str = "pub data N : Type 0 where\n  z : N\n  s : N → N\n\npub data M : Type 0 where\n  z : M\n\npub data W : Type 0 where\n  below : W\n\npub record R : Type 0 where\n  pub f : N\n\nhelper : N\nhelper = z\n\nunfoldable pub open-two : N\nopen-two = s (s z)\n\npub shut-two : N\nshut-two = s (s z)\n";
const DECLARATIONS_AND_PATTERNS: &[(&str, &str)] = &[
fn a_declaration_that_hides_a_library() {
fn a_dotted_name_of_a_term_that_leads_into_a_module_which_has_no_such_name() {
fn a_dotted_name_that_is_all_a_modules_path() {
fn a_host_spells_the_words_for_a_use_line_its_own_way() {
fn a_hosts_term_is_told_how_to_name_the_axioms_module() {
fn a_line_to_write_is_spelled_in_the_data_as_in_the_words() {
fn a_member_in_braces_with_its_item_is_brought_as_behind_its_item() {
fn a_module_behind_a_private_mod_line_is_named_by_the_path_that_led_to_it() {
fn a_module_that_bars_a_path() {
fn a_modules_name_is_stated_as_a_text_writes_it() {
fn a_name_in_braces_is_an_item() {
fn a_name_that_a_child_module_covers_or_a_native_extension_has() {
fn a_name_that_a_module_does_not_offer() {
fn a_name_that_is_a_row_already_is_wanted_again() {
fn a_name_that_needs_an_escape_is_stated_with_it() {
fn a_name_that_prim_does_not_offer() {
fn a_path_that_ends_behind_an_item() {
fn a_path_with_no_braces_names_a_module() {
fn a_private_name_after_unfolding_and_a_private_field() {
fn a_projection_from_what_is_not_in_scope_is_told_of_its_first_name() {
fn a_refused_import_is_a_finding() {
fn a_whole_name_is_the_kernels() {
fn an_item_of_a_module_that_a_hosts_entry_does_not_list_has_no_whole_name() {
fn brought(line: &ModuleBrought) -> ((Option<&str>, &str), &str) {
fn each_finding_of_a_declaration_or_a_pattern_has_its_fields() {
fn found(
fn item(item: &NamedItem) -> (Option<&str>, Option<&str>, &str) {
fn leaf<'l>(
fn lib() -> [(&'static str, &'static str); 7] {
fn line(line: &crate::message::Import) -> (String, (&str, &str), &str, Option<&str>) {
fn module(module: &NamedModule) -> (Option<&str>, &str) {
fn nothing_before_the_dot_is_in_scope() {
fn run_as(files: &[(&str, &str)], name: &str, entry: &str) -> Checked {
fn the_name_that_a_leaf_gets_here_is_taken() {
fn the_name_that_a_module_gets_here_is_taken() {
fn the_resolver_with_no_project_states_a_module_as_a_text_writes_it() {
fn the_two_files_of_makers_name_an_item_alike() {
fn the_value_of_an_open_line_is_refused_as_a_term_is() {
fn two_constructors_that_cannot_share_a_name() {
fn unfoldable_wants_a_definition_whose_body_the_line_may_pass_on() {
fn what_a_dotted_name_does_not_lead_to_has_its_fields_and_its_words() {
fn what_is_named_to_unfold_and_has_no_body() {
fn what_is_no_pattern_has_its_fields_and_its_words() {
fn what_is_opened_or_unfolded_from_other_modules_has_its_fields() {
fn what_is_private_is_not_passed_on() {
use crate::hash::Map;
use crate::matter::scope::{
use crate::matter::{Matter, NamedItem, NamedModule};
use crate::message::{Since, WhyNot};
use crate::session::{CheckOptions, Checked, MemoryModules, check_with};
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
