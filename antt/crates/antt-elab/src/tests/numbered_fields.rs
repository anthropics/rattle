
























                    .replace(&format!(": {two}"), ": ②")
                    .replace(&format!("`{one}`"), "`①`")
                    .replace(&format!("`{two}`"), "`②`")
                "",
                "",
                "",
                "",
                "",
                "",
                "",
                "",
                "",
                "",
                "",
                "",
                "",
                "",
                "",
                "",
                "",
                "",
                "",
                "",
                "",
                "",
                "",
                "",
                "",
                "",
                "",
                "",
                "",
                "",
                "",
                "",
                "",
                "",
                "",
                "",
                "`N.«0»` in module `c.M` is no item that a `use` line can bring in",
                "`VR.7` in module `c.M` is no item that a `use` line can bring in: record `VR` has no field `7`",
                "a: the field `1` of record `Shut` is private to the record's module and the modules below it",
                "a: this `p` lands at index",
                "at {at}"
                "b : Id N (let m : VR = record { 0 = z ; 1 = s z } in m.1) (s z)\nb = refl\n",
                "b: no value of record `Shut` can be made here",
                "b: no value of record `Shut` can be made here",
                "e : (v : VR) → Id VR v (record { 0 = v.0 ; 1 = v.1 })\ne v = refl\n",
                "expected `:`, found `=`",
                "expected `=`, found `as`",
                "expected a name for the later fields to mention this one by",
                "f : (r : R) → Id N r.0 r.0\nf r = r.1\n",
                "f {ℓ} : Type ℓ → Type ℓ\nf A = record { ℓ as l : A ; e : Id A l l }\n",
                "f: the field `1` of record `R` is private",
                "from c.M use N.0\n",
                "from c.M use Shut, N, z\n\nb : Shut\nb = (z, z)\n",
                "from c.M use Shut, N, z\n\nb : Shut\nb = record { 0 = z ; 1 = z }\n",
                "from c.M use Shut, N\n\na : Shut → N\na v = v.1\n",
                "from c.M use VR, N, VR.0 as fst\n\na : VR → N\na = fst\n",
                "from c.M use VR, N, z\n\na : VR → N\na v = v.1\n\nb : VR\nb = (z, z)\n",
                "from c.M use VR.7\n",
                "g : (v : VR) → Id N v.0 v.1\ng v = refl\n",
                "g : Id (VR → N) VR.0 VR.1\ng = refl\n",
                "g : Id One (record { 0 = z }) (record { 0 = s z })\ng = refl\n",
                "g : Id VR (record { 0 = z ; 1 = s z }) (record { 0 = z ; 1 = z })\ng = refl\n",
                "g : Prim.Id One record {0 = 0} record {0 = 0}\ng = refl\n",
                "g: computed as far as they go, the two indices are `λ r. r.0` (the constructor's) and `λ r. r.1` (the expected type's): this `Prim.refl` lands at index `VR.0` (position 1) but the expected type `Id (VR → N) VR.0 VR.1` has `VR.1` there",
                "g: this `Prim.refl` lands at index `(0, 1)` (position 1) but the expected type `Id VR (0, 1) (0, 0)`",
                "g: this `Prim.refl` lands at index `record {0 = 0}` (position 1) but the expected type `Id One record {0 = 0} record {0 = 1}`",
                "g: this `Prim.refl` lands at index `v.0` (position 1) but the expected type `Id N v.0 v.1` has `v.1` there",
                "in a record, `open f use …` stands directly under the field `f` and names it by its label",
                "M: this fixity names `◌+◌`, which is neither a field",
                "mod _ (p : N × N) where\n  open p use 0 as a, 1 as b\n  q : N\n  q = b\n",
                "o : One\no = record { 0 = z }\n\np : One → N\np v = v.0\n\ne : (v : One) → Id One v (record { 0 = v.0 })\ne v = refl\n",
                "q : VR → N\nq v = let record { 0 = x ; 1 = y } = v in y\n",
                "R: `0` is a parameter of this record",
                "R: `0` is bound twice in one record",
                "R: `u` is a parameter of this record, and no field's label is spelled like one, with `as` or without",
                "R: `u` is not in scope",
                "R: `y` is bound twice in one record",
                "R: `«0»` is not in scope",
                "R: `ℓ` is a level parameter here",
                "R: the field `u` stands twice",
                "record Dep : Type 0 where\n  pub 0 : N\n  pub 1 : Id N 0 0\n",
                "record IF : Type 1 where\n  pub 0 : {A : Type 0} → A → A\n  pub 1 : N\n\nb : IF\nb = (λ a. a, z)\n\nc : IF\nc = (λ {A} a. a, z)\n",
                "record IF : Type 1 where\n  pub 0 : {A : Type 0} → A → A\n  pub 1 : N\n\ng : Prim.Id IF (λ {A} a. a, 0) (λ {A} a. a, 0)\ng = refl\n",
                "record In : Type 0 where\n  a : N\n\nrecord R : Type 0 where\n  0 : In\n  e : Id N 0.a «0».a\n\nw : Type 0\nw = record { 0 : In ; e : Id N 0.a («0»).a }\n",
                "record M : Type 0 where\n  infixl 6 ◌+◌\n  plus as ◌+◌ : N → N → N\n",
                "record M : Type 0 where\n  infixl 6 ◌+◌\n  ◌+◌ as plus : N → N → N\n  law : (a : N) → Id N (plus a z) a\n\nmod _ (m : M) where\n  open m use ◌+◌\n  t : N → N\n  t a = a + a + a\n",
                "record Mix : Type 0 where\n  pub 0 : N\n  pub f : N\n\nw : Mix → N\nw m = m.0\n",
                "record Mix : Type 0 where\n  pub 0 : N\n  pub f : N\n\nw : Mix\nw = (z, z)\n",
                "record R (a : N) : Type 0 where\n  0 as a : P a\n  e : Id (P _) a a\n",
                "record R (u : N) : Type 0 where\n  u as a : N\n",
                "record R («0» : N) : Type 0 where\n  0 : N\n",
                "record R : Type 0 where\n  0 : N\n  1 : P «0»\n\na : R\na = (s z, p (s z))\n\nb : R → N\nb = λ record { 0 = n ; 1 = _ }. n\n",
                "record R : Type 0 where\n  0 : N\n  1 : P «0»\n\na : R\na = (s z, p z)\n",
                "record R : Type 0 where\n  0 : N\n  f : N × P «0»\n\nb : (v : R) → P v.0\nb v = v.f.1\n",
                "record R : Type 0 where\n  0 : N\n  ok : P «0»\n\na : R\na = record { 0 = z ; ok = p z }\n\nb : (v : R) → P v.0\nb v = v.ok\n",
                "record R : Type 0 where\n  0 : N\n  «0» : N\n",
                "record R : Type 0 where\n  0 as a : N\n  1 : P a\n\nb : R\nb = (z, p z)\n\nc : R → N\nc = λ record { 0 = n ; 1 = _ }. n\n",
                "record R : Type 0 where\n  0 as a : N\n  e : P «0»\n",
                "record R : Type 0 where\n  0 as a : N\n  ok : P a\n\nb : (v : R) → P v.0\nb v = v.ok\n",
                "record R : Type 0 where\n  0 as a : N\n  w : record { 0 as b : P a ; e : Id (P a) b b }\n",
                "record R : Type 0 where\n  f as v : VR\n  open f use *\n  e : Id N v.0 v.1\n\nb : R → N\nb r = r.f.0\n",
                "record R : Type 0 where\n  f as v : VR\n  open f use 0 as n\n  e : Id N n v.0\n",
                "record R : Type 0 where\n  f as v : VR\n  open v use 0 as n\n",
                "record R : Type 0 where\n  u as _ : N\n",
                "record R : Type 0 where\n  u as a : N\n  e : P u\n",
                "record R : Type 0 where\n  u as a : N\n  u as b : N\n",
                "record R : Type 0 where\n  u as v : N\n  v as u : P v\n  e : Id (P v) u u\n",
                "record R : Type 0 where\n  u as y : N\n  y : N\n",
                "record R : Type 0 where\n  x as y : N\n  e : Id N x y\n\nb : (v : R) → Id N x v.x\nb v = v.e\n",
                "record R : Type 0 where\n  «0» : N\n\na : R\na = record { «0» = z }\n\nb : R → N × N → N × N × N\nb v w = (v.«0», R.«0» v, w.«1»)\n",
                "record R : Type 1 where\n  0 as f : {A : Type 0} → A → A\n  1 : P (f z)\n",
                "record R {ℓ} : Type 0 where\n  u as ℓ : N\n",
                "record Swap : Type 0 where\n  pub 1 : N\n  pub 0 : N\n\nw : Id Swap (z, s z) (record { 0 = z ; 1 = s z })\nw = refl\n",
                "record Twice : Type 0 where\n  0 : N\n  0 : N\n",
                "t : Id VR (z, s z) (record { 0 = z ; 1 = s z })\nt = refl\n",
                "t : VR\nt = (z, s z, z)\n",
                "t: this tuple has 3 components but its type has 2",
                "Twice: `0` is bound twice in one record",
                "w : Id (N × N) (z, s z) (record { 0 = z ; 1 = s z })\nw = refl\n",
                "w : Id (record { 0 : N ; 1 : N }) (z, s z) (record { 1 = s z ; 0 = z })\nw = refl\n",
                "w : Id (Type 0) (record { 0 : N ; 1 : N ; 2 : N }) (N × N × N)\nw = refl\n",
                "w : Id (Type 0) (record { 0 : N ; 1 : N }) (N × N)\nw = refl\n",
                "w : Id (Type 0) (record { 0 : N ; 1 : P «0» }) ((n : N) × P n)\nw = refl\n",
                "w : Id (Type 0) (record { 0 as a : N ; 1 : P a }) ((n : N) × P n)\nw = refl\n",
                "w : Id (Type 0) VR (N × N)\nw = refl\n",
                "w : Type 0\nw = record { u as y : N ; y : N }\n",
                "w : VR\nw = record { 0 = z ; 1 as a = z }\n",
                "w : VR\nw = record { 0 as a = z ; 1 = z }\n",
                "w: `Mix` is a declared record, built with `record { … }`, not a tuple",
                "w: `y` is bound twice in one record",
                "w: this `Prim.refl` lands at index `VR`",
                "{numbered}{named}{at:?}"
                ..crate::session::CheckOptions::on(antt_terms::StackBudget::UNLIMITED)
                .collect();
                .collect();
                .filter(|i| i.kind == InfoKind::Projection)
                .map(|e| (e.span.start, e.span.end))
                .map(|i| (i.span.start, i.span.end))
                a.definition(at as u32),
                at.starts_with('.') && !at.contains(' '),
                names.numbered(k, by, at).expect("a label"),
                record_info: true,
                refused(&c).is_empty(),
                s.replace(&*crate::names::written(one), one)
                said.iter().map(alike).collect::<Vec<_>>(),
                std::slice::from_ref(&site),
                TuplePattern::name(v),
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "((x : N) × P x) → N",
            "0' : N  (not in scope: a nearer `«0»` hides it; bind that one under another name)\n«0» : VR",
            "a : P → N × N × N\na p = ({! p.①.② !}, {! p.② !}, p.②)\n",
            "a : R → N × N\na v = (v.1, v.0)\n",
            "a : R → N × N\na v = (v.y, v.x)\n",
            "d : (p : Path N z z) (① : 𝕀) → Id N (p ①) (p ①)\nd p ① = ?\n",
            "d : N → N\nd n = elim n as (λ ①. N) [ z ↦ z | s ① ↦ ① ]\n",
            "d : {① : N} → Id N ① z → N\nd {①} e = ①\n\ne : N\ne = d {① = z} refl\n",
            "d {①} : Type ① → Type ①\nd A = A\n\ne : Type 0\ne = d {0} N\n",
            "data D (① : N) : Type 0 where\n  c : (n : N) → Id N n ① → D ①\n",
            "data D : R → Type 0 where\n  c : (a : N) → D (record { ① = a ; ② = s a })\n\nh : {v : R} → D v → N\nh (c a) = a\n",
            "data D : R → Type 0 where\n  c : D (record { ① = z ; ② = s z })\n\ng : {v : R} → D v → N\ng c = z\n",
            "data D : Type 0 where\n  c : {① : N} → Id N ① z → D\n\nd : D → N\nd (c {①} e) = ①\n",
            "data D : Type 0 where\n  ① : D\n\nd : D → Id D D.① ①\nd ① = ?\n",
            "data N : Type 0 where\n  z : N\n\nrecord R : Type 0 where\n  {f} : N\n  {g} : N\n\n"
            "data ① : Type 0 where\n  c : ①\n\nd : ① → ①\nd c = ①.c\n",
            "e : (v : R) → Id R v (record { ① = v.① ; ② = v.② })\ne v = refl\n",
            "from c.M use N, VR\n\nmod _ (v : VR) where\n  open v use 0\n  a : N\n  a = «0»\n",
            "from c.M use N, VR\n\nrecord R : Type 0 where\n  f : VR\n  open f use *\n  e : Id N «0» f.0\n",
            "from c.M use N, z\n\n«0» : N\n«0» = z\n\na : N → Id N c.App.0 «0» → N\na n e = n\n",
            "from c.M use N\nfrom c.«3» use «4»\n\na : N\na = «4»\n\nb : N\nb = c.3.4\n",
            "G «0»  (computed: record {0 as 0' : N; g : P «0»; h : P 0'})",
            "Id N x «0»",
            "k : N"
            "mod _ (v : R) (e : Id N v.① z) where\n  mod _ (f : Id N v.② z) where\n    q : N\n    q = v.①\n",
            "mod _ (v : R) (e : Id N v.① z) where\n  mod _ (f : Id N v.③ z) where\n    q : N\n    q = v.①\n",
            "mod _ (v : R) (e : Id N v.① z) where\n  q : N\n  q = v.②\n",
            "mod _ (v : R) (e : Id N v.③ z) where\n  q : N\n  q = v.②\n",
            "mod _ (v : R) where\n  open v use ① as a, ② as b\n  q : N\n  q = b\n",
            "mod _ (v : R) where\n  open v use ① as a\n  q : N\n  q = a\n",
            "mod _ (v : VR) where\n  open v use 0 as ①\n  d : Id N ① v.0\n  d = ?\n",
            "P «0»",
            "P «0»",
            "P «0».1",
            "pub data N : Type 0 where\n  z : N\n\npub record Shut : Type 0 where\n  pub {f} : N\n  {g} : N\n\n"
            "q : R → N\nq v = let record { ① = a ; ② = b } = v in b\n",
            "q : R → N\nq v = let record { ① = a ; ② = b } = v in b\n",
            "record F : Type 1 where\n  pub ① : {A : Type 0} → A → A\n  pub ② : N\n\nf : F\nf = record { ① = λ a. a ; ② = z }\n",
            "record F : Type 1 where\n  pub ① : {A : Type 0} → A → A\n\nf : F → N → N\nf v = v.① \n",
            "record F : Type 1 where\n  pub ① : {A : Type 0} → A → A\n\nf : F → N\nf = λ record { ① = _ }. z\n",
            "record F : Type 1 where\n  pub ① : {A : Type 0} → A → A\n\nf : F → N\nf = λ record { ① = g }. g z\n",
            "record F : Type 1 where\n  pub ① : {A : Type 0} → A → A\n\nf : F → N\nf v = v.① z\n",
            "record F : Type 1 where\n  pub ① : {A : Type 0} → A → A\n\nf : F → N\nf v = v.① z\n",
            "record F : Type 1 where\n  pub ① : {A : Type 0} → A → A\n\nf : F → N\nf v = v.① {A = N} z\n",
            "record S : Type 0 where\n  ① : N\n  w : record { ① : R ; v : Id N ❶.② z }\n",
            "record S : Type 0 where\n  ① : N\n  ② : Id N ❶ ❶\n  w : Id (Id N ❶ ❶) ❷ refl\n",
            "record S : Type 0 where\n  ① : R\n  open ① use ② as b\n  w : Id N b ❶.②\n",
            "record S : Type 0 where\n  ① : R\n  ② : Id N ❶.① (❶).②\n",
            "record S : Type 1 where\n  ① : {A : Type 0} → A → A\n  ② : Id N (❶ z) (❶ {A = N} z)\n",
            "record w : Type 0 where\n  0 : N\n  f : K (G «0») ?\n",
            "record w : Type 0 where\n  0 : N\n  f : record { 0 : VR ; g : K (P «0».1) ? }\n",
            "record w : Type 0 where\n  0 : N\n  ok : N × K (P «0») ?\n",
            "record w : Type 0 where\n  x : N\n  0 : N\n  1 : P «0»\n  ok : K (Id N x «0») ?\n",
            "record {0 : N; f : G «0»} → N  (unfolded: record {0 : N; f : record {0 as 0' : N; g : P «0»; h : P 0'}} → N)",
            "record {1 : N; 0 : P «1»} → N",
            "record ① : Type 0 where\n  f : N\n\nd : ① → N\nd = ①.f\n",
            "t : Type 0\nt = record { ② : N ; ① : Id N ❷ z ; w : Id (Id N ❷ z) ❶ ❶ }\n",
            "w : record { 0 : N ; 1 : P «0» } → N\nw = ?\n",
            "w : record { 0 : N ; f : G «0» } → N\nw = ?\n",
            "w : record { 1 : N ; 0 : P «1» } → N\nw = ?\n",
            "w : Type 0\nw = record { 0 : N ; ok : K (P «0») ? }\n",
            "x : N\n«0» : N\n«1» : P «0»",
            "«0» : N",
            "«0» : N",
            "«0» : N\n_ : N",
            $g.clause(Lhs::Alias, body, Vec::new(), at);
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            ("", None) => {}
            ("a : VR → N\na = VR.0\n", ""),
            ("a : VR → N\na v = v.0\n", ""),
            ("a : VR → N\na v = v.1\n", ""),
            ("e : VR → N\ne v = v.2\n", "e: record `VR` has no field `2`"),
            ("f : R → N\nf r = r.0\n", ""),
            ("f : R → N\nf r = r.a\n", "f: record `R` has no field `a`"),
            ("from c.M use Shut, N\n\na : Shut → N\na v = v.0\n", ""),
            ("from c.M use VR, N, VR.0\n\na : VR → N\na = «0»\n", ""),
            ("g : Prim.Id VR (0, 1) (0, 1)\ng = refl\n", ""),
            ("mk : VR\nmk = record { 0 = z ; 1 = s z }\n", ""),
            ("mk : VR\nmk = record { 1 = s z ; 0 = z }\n", ""),
            ("q : VR → N\nq = λ record { 0 = x ; 1 = y }. x\n", ""),
            ("record R : Type 0 where\n  u as a : N\n  v as v : N\n", ""),
            ("t : VR\nt = (z, s z)\n", ""),
            ("use c.M\n\na : M.VR → M.N\na = M.VR.0\n", ""),
            ("w : Type 0\nw = N × P «0»\n", "w: `«0»` is not in scope"),
            (begins, Some(first)) if !begins.is_empty() && first.starts_with(begins) => {}
            (d.errors.iter()).map(|e| format!("{}: {}", d.name, e.message.finding()))
            (goal.split_once("ed: ")).map(|(_, form)| form.strip_suffix(')').expect("closed"));
            (label, g.universe(build::Level::num(0), at))
            (places(&mut led), places(&mut refused))
            (said.iter().map(|s| {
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
            );
            );
            ..crate::session::CheckOptions::on(antt_terms::StackBudget::UNLIMITED)
            .collect();
            .collect();
            .collect();
            .collect::<Vec<_>>()
            .map(|e| e.span.text(&app))
            .map(|e| text(e.span))
            .map(|i| text(i.span))
            .replace('❶', &mention(one))
            .replace('❷', &mention(two))
            // (a fixity line is the label's, and goes with it to whoever opens the record)
            // (a numeral in a later field's type is a numeral, and no mention of the field)
            // (a part is read as the field's value is: where the field's type binds an implicit argument, as a definition's body)
            // (as a label the number in marks is the number)
            // (at the head of a dotted name the marks may be left out, as of `0x10.f`)
            // (behind `as` the label binds nothing)
            // (its parts are opened as a declared record's numbered fields are)
            // (nobody need mention the name, and it may be the label's own)
            // (that print, read back)
            // (the print: both sides of the refusal are written as tuples)
            // (the words name the fields: they are held up to that)
            0,
            0,
            0,
            0,
            0,
            0,
            1,
            1,
            1,
            2,
            2,
            2,
            3,
            4,
            _ => off.push(format!("{text}wanted: {begins:?}\nsaid: {said:#?}")),
            a.hover(behind_as as u32).expect("a hover").declared,
            assert!(
            assert!(out.refused.is_none(), "{}: {:?}", $what, out.refused);
            assert!(said.is_empty(), "{filled}{said:#?}");
            assert_eq!(
            assert_eq!(hover.declared, "1 : N", "at {at}");
            assert_eq!(said(number), said("«data»"), "{number}: {text}");
            end: field + 1,
            false,
            g.field_decl(Var::of(&names, label), ty, None);
            kind: BinderKind::Explicit,
            let (ty, body) = $make;
            let alike = |line: &String| line.replace(name, "①").replace(&bare, "①'");
            let bare = format!("{}'", name.trim_matches(['«', '»']));
            let c = crate::session::check_file_with(&src, opts);
            let c = run_as(&[], "c.App", &format!("{head}{}", text.replace('①', name)));
            let filled = text.replace('?', &format!("(let again : ({form}) = ? in again)"));
            let goals = c.decls.iter().flat_map(|d| &d.goals);
            let goals = goals.map(|g| format!("{} ⊢ {}", g.context_text(), g.goal_text()));
            let hover = a.hover(at as u32).expect("a hover");
            let label = names.numbered(k, by, at).expect("a label");
            let label = names.numbered(k, by, at).expect("a label");
            let mut $g = b.group(&[], &[]);
            let mut led: Vec<(u32, u32)> = (c.info.iter())
            let mut refused: Vec<(u32, u32)> = (c.decls.iter().flat_map(|d| &d.errors))
            let opts = crate::session::CheckOptions {
            let out = entry.submit(&names, &$g.function(x, ty).expect("closes"));
            let said = refused(&run_as(&[], "c.App", &format!("{head}{filled}")));
            let said = refused(&run_as(&[], "c.App", &with(&text, one, two)));
            let said: Vec<String> = refused(&c).into_iter().chain(goals).collect();
            let text = format!("{TWINS}{text}");
            let ty = g.universe(build::Level::num(1), at);
            let x = names.given(&nm($what), by, at).expect("a name");
            name: v,
            of.dedup();
            of.sort();
            off.push(format!("{text}named: {named:#?}\nnumbered: {numbered:#?}"));
            out.minted[0].1
            record_info: true,
            start: field,
            std::mem::take(of)
            text.replace('①', a).replace('②', b).replace('③', c)
            told(&record("0", "1"), numbered),
            told(&record("x", "y"), named),
            true,
            true,
            true,
            true,
            true,
            true,
            true,
            true,
            true,
            true,
            true,
            true,
            true,
            true,
            true,
            true,
            true,
            true,
            true,
            true,
            true,
            true,
            true,
            true,
            true,
            true,
            true,
            true,
            ty: dom,
            }))
            };
        "",
        "c.App",
        "from c.M use N, R\n\n",
        "{HEAD}data P : N → Type 0 where\n  p : (n : N) → P n\n\nK : (A : Type 0) → A → Type 0\nK A a = A\n\n\
        &[
        &[
        &[
        &[
        &[
        &[
        &[
        &[
        &[("c.M", HEAD)],
        &[("c.M", m)],
        &[],
        &[],
        &[],
        &[],
        &[],
        &[],
        &[],
        &format!("{HEAD}d : N × N → N\nd (z, z) = z\n"),
        &format!("{HEAD}data P : N → Type 0 where\n  p : (n : N) → P n\n\n"),
        &format!("{HEAD}data P : N → Type 0 where\n  p : (n : N) → P n\n\nx : N\nx = z\n\n"),
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        ("a : P → N\na p = p.①.②\n", 2, 0),
        ("a : P → N\na p = p.①.②\n", 2, 0),
        ("a : P → N\na p = p.①.③\n", 1, 1),
        ("a : P → N\na p = p.①.③\n", 1, 1),
        ("a : P → N\na p = p.③.②\n", 0, 1),
        ("a : R → N\na = R.①\n", true),
        ("a : R → N\na record { ② = _ ; ① = m } = ?\n", 2, 0),
        ("a : R → N\na record { ② = _ ; ③ = m } = m\n", 1, 1),
        ("a : R → N\na v = v.0\n", "a : R → N\na v = v.x\n", 1, 0),
        ("a : R → N\na v = v.7\n", "a : R → N\na v = v.w\n", 0, 1),
        ("a : R → N\na v = v.① \n", true),
        ("a : R → N\na v = v.①\n", 1, 0),
        ("a : R → N\na v = v.②\n", true),
        ("a : R → N\na v = v.③\n", 0, 1),
        ("a : R → N\na v = {! v.① !}\n", 1, 0),
        ("a : record { ① : N ; q : N } → N\na v = v.③\n", 0, 1),
        ("d : (p : Path N z z) → Path N z z\nd p = λ ①. p ①\n", true),
        ("d : (① : N) → (n : N) × Id N n ①\nd ① = ?\n", true),
        ("d : (① : N) → (N → N → N) → N\nd ① = λ ①. ?\n", true),
        ("d : (① : N) → Id N ① z\nd ① = refl\n", false),
        ("d : (① : N) → Id N ① ①\nd n = refl\n", true),
        ("d : (① : N) → K (Id N ① ①) refl\nd ① = ?\n", true),
        ("d : (① : VR) → N\nd ① = ①.1\n", true),
        ("d : (① : 𝕀) → [ ① = 0 ∨ ① = 1 ] → N\nd i = z\n", true),
        ("d : N × N → N\nd = λ (①, n). ①\n", true),
        ("d : N → N\nd = λ ①. ①\n", true),
        ("d : N → N\nd ① = K\n", false),
        ("d : N → N\nd ① = s ①\n", true),
        ("d : N\nd = let ① = s z in ①\n", true),
        ("d : N\nd = ①\n  where\n    ① : N\n    ① = z\n", true),
        ("d : N\nd = ①\n", false),
        ("d : {① : N} → Id N ① z → N\nd = ?\n", true),
        ("d : {① : N} → Id N ① z → N\nd = λ {① = n} e. n\n", true),
        ("d {①} : (A : Type ①) → A → A\nd A = ?\n", true),
        ("from c.M use N, z as «0»\n\na : N\na = «0»\n", ""),
        ("m : N\nm = ❶\n", false),
        ("m : R → N\nm v = v.7\n", false),
        ("m : R → N\nm v = v.nope\n", false),
        ("m : R\nm = record { ① = z ; ② = z ; ① = z }\n", false),
        ("m : R\nm = record { ① = z }\n", false),
        ("mk : R\nmk = record { ① = z ; ② = s z }\n", true),
        ("mod _ (① : N) where\n  d : N\n  d = ①\n", true),
        ("q : R → N\nq = λ record { ① = a ; ② = b }. a\n", 2, 0),
        ("q : R → N\nq = λ record { ① = a ; ② = b }. a\n", true),
        ("record R (① : N) : Type 0 where\n  e : Id N ① ①\n", true),
        ("record S : Type 0 where\n  w : Id N ❶ z\n  ① : N\n", false),
        ("record S : Type 0 where\n  ① : Id N ❶ z\n", false),
        ("use c.M as «0»\n\na : «0».N\na = «0».z\n", ""),
        ("① : N\n① = z\n\nd : Id N ① ①\nd = ?\n", true),
        ($what:expr, |$g:ident| $make:expr) => {{
        (g.global(one, at), g.record_lit(vec![(label, value)], at))
        (g.global(vr, at), g.record_lit(fields.into(), at))
        (g.global(vr, at), g.tuple(parts.into(), at))
        (g.pi(vec![bind], cod, at), f)
        (g.universe(build::Level::num(1), at), g.proj_n(v, 0, at))
        (led, refused)
        (text.replace('①', one).replace('②', two))
        (ty, g.record_lit(vec![(label, value)], at))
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
        );
        );
        );
        .chain(c.decls.iter().flat_map(|d| {
        .collect()
        .collect();
        .filter(|d| !d.errors.is_empty())
        .map(|d| (d.name.clone(), d.errors[0].message.finding().to_string()))
        // (a block within a block: the inner telescope is grafted behind the outer one's nodes)
        // (a family indexed by the record, and a function by cases on it)
        // (a field whose type binds an implicit argument: it is inserted behind the projection, alone and applied, and given by name)
        // (a label of a record's pattern)
        // (a module's telescope is copied into each group's arena)
        // (a nest, each level with a fate of its own)
        // (a probe's contents are copied to its own node)
        // (a record type with no name, whose fields are no product's)
        // (an inner label of the same number would hide the outer one, and gives up its binder)
        // (each place is the token alone, dot and label)
        // (no name of a pattern is bound to such a field)
        // (two probes, one with a projection from a projection, beside a plain one)
        // (written tight: `v.0` is one token, and the label has a token of its own only by the scope checker)
        // (❶, ❷: the mention of the field in a later field's type)
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        abbrev G : N → Type 0\nG n = record {{ 0 : N ; g : P n ; h : P «0» }}\n\n"
        antt_terms::with_large_stack(move |_| {
        assert!(out.refused.is_none(), "{name}: {:?}", out.refused);
        assert_eq!(
        assert_eq!((&*shown.0, &*shown.1), (context, goal), "{text}");
        assert_eq!((m.0.len(), m.1.len()), (led, refused), "{named}{m:?}");
        assert_eq!((n.0.len(), n.1.len()), (led, refused), "{numbered}{n:?}");
        assert_eq!((n.0.len(), n.1.len()), (led, refused), "{text}");
        assert_eq!(a.definition(behind_as as u32), line);
        assert_eq!(a.definition(mention as u32), line);
        assert_eq!(at, [format!(".{g}")]);
        assert_eq!(n, m, "{text}");
        assert_eq!(said("«data»").0, admitted, "{text}{:#?}", said("«data»"));
        for at in labels {
        for at in n.0.iter().chain(&n.1).chain(&m.0).chain(&m.1) {
        for form in [goal.split("  (").next(), second].into_iter().flatten() {
        for k in 0..fields {
        for number in ["«0»", "«7»", "«07»", "«99999999999»"] {
        format!(
        g.field_decl_as(label, x, ty, None);
        HEAD,
        HEAD,
        HEAD,
        HEAD,
        if named != numbered || named.is_empty() != accepted {
        key.finish(&group).0
        let (at, by) = (crate::span::Span::default(), "this test");
        let (dom, cod) = (g.global(vr, at), g.universe(build::Level::num(1), at));
        let (n, m) = (
        let (n, m) = (told(spelled("0", "1", "7")), told(spelled("x", "y", "w")));
        let (named, numbered) = (fares("x", "y"), fares("0", "1"));
        let (start, end) = (binder, binder + 1);
        let (start, end) = (seven, seven + 1);
        let [field, label] = [0, 0].map(|k| names.numbered(k, by, at).expect("a label"));
        let [x, y] = ["x", "y"].map(|n| Var::given(&mut names, &nm(n), by, at).expect("a name"));
        let a = crate::ide::analyze_path(super::scratch_path(), &src, unlimited, None);
        let app = format!("from c.M use Shut, N\n\na : Shut → N\na v = v.{g}\n");
        let at: Vec<&str> = (c.decls.iter().flat_map(|d| &d.errors))
        let bind = Bind::Named {
        let body = g.local(y, at);
        let c = crate::session::check_file_with(&src, opts);
        let c = run_as(&[("c.M", &m)], "c.App", &app);
        let c = run_as(&[], "c.App", &format!("{head}{text}"));
        let f = g.lam(vec![LamBind::Record(Vec::from(parts).into())], body, at);
        let fares = |one: &str, two: &str| {
        let fields = [0, 1].map(|k| {
        let group = g.record(r, Vec::new(), ty).expect("closes").into_scoped();
        let key = crate::incr::key::GroupKey::begin(names.toks(), &name_of, b"", unlimited);
        let label = names.numbered(0, by, at).expect("a label");
        let label = names.numbered(0, by, at).expect("a label");
        let led: Vec<String> = (c.info.iter().filter(|i| i.kind == InfoKind::Projection))
        let line = [DefSite::ThisFile(Span { start, end })];
        let line = [DefSite::ThisFile(Span { start, end })];
        let m = format!(
        let mention = crate::names::written;
        let mut g = b.group(&[], &[]);
        let mut g = Builder::alone(unlimited).group(&[], &[]);
        let mut names = crate::names::NameTable::unbranded("");
        let name_of = |g: crate::ast::GlobalId| g.0.to_string().into();
        let of = g.universe(build::Level::num(1), at);
        let opts = crate::session::CheckOptions {
        let out = entry.submit(&names, &g.record(r, Vec::new(), ty).expect("closes"));
        let parts = [(0, x), (1, y)].map(|(k, v)| {
        let parts = [0, 1].map(|_| g.universe(build::Level::num(0), at));
        let places = |of: &mut Vec<(u32, u32)>| {
        let r = names.given(&nm("R"), by, at).expect("a name");
        let r = names.given(&nm(name), by, at).expect("a name");
        let refused: Vec<String> = (c.decls.iter().flat_map(|d| &d.errors))
        let said = refused(&run_as(files, "c.App", &format!("{head}{text}")));
        let said = |name: &str| {
        let second =
        let shown = (w.goals[0].context_text(), w.goals[0].goal_text());
        let site = DefSite::ThisFile(Span {
        let spelled = |a: &str, b: &str, c: &str| {
        let src = format!("{head}{body}");
        let text = |at: crate::span::Span| at.text(&src).to_string();
        let ty = g.record_type(vec![(Var::of(&names, field), of)], at);
        let ty = g.universe(build::Level::num(2), at);
        let ty = g.universe(Level::num(0), at);
        let ty = g.universe(Level::num(1), at);
        let unlimited = antt_terms::StackBudget::UNLIMITED;
        let unlimited = antt_terms::StackBudget::UNLIMITED;
        let v = g.global(mk, at);
        let v = Var::given(&mut names, &nm("v"), by, at).expect("a name");
        let value = g.universe(build::Level::num(0), at);
        let value = g.universe(build::Level::num(0), at);
        let w = c.decls.iter().find(|d| d.name == "w").expect("w");
        let x = Var::given(&mut names, &nm(binder), by, at).expect("a name");
        match (*begins, said.first()) {
        out.minted[0].1
        src.find(".01").unwrap() + 1,
        src.find(".1\n\nb").unwrap(),
        src.find("v.1").unwrap() + 2,
        strings(&[".0"])
        told(&record("0", "1"), "a : R → N\na v = v.0\n").0,
        }
        }
        }
        }
        }
        }
        }
        })
        }))
        });
        });
        });
        };
        };
        };
        };
        };
        };
        }};
    (c.stopped.iter().map(|e| e.words().into_owned()))
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    // (a definition `what : ty`, `what = body`: its id)
    // (each with whether it is accepted)
    // (the texts of the tokens at which a projection is recorded, and of the places of what is refused)
    // (what is said once the declaration is over: of a blank that nothing decides)
    // `record VR : Type 2 where 0 : Type 1 ; 1 : Type 1`, and `record One : Type 2 where 0 : Type 1`
    ] {
    ] {
    ] {
    ] {
    ];
    ];
    ];
    antt_terms::with_large_stack(move |_| {
    assert!(context.ends_with("r : Id N x 0"), "{context}");
    assert!(off.is_empty(), "{}", off.join("\n\n"));
    assert!(off.is_empty(), "{}", off.join("\n\n"));
    assert!(said.contains("a term of type `P «0»` in place"), "{said}");
    assert!(said.contains("d (s _ , _) = …"), "{said}");
    assert!(wrong.is_empty(), "{wrong:#?}");
    assert_eq!(
    assert_eq!((&*shown.0, &*shown.1), ("a : N\n«1» : N", "Id N a «1»"));
    assert_eq!(crate::fmt::format(m, unlimited).expect("it parses"), m);
    assert_eq!(key("a"), key("a"));
    assert_ne!(key("a"), key("b"));
    const TWINS: &str = "data N : Type 0 where\n  z : N\n\nrecord R : Type 0 where\n  ① : N\n  ② : N\n\nrecord P : Type 0 where\n  ① : R\n  ② : N\n\n";
    define!("fst", |g| {
    define!("part", |g| {
    define!("single", |g| {
    define!("snd", |g| {
    define!("tup", |g| {
    for (f, g) in [("0", "1"), ("x", "y")] {
    for (numbered, named, led, refused) in [
    for (text, accepted) in all {
    for (text, admitted) in [
    for (text, begins) in rows {
    for (text, context, goal) in [
    for (text, led, refused) in [
    held(
    held(
    held(
    held(
    held(
    held(
    held(
    held(
    held(&[("c.M", HEAD), ("c.3", low)], "", &rows);
    let (at, by) = (crate::span::Span::default(), "this test");
    let (binder, behind_as) = (src.find("k : N").unwrap() as u32, src.find("k z").unwrap());
    let (seven, mention) = (src.find("7 : N").unwrap() as u32, src.find('«').unwrap());
    let [vr, one] = [("VR", 2), ("One", 1)].map(|(name, fields)| {
    let all = texts.iter().map(|(t, ok)| (format!("{decl}{t}"), *ok));
    let c = run_as(
    let c = run_as(&[], "c.App", &format!("{HEAD}{text}"));
    let c = run_as(&[], "c.App", &format!("{HEAD}{text}"));
    let c = run_as(&[], "c.App", &text);
    let context = c.decls.last().expect("d").goals[0].context_text();
    let decl = "pub data N : Type 0 where\n  z : N\n  s : N → N\n\npub record R : Type 0 where\n  pub ① : N\n  pub ② : N\n\n";
    let field = src.find("1 : N").expect("the field") as u32;
    let fin = entry.finish(&names);
    let head = format!(
    let head = format!("{HEAD}K : (A : Type 0) → A → Type 0\nK A a = A\n\n");
    let key = |binder: &str| {
    let labels = [
    let low = "from c.M use N, z\n\npub «4» : N\n«4» = z\n";
    let m = "pub data N : Type 0 where\n  z : N\n\npub record R : Type 0 where\n  pub 0 as a : N\n  1 as b : Id N a z\n  pub u as c : Id (Id N a z) b b\n\npub T : Type 0\nT = record { 0 as a : N; e : Id N a z }\n";
    let mk = define!("mk", |g| {
    let mut b = entry.builder();
    let mut entry = Entry::open("M", &[], &mut NoModules, opts).expect("opens");
    let mut names = NameTable::unbranded("");
    let mut off = Vec::new();
    let mut off = Vec::new();
    let opts = CheckOptions::on(antt_terms::StackBudget::UNLIMITED);
    let record = |f: &str, g: &str| {
    let rows = [
    let said = c.decls.last().expect("d").errors[0].words().into_owned();
    let said = crate::report::obligation_text(&w.obligations[0]);
    let shown = (w.goals[0].context_text(), w.goals[0].goal_text());
    let src = "data N : Type 0 where\n  z : N\n\nrecord R : Type 0 where\n  0 : N\n  1 : N\n\na : R → N\na v = v.1\n\nb : R → N\nb v = v.1\n\nc : R → N\nc v = v.01\n\nrecord S : Type 0 where\n  7 : N\n  e : Id N «7» z\n\nrecord T : Type 0 where\n  8 as k : N\n  e : Id N k z\n";
    let src = src.to_string();
    let strings = |of: &[&str]| of.iter().map(|s| s.to_string()).collect::<Vec<_>>();
    let text = "d : (p : N × N) → Id N p.1 z → N\nd (a, _) r = ?\n";
    let text = "K : (A : Type 0) → A → Type 0\nK A a = A\n\nrecord w : Type 0 where\n  0 as a : N\n  1 : N\n  ok : K (Id N a «1») ?\n";
    let text = format!("{head}record w : Type 0 where\n  0 : N\n  1 : K (P «0») _\n");
    let texts = [
    let told = |head: &str, body: &str| {
    let told = |src: String| {
    let unlimited = antt_terms::StackBudget::UNLIMITED;
    let w = c.decls.iter().find(|d| d.name == "w").expect("w");
    let w = c.decls.iter().find(|d| d.name == "w").expect("w");
    let with = |text: &str, one: &str, two: &str| {
    let wrong: Vec<_> = (fin.report.decls.iter())
    macro_rules! define {
    pub record One : Type 0 where\n  pub 0 : N\n\n\
    pub record Shut : Type 0 where\n  pub 0 : N\n  1 : N\n\n";
    pub record VR : Type 0 where\n  pub 0 : N\n  pub 1 : N\n\n\
    use antt_ide::{Analysis, DefSite, Span};
    use crate::ast::BinderKind;
    use crate::build::{Builder, Level, Var};
    use crate::build::{self, Bind, LamBind, Lhs, TuplePattern, Var};
    use crate::elab::InfoKind;
    use crate::elab::InfoKind;
    use crate::names::NameTable;
    use crate::session::entry::Entry;
    use crate::session::{CheckOptions, NoModules};
    use super::nm;
    use super::nm;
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
//! A declared record's field may be numbered, `0`, `1`, …, as a record type's with no name may, and as the fields of Rust's tuple struct are.
/// "a named record with numeric fields should be exactly like a normal nominal record, the field names just happen to be 0, 1, etc.": each text is checked twice, with the fields `x` and
/// `.0` has a label as `.x` has: the editor is told where the projection leads, at the token, and a refusal of the label stands at the token and not at the whole `v.0`. Each text is
/// `LABEL as NAME : A` parts a field's label from the name by which the later fields' types mention it, at any label and in both kinds of record.
/// `y` and with `0` and `1`, and fares alike. (Where a field's name would become a NAME, a numbered one is given one by `as`: in the list of an `open`, and on a `use` line.)
/// `«0»` is to `0` what `«data»` is to `data`: each text fares alike under the two names, and so do its goals.
/// A hole's context shows the binder.
/// A host builds what a text writes ([`crate::names::NameTable::numbered`]): a declared record with the fields `0` and `1`; its value, as a record's value and as a tuple; `v.0`; a record's
/// A label binds whatever its spelling: a later field's type mentions a numbered field in marks, `«0»`. The places of a `×` type bind nothing.
/// A number names a module and what a line brings in. A numbered field is opened under its number.
/// A refusal of a private field stands at its label as well.
/// A tuple is the value with the labels `0`, `1`, …, so it is a value of a declared record whose fields are so numbered, in that order. antt prints such a value as
/// a tuple, having no type at hand, and the print reads back.
/// Each text is held to how its first refusal begins; `""`: it is accepted.
/// From another module a numbered field goes by its `pub` as a named one does. Its projection function is an item, `M.VR.0`, and a `use` line brings it under one.
/// Go-to-definition leads from a numbered label to the field's line, however the label is spelled, and hover shows the field.
/// held against its twin with named fields.
/// pattern; a record of the one field `0`; and a product of one part, `record { 0 : A }`, with its value.
/// The label goes by its `pub`, and the name behind `as` is none of the record's; `antt fmt` keeps the line as it is.
/// The name is in the key of a group that a host built, which has no text to hold it: a hole's context shows it.
/// The places of a product have no names: a clause that is proposed has a blank there, and a goal's line an `x`.
/// The value, the projection in its three spellings, η and β, and a record's pattern, with two fields and with one. The record is no `×` type.
/// Three expectations. A record type with no name whose fields are `0`, `1`, … IS the `×` type, which is sugar for it.
/// Under a numbered label a goal's lines and forms show the field as a text mentions it, and each form, pasted at its hole, is admitted.
/// What is refused in `c`, each as `declaration: words`; a stopped file's words stand alone.
/// What is shown of a numbered field reads back: the projection function, and a stuck projection.
/// Where a term is written or copied to, a numbered label stands where a named one does: each text is held against its twin with the fields `x` and `y`, by offset, in what the editor is told of and in what is refused. (①, ②: the two fields; ③: no field. Each is one byte in both twins.)
const HEAD: &str = "pub data N : Type 0 where\n  z : N\n  s : N → N\n\n\
fn a_declared_record_has_numbered_fields() {
fn a_fields_binder_may_stand_apart_from_its_label() {
fn a_goal_shows_a_numbered_field_by_its_mention() {
fn a_holes_context_shows_the_name_behind_as() {
fn a_host_builds_numbered_fields() {
fn a_later_field_mentions_a_numbered_one_in_marks() {
fn a_number_in_marks_is_a_name_as_a_reserved_word_is() {
fn a_number_names_a_module_and_what_a_line_brings() {
fn a_numbered_field_is_private_or_pub_and_is_brought_under_a_name() {
fn a_numbered_field_is_shown_as_it_is_written() {
fn a_numbered_label_stands_where_a_named_one_does_in_every_spelling() {
fn a_private_numbered_field_is_refused_at_its_label() {
fn a_products_place_is_proposed_as_a_blank() {
fn a_record_type_with_no_name_and_numbered_fields_is_the_product() {
fn a_record_with_numbered_fields_fares_as_one_with_named_fields() {
fn a_tuple_is_a_value_of_a_record_whose_fields_are_numbered() {
fn go_to_definition_leads_from_a_numbered_label_to_its_field() {
fn held(files: &[(&str, &str)], head: &str, rows: &[(&str, &str)]) {
fn refused(c: &Checked) -> Vec<String> {
fn the_label_of_a_numbered_projection_is_a_place_as_a_named_ones_is() {
fn the_name_behind_as_is_in_the_key() {
fn the_name_behind_as_stays_in_the_records_body() {
use crate::session::Checked;
use super::modules::run_as;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
