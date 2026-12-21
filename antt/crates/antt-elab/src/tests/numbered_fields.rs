// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A declared record's field may be numbered, `0`, `1`, …, as a record type's with no name may, and as the fields of Rust's tuple struct are.

use super::modules::run_as;
use crate::session::Checked;

const HEAD: &str = "pub data N : Type 0 where\n  z : N\n  s : N → N\n\n\
    pub record VR : Type 0 where\n  pub 0 : N\n  pub 1 : N\n\n\
    pub record One : Type 0 where\n  pub 0 : N\n\n\
    pub record Shut : Type 0 where\n  pub 0 : N\n  1 : N\n\n";

/// What is refused in `c`, each as `declaration: words`; a stopped file's words stand alone.
fn refused(c: &Checked) -> Vec<String> {
    (c.stopped.iter().map(|e| e.words().into_owned()))
        .chain(c.decls.iter().flat_map(|d| {
            (d.errors.iter()).map(|e| format!("{}: {}", d.name, e.message.finding()))
        }))
        .collect()
}

/// Each text is held to how its first refusal begins; `""`: it is accepted.
fn held(files: &[(&str, &str)], head: &str, rows: &[(&str, &str)]) {
    let mut off = Vec::new();
    for (text, begins) in rows {
        let said = refused(&run_as(files, "c.App", &format!("{head}{text}")));
        match (*begins, said.first()) {
            ("", None) => {}
            (begins, Some(first)) if !begins.is_empty() && first.starts_with(begins) => {}
            _ => off.push(format!("{text}wanted: {begins:?}\nsaid: {said:#?}")),
        }
    }
    assert!(off.is_empty(), "{}", off.join("\n\n"));
}

/// The value, the projection in its three spellings, η and β, and a record's pattern, with two fields and with one. The record is no `×` type.
#[test]
fn a_declared_record_has_numbered_fields() {
    held(
        &[],
        HEAD,
        &[
            ("mk : VR\nmk = record { 0 = z ; 1 = s z }\n", ""),
            ("mk : VR\nmk = record { 1 = s z ; 0 = z }\n", ""),
            ("a : VR → N\na v = v.0\n", ""),
            ("a : VR → N\na v = v.1\n", ""),
            ("a : VR → N\na = VR.0\n", ""),
            (
                "e : (v : VR) → Id VR v (record { 0 = v.0 ; 1 = v.1 })\ne v = refl\n",
                "",
            ),
            (
                "b : Id N (let m : VR = record { 0 = z ; 1 = s z } in m.1) (s z)\nb = refl\n",
                "",
            ),
            ("q : VR → N\nq = λ record { 0 = x ; 1 = y }. x\n", ""),
            (
                "q : VR → N\nq v = let record { 0 = x ; 1 = y } = v in y\n",
                "",
            ),
            (
                "o : One\no = record { 0 = z }\n\np : One → N\np v = v.0\n\ne : (v : One) → Id One v (record { 0 = v.0 })\ne v = refl\n",
                "",
            ),
            (
                "record Mix : Type 0 where\n  pub 0 : N\n  pub f : N\n\nw : Mix → N\nw m = m.0\n",
                "",
            ),
            // (a numeral in a later field's type is a numeral, and no mention of the field)
            (
                "record Dep : Type 0 where\n  pub 0 : N\n  pub 1 : Id N 0 0\n",
                "",
            ),
            (
                "w : Id (Type 0) VR (N × N)\nw = refl\n",
                "w: this `Prim.refl` lands at index `VR`",
            ),
            ("e : VR → N\ne v = v.2\n", "e: record `VR` has no field `2`"),
            (
                "record Twice : Type 0 where\n  0 : N\n  0 : N\n",
                "Twice: `0` is bound twice in one record",
            ),
        ],
    );
}

/// A tuple is the value with the labels `0`, `1`, …, so it is a value of a declared record whose fields are so numbered, in that order. antt prints such a value as
/// a tuple, having no type at hand, and the print reads back.
#[test]
fn a_tuple_is_a_value_of_a_record_whose_fields_are_numbered() {
    held(
        &[],
        HEAD,
        &[
            ("t : VR\nt = (z, s z)\n", ""),
            (
                "t : Id VR (z, s z) (record { 0 = z ; 1 = s z })\nt = refl\n",
                "",
            ),
            // (the print: both sides of the refusal are written as tuples)
            (
                "g : Id VR (record { 0 = z ; 1 = s z }) (record { 0 = z ; 1 = z })\ng = refl\n",
                "g: this `Prim.refl` lands at index `(0, 1)` (position 1) but the expected type `Id VR (0, 1) (0, 0)`",
            ),
            ("g : Prim.Id VR (0, 1) (0, 1)\ng = refl\n", ""),
            (
                "g : Id One (record { 0 = z }) (record { 0 = s z })\ng = refl\n",
                "g: this `Prim.refl` lands at index `record {0 = 0}` (position 1) but the expected type `Id One record {0 = 0} record {0 = 1}`",
            ),
            // (that print, read back)
            (
                "g : Prim.Id One record {0 = 0} record {0 = 0}\ng = refl\n",
                "",
            ),
            // (a part is read as the field's value is: where the field's type binds an implicit argument, as a definition's body)
            (
                "record IF : Type 1 where\n  pub 0 : {A : Type 0} → A → A\n  pub 1 : N\n\nb : IF\nb = (λ a. a, z)\n\nc : IF\nc = (λ {A} a. a, z)\n",
                "",
            ),
            (
                "record IF : Type 1 where\n  pub 0 : {A : Type 0} → A → A\n  pub 1 : N\n\ng : Prim.Id IF (λ {A} a. a, 0) (λ {A} a. a, 0)\ng = refl\n",
                "",
            ),
            (
                "t : VR\nt = (z, s z, z)\n",
                "t: this tuple has 3 components but its type has 2",
            ),
            (
                "record Swap : Type 0 where\n  pub 1 : N\n  pub 0 : N\n\nw : Id Swap (z, s z) (record { 0 = z ; 1 = s z })\nw = refl\n",
                "",
            ),
            (
                "record Mix : Type 0 where\n  pub 0 : N\n  pub f : N\n\nw : Mix\nw = (z, z)\n",
                "w: `Mix` is a declared record, built with `record { … }`, not a tuple",
            ),
        ],
    );
}

/// Three expectations. A record type with no name whose fields are `0`, `1`, … IS the `×` type, which is sugar for it.
#[test]
fn a_record_type_with_no_name_and_numbered_fields_is_the_product() {
    held(
        &[],
        HEAD,
        &[
            (
                "w : Id (Type 0) (record { 0 : N ; 1 : N }) (N × N)\nw = refl\n",
                "",
            ),
            (
                "w : Id (Type 0) (record { 0 : N ; 1 : N ; 2 : N }) (N × N × N)\nw = refl\n",
                "",
            ),
            (
                "w : Id (N × N) (z, s z) (record { 0 = z ; 1 = s z })\nw = refl\n",
                "",
            ),
            (
                "w : Id (record { 0 : N ; 1 : N }) (z, s z) (record { 1 = s z ; 0 = z })\nw = refl\n",
                "",
            ),
            // (its parts are opened as a declared record's numbered fields are)
            (
                "mod _ (p : N × N) where\n  open p use 0 as a, 1 as b\n  q : N\n  q = b\n",
                "",
            ),
        ],
    );
}

/// "a named record with numeric fields should be exactly like a normal nominal record, the field names just happen to be 0, 1, etc.": each text is checked twice, with the fields `x` and
/// `y` and with `0` and `1`, and fares alike. (Where a field's name would become a NAME, a numbered one is given one by `as`: in the list of an `open`, and on a `use` line.)
#[test]
fn a_record_with_numbered_fields_fares_as_one_with_named_fields() {
    // (each with whether it is accepted)
    let texts = [
        ("mk : R\nmk = record { ① = z ; ② = s z }\n", true),
        ("a : R → N\na v = v.① \n", true),
        ("a : R → N\na v = v.②\n", true),
        ("a : R → N\na = R.①\n", true),
        (
            "e : (v : R) → Id R v (record { ① = v.① ; ② = v.② })\ne v = refl\n",
            true,
        ),
        ("q : R → N\nq = λ record { ① = a ; ② = b }. a\n", true),
        (
            "q : R → N\nq v = let record { ① = a ; ② = b } = v in b\n",
            true,
        ),
        (
            "mod _ (v : R) where\n  open v use ① as a\n  q : N\n  q = a\n",
            true,
        ),
        (
            "mod _ (v : R) where\n  open v use ① as a, ② as b\n  q : N\n  q = b\n",
            true,
        ),
        // (❶, ❷: the mention of the field in a later field's type)
        (
            "record S : Type 0 where\n  ① : N\n  ② : Id N ❶ ❶\n  w : Id (Id N ❶ ❶) ❷ refl\n",
            true,
        ),
        (
            "t : Type 0\nt = record { ② : N ; ① : Id N ❷ z ; w : Id (Id N ❷ z) ❶ ❶ }\n",
            true,
        ),
        (
            "record S : Type 0 where\n  ① : R\n  ② : Id N ❶.① (❶).②\n",
            true,
        ),
        (
            "record S : Type 1 where\n  ① : {A : Type 0} → A → A\n  ② : Id N (❶ z) (❶ {A = N} z)\n",
            true,
        ),
        (
            "record S : Type 0 where\n  ① : R\n  open ① use ② as b\n  w : Id N b ❶.②\n",
            true,
        ),
        (
            "record S : Type 0 where\n  ① : N\n  w : record { ① : R ; v : Id N ❶.② z }\n",
            true,
        ),
        ("record S : Type 0 where\n  ① : Id N ❶ z\n", false),
        ("record S : Type 0 where\n  w : Id N ❶ z\n  ① : N\n", false),
        ("m : N\nm = ❶\n", false),
        ("m : R\nm = record { ① = z }\n", false),
        ("m : R\nm = record { ① = z ; ② = z ; ① = z }\n", false),
        ("m : R → N\nm v = v.nope\n", false),
        ("m : R → N\nm v = v.7\n", false),
        // (a field whose type binds an implicit argument: it is inserted behind the projection, alone and applied, and given by name)
        (
            "record F : Type 1 where\n  pub ① : {A : Type 0} → A → A\n\nf : F → N\nf v = v.① z\n",
            true,
        ),
        (
            "record F : Type 1 where\n  pub ① : {A : Type 0} → A → A\n\nf : F → N → N\nf v = v.① \n",
            true,
        ),
        (
            "record F : Type 1 where\n  pub ① : {A : Type 0} → A → A\n\nf : F → N\nf v = v.① {A = N} z\n",
            true,
        ),
        (
            "record F : Type 1 where\n  pub ① : {A : Type 0} → A → A\n\nf : F → N\nf v = v.① z\n",
            true,
        ),
        // (a family indexed by the record, and a function by cases on it)
        (
            "data D : R → Type 0 where\n  c : (a : N) → D (record { ① = a ; ② = s a })\n\nh : {v : R} → D v → N\nh (c a) = a\n",
            true,
        ),
        (
            "data D : R → Type 0 where\n  c : D (record { ① = z ; ② = s z })\n\ng : {v : R} → D v → N\ng c = z\n",
            true,
        ),
        (
            "record F : Type 1 where\n  pub ① : {A : Type 0} → A → A\n  pub ② : N\n\nf : F\nf = record { ① = λ a. a ; ② = z }\n",
            true,
        ),
        // (no name of a pattern is bound to such a field)
        (
            "record F : Type 1 where\n  pub ① : {A : Type 0} → A → A\n\nf : F → N\nf = λ record { ① = g }. g z\n",
            false,
        ),
        (
            "record F : Type 1 where\n  pub ① : {A : Type 0} → A → A\n\nf : F → N\nf = λ record { ① = _ }. z\n",
            true,
        ),
    ];
    let decl = "pub data N : Type 0 where\n  z : N\n  s : N → N\n\npub record R : Type 0 where\n  pub ① : N\n  pub ② : N\n\n";
    let with = |text: &str, one: &str, two: &str| {
        let mention = crate::names::written;
        (text.replace('①', one).replace('②', two))
            .replace('❶', &mention(one))
            .replace('❷', &mention(two))
    };
    let mut off = Vec::new();
    let all = texts.iter().map(|(t, ok)| (format!("{decl}{t}"), *ok));
    for (text, accepted) in all {
        let fares = |one: &str, two: &str| {
            let said = refused(&run_as(&[], "c.App", &with(&text, one, two)));
            // (the words name the fields: they are held up to that)
            (said.iter().map(|s| {
                s.replace(&*crate::names::written(one), one)
                    .replace(&format!("`{one}`"), "`①`")
                    .replace(&format!("`{two}`"), "`②`")
                    .replace(&format!(": {two}"), ": ②")
            }))
            .collect::<Vec<_>>()
        };
        let (named, numbered) = (fares("x", "y"), fares("0", "1"));
        if named != numbered || named.is_empty() != accepted {
            off.push(format!("{text}named: {named:#?}\nnumbered: {numbered:#?}"));
        }
    }
    assert!(off.is_empty(), "{}", off.join("\n\n"));
}

/// A label binds whatever its spelling: a later field's type mentions a numbered field in marks, `«0»`. The places of a `×` type bind nothing.
#[test]
fn a_later_field_mentions_a_numbered_one_in_marks() {
    held(
        &[],
        &format!("{HEAD}data P : N → Type 0 where\n  p : (n : N) → P n\n\n"),
        &[
            (
                "record R : Type 0 where\n  0 : N\n  ok : P «0»\n\na : R\na = record { 0 = z ; ok = p z }\n\nb : (v : R) → P v.0\nb v = v.ok\n",
                "",
            ),
            (
                "record R : Type 0 where\n  0 : N\n  1 : P «0»\n\na : R\na = (s z, p (s z))\n\nb : R → N\nb = λ record { 0 = n ; 1 = _ }. n\n",
                "",
            ),
            (
                "record R : Type 0 where\n  0 : N\n  1 : P «0»\n\na : R\na = (s z, p z)\n",
                "a: this `p` lands at index",
            ),
            (
                "w : Id (Type 0) (record { 0 : N ; 1 : P «0» }) ((n : N) × P n)\nw = refl\n",
                "",
            ),
            (
                "record R : Type 0 where\n  0 : N\n  f : N × P «0»\n\nb : (v : R) → P v.0\nb v = v.f.1\n",
                "",
            ),
            ("w : Type 0\nw = N × P «0»\n", "w: `«0»` is not in scope"),
            // (at the head of a dotted name the marks may be left out, as of `0x10.f`)
            (
                "record In : Type 0 where\n  a : N\n\nrecord R : Type 0 where\n  0 : In\n  e : Id N 0.a «0».a\n\nw : Type 0\nw = record { 0 : In ; e : Id N 0.a («0»).a }\n",
                "",
            ),
            (
                "record R («0» : N) : Type 0 where\n  0 : N\n",
                "R: `0` is a parameter of this record",
            ),
            // (as a label the number in marks is the number)
            (
                "record R : Type 0 where\n  «0» : N\n\na : R\na = record { «0» = z }\n\nb : R → N × N → N × N × N\nb v w = (v.«0», R.«0» v, w.«1»)\n",
                "",
            ),
            (
                "record R : Type 0 where\n  0 : N\n  «0» : N\n",
                "R: `0` is bound twice in one record",
            ),
        ],
    );
}

/// `«0»` is to `0` what `«data»` is to `data`: each text fares alike under the two names, and so do its goals.
#[test]
fn a_number_in_marks_is_a_name_as_a_reserved_word_is() {
    let head = format!("{HEAD}K : (A : Type 0) → A → Type 0\nK A a = A\n\n");
    for (text, admitted) in [
        ("d : N → N\nd = λ ①. ①\n", true),
        ("d : N → N\nd ① = s ①\n", true),
        ("d : (① : N) → Id N ① ①\nd n = refl\n", true),
        (
            "d : {① : N} → Id N ① z → N\nd {①} e = ①\n\ne : N\ne = d {① = z} refl\n",
            true,
        ),
        ("d : {① : N} → Id N ① z → N\nd = λ {① = n} e. n\n", true),
        ("d : N\nd = let ① = s z in ①\n", true),
        ("d : N × N → N\nd = λ (①, n). ①\n", true),
        (
            "d {①} : Type ① → Type ①\nd A = A\n\ne : Type 0\ne = d {0} N\n",
            true,
        ),
        ("d : (p : Path N z z) → Path N z z\nd p = λ ①. p ①\n", true),
        ("d : (① : 𝕀) → [ ① = 0 ∨ ① = 1 ] → N\nd i = z\n", true),
        ("record R (① : N) : Type 0 where\n  e : Id N ① ①\n", true),
        (
            "data D (① : N) : Type 0 where\n  c : (n : N) → Id N n ① → D ①\n",
            true,
        ),
        (
            "data D : Type 0 where\n  c : {① : N} → Id N ① z → D\n\nd : D → N\nd (c {①} e) = ①\n",
            true,
        ),
        ("mod _ (① : N) where\n  d : N\n  d = ①\n", true),
        ("d : (① : VR) → N\nd ① = ①.1\n", true),
        (
            "d : N → N\nd n = elim n as (λ ①. N) [ z ↦ z | s ① ↦ ① ]\n",
            true,
        ),
        ("① : N\n① = z\n\nd : Id N ① ①\nd = ?\n", true),
        (
            "data D : Type 0 where\n  ① : D\n\nd : D → Id D D.① ①\nd ① = ?\n",
            true,
        ),
        (
            "data ① : Type 0 where\n  c : ①\n\nd : ① → ①\nd c = ①.c\n",
            true,
        ),
        (
            "record ① : Type 0 where\n  f : N\n\nd : ① → N\nd = ①.f\n",
            true,
        ),
        ("d : N\nd = ①\n  where\n    ① : N\n    ① = z\n", true),
        (
            "mod _ (v : VR) where\n  open v use 0 as ①\n  d : Id N ① v.0\n  d = ?\n",
            true,
        ),
        ("d : N → N\nd ① = K\n", false),
        ("d : (① : N) → Id N ① z\nd ① = refl\n", false),
        ("d : N\nd = ①\n", false),
        ("d : (① : N) → K (Id N ① ①) refl\nd ① = ?\n", true),
        ("d : (① : N) → (N → N → N) → N\nd ① = λ ①. ?\n", true),
        ("d : {① : N} → Id N ① z → N\nd = ?\n", true),
        ("d : (① : N) → (n : N) × Id N n ①\nd ① = ?\n", true),
        ("d {①} : (A : Type ①) → A → A\nd A = ?\n", true),
        (
            "d : (p : Path N z z) (① : 𝕀) → Id N (p ①) (p ①)\nd p ① = ?\n",
            true,
        ),
    ] {
        let said = |name: &str| {
            let c = run_as(&[], "c.App", &format!("{head}{}", text.replace('①', name)));
            let goals = c.decls.iter().flat_map(|d| &d.goals);
            let goals = goals.map(|g| format!("{} ⊢ {}", g.context_text(), g.goal_text()));
            let said: Vec<String> = refused(&c).into_iter().chain(goals).collect();
            let bare = format!("{}'", name.trim_matches(['«', '»']));
            let alike = |line: &String| line.replace(name, "①").replace(&bare, "①'");
            (
                refused(&c).is_empty(),
                said.iter().map(alike).collect::<Vec<_>>(),
            )
        };
        assert_eq!(said("«data»").0, admitted, "{text}{:#?}", said("«data»"));
        for number in ["«0»", "«7»", "«07»", "«99999999999»"] {
            assert_eq!(said(number), said("«data»"), "{number}: {text}");
        }
    }
}

/// A number names a module and what a line brings in. A numbered field is opened under its number.
#[test]
fn a_number_names_a_module_and_what_a_line_brings() {
    let low = "from c.M use N, z\n\npub «4» : N\n«4» = z\n";
    let rows = [
        ("from c.M use N, z as «0»\n\na : N\na = «0»\n", ""),
        ("use c.M as «0»\n\na : «0».N\na = «0».z\n", ""),
        (
            "from c.M use N, z\n\n«0» : N\n«0» = z\n\na : N → Id N c.App.0 «0» → N\na n e = n\n",
            "",
        ),
        (
            "from c.M use N\nfrom c.«3» use «4»\n\na : N\na = «4»\n\nb : N\nb = c.3.4\n",
            "",
        ),
        (
            "from c.M use N, VR\n\nmod _ (v : VR) where\n  open v use 0\n  a : N\n  a = «0»\n",
            "",
        ),
        (
            "from c.M use N, VR\n\nrecord R : Type 0 where\n  f : VR\n  open f use *\n  e : Id N «0» f.0\n",
            "",
        ),
    ];
    held(&[("c.M", HEAD), ("c.3", low)], "", &rows);
}

/// The places of a product have no names: a clause that is proposed has a blank there, and a goal's line an `x`.
#[test]
fn a_products_place_is_proposed_as_a_blank() {
    let c = run_as(
        &[],
        "c.App",
        &format!("{HEAD}d : N × N → N\nd (z, z) = z\n"),
    );
    let said = c.decls.last().expect("d").errors[0].words().into_owned();
    assert!(said.contains("d (s _ , _) = …"), "{said}");
    let text = "d : (p : N × N) → Id N p.1 z → N\nd (a, _) r = ?\n";
    let c = run_as(&[], "c.App", &format!("{HEAD}{text}"));
    let context = c.decls.last().expect("d").goals[0].context_text();
    assert!(context.ends_with("r : Id N x 0"), "{context}");
}

/// Under a numbered label a goal's lines and forms show the field as a text mentions it, and each form, pasted at its hole, is admitted.
#[test]
fn a_goal_shows_a_numbered_field_by_its_mention() {
    let head = format!(
        "{HEAD}data P : N → Type 0 where\n  p : (n : N) → P n\n\nK : (A : Type 0) → A → Type 0\nK A a = A\n\n\
        abbrev G : N → Type 0\nG n = record {{ 0 : N ; g : P n ; h : P «0» }}\n\n"
    );
    for (text, context, goal) in [
        (
            "record w : Type 0 where\n  x : N\n  0 : N\n  1 : P «0»\n  ok : K (Id N x «0») ?\n",
            "x : N\n«0» : N\n«1» : P «0»",
            "Id N x «0»",
        ),
        (
            "w : Type 0\nw = record { 0 : N ; ok : K (P «0») ? }\n",
            "«0» : N",
            "P «0»",
        ),
        (
            "record w : Type 0 where\n  0 : N\n  ok : N × K (P «0») ?\n",
            "«0» : N\n_ : N",
            "P «0»",
        ),
        (
            "record w : Type 0 where\n  0 : N\n  f : record { 0 : VR ; g : K (P «0».1) ? }\n",
            "0' : N  (not in scope: a nearer `«0»` hides it; bind that one under another name)\n«0» : VR",
            "P «0».1",
        ),
        (
            "w : record { 1 : N ; 0 : P «1» } → N\nw = ?\n",
            "",
            "record {1 : N; 0 : P «1»} → N",
        ),
        (
            "w : record { 0 : N ; 1 : P «0» } → N\nw = ?\n",
            "",
            "((x : N) × P x) → N",
        ),
        // (an inner label of the same number would hide the outer one, and gives up its binder)
        (
            "record w : Type 0 where\n  0 : N\n  f : K (G «0») ?\n",
            "«0» : N",
            "G «0»  (computed: record {0 as 0' : N; g : P «0»; h : P 0'})",
        ),
        (
            "w : record { 0 : N ; f : G «0» } → N\nw = ?\n",
            "",
            "record {0 : N; f : G «0»} → N  (unfolded: record {0 : N; f : record {0 as 0' : N; g : P «0»; h : P 0'}} → N)",
        ),
    ] {
        let c = run_as(&[], "c.App", &format!("{head}{text}"));
        let w = c.decls.iter().find(|d| d.name == "w").expect("w");
        let shown = (w.goals[0].context_text(), w.goals[0].goal_text());
        assert_eq!((&*shown.0, &*shown.1), (context, goal), "{text}");
        let second =
            (goal.split_once("ed: ")).map(|(_, form)| form.strip_suffix(')').expect("closed"));
        for form in [goal.split("  (").next(), second].into_iter().flatten() {
            let filled = text.replace('?', &format!("(let again : ({form}) = ? in again)"));
            let said = refused(&run_as(&[], "c.App", &format!("{head}{filled}")));
