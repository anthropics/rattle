// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A private definition cannot show up in a definition whose body other modules can come to see (`scope/shown.rs`).

use crate::session::{CheckOptions, Checked, MemoryModules, Status, check_with};

/// What every text below begins with: a type, a private abstract definition `p`, a private `abbrev` `a`, and a `pub` abstract definition `q`.
const ABOVE: &str = "pub data N : Type 0 where\n  z : N\n  s : N → N\n\np : N\np = z\n\nabbrev a : N\na = z\n\npub q : N\nq = z\n\n";

/// A private `mutual` block of two functions.
const BLOCK: &str = "mutual\n  m1 : N → N\n  m1 z = z\n  m1 (s n) = m2 n\n\n  m2 : N → N\n  m2 z = z\n  m2 (s n) = m1 n\n\n";

fn checked(rest: &str) -> Checked {
    let text = format!("{ABOVE}{rest}");
    antt_terms::with_large_stack(move |stack| {
        let mut resolve = MemoryModules(Default::default());
        check_with(&text, "scratch.App", &mut resolve, CheckOptions::on(stack))
    })
}

/// Whether the declaration `name` is admitted, and the words of the errors on it.
fn said(c: &Checked, name: &str) -> (bool, Vec<String>) {
    let d = c.decls.iter().find(|d| d.name == name).expect("declared");
    (
        d.status == Status::Admitted,
        d.errors.iter().map(|e| e.words().into_owned()).collect(),
    )
}

/// The three findings as data (`crate::matter::scope`): every field of each. (The words, whole: the tests below.)
#[test]
fn the_refusals_are_findings() {
    use crate::matter::scope::{Finding, MarksThatShow, ShownDefinition, ShownItem};
    use crate::matter::{Matter, NamedItem};
    use crate::message::Since;
    /// The finding of the one error on `name`, the text at its place, and its code.
    fn found(rest: &str, name: &str) -> (String, &'static str, Finding) {
        let c = checked(rest);
        let d = c.decls.iter().find(|d| d.name == name).expect("declared");
        let [e] = &d.errors[..] else {
            panic!("{rest}: {:?}", d.errors)
        };
        let Some(matter @ Matter::Scope(finding)) = e.message.matter() else {
            panic!("no matter of the scope checker's: {}", e.words())
        };
        assert_eq!((matter.kind(), e.reclassed()), (e.kind.clone(), false));
        assert_eq!(e.message.since(), Since::Whole, "{rest}");
        let text = format!("{ABOVE}{rest}");
        (
            e.span.text(&text).to_string(),
            matter.code(),
            (**finding).clone(),
        )
    }
    /// (whole, the module that declares it, spelled)
    type Named<'a> = (Option<&'a str>, Option<&'a str>, &'a str);
    fn item(item: &NamedItem) -> Named<'_> {
        (item.whole(), item.module(), item.spelled())
    }
    /// each: (the item, the definition in whose body it stands)
    type Listed<'a> = Vec<(Named<'a>, Option<Named<'a>>)>;
    fn listed(items: &[ShownItem]) -> Listed<'_> {
        (items.iter())
            .map(|it| (item(&it.item), it.through.as_ref().map(item)))
            .collect()
    }
    /// (the name, which is being declared and so is held by its spelling; the marks; in a block)
    fn shown(d: &ShownDefinition) -> (Option<&str>, &str, &MarksThatShow, bool) {
        (d.name.whole(), d.name.spelled(), &d.marks, d.in_a_block)
    }
    let own = |name: &'static str, whole: &'static str| (Some(whole), Some("scratch.App"), name);

    // in a shown body: one name; two, each in the body of another definition; a block; what can be no `abbrev` and go on no line
    const TWO: &str = "p2 : N\np2 = z\n\nabbrev v1 : N\nv1 = p\n\nabbrev v2 : N\nv2 = p2\n\npub two : N → N → N\ntwo m n = m\n\nabbrev pub x : N\nx = two v1 v2\n";
    const IN_A_BLOCK: &str = "unfoldable mutual\n  pub f : N → N\n  f z = p\n  f (s n) = g n\n\n  g : N → N\n  g z = z\n  g (s n) = f n\n";
    const AN_AXIOM: &str = "axiom ax : N\n\nunfoldable abbrev pub x : N\nunfolding q\nx = s ax\n";
    // (a private constructor, which is told as its type; a private field of a `pub` record, whose whole name goes through the record)
    const A_CONSTRUCTOR: &str = "data S : Type 0 where\n  c : S\n\npub f : {A : Type 0} → A → N\nf _ = z\n\nabbrev pub x : N\nx = f c\n";
    const A_FIELD: &str =
        "pub record R : Type 0 where\n  g0 : N\n\nabbrev pub x : R → N\nx r = R.g0 r\n";
    for (rest, name, at, private, is, abbreviations, line) in [
        (
            "unfoldable pub x : N\nx = s p\n",
            "x",
            "p",
            vec![(own("p", "scratch.App.p"), None)],
            ("x", MarksThatShow::Unfoldable, false),
            true,
            true,
        ),
        (
            TWO,
            "x",
            "v1",
            vec![
                (own("p", "scratch.App.p"), Some(own("v1", "scratch.App.v1"))),
                (
                    own("p2", "scratch.App.p2"),
                    Some(own("v2", "scratch.App.v2")),
                ),
            ],
            ("x", MarksThatShow::Abbrev, false),
            true,
            false,
        ),
        (
            IN_A_BLOCK,
            "f",
            "p",
            vec![(own("p", "scratch.App.p"), None)],
            ("f", MarksThatShow::Unfoldable, true),
            true,
            true,
        ),
        (
            AN_AXIOM,
            "x",
            "ax",
            vec![(own("ax", "scratch.App.ax"), None)],
            ("x", MarksThatShow::Both, false),
            false,
            false,
        ),
        (
            A_CONSTRUCTOR,
            "x",
            "c",
            vec![(own("S", "scratch.App.S"), None)],
            ("x", MarksThatShow::Abbrev, false),
            false,
            false,
        ),
        (
            A_FIELD,
            "x",
            "R.g0",
            vec![(own("g0", "scratch.App.R.g0"), None)],
            ("x", MarksThatShow::Abbrev, false),
            false,
            false,
        ),
    ] {
        let (stands_at, code, finding) = found(rest, name);
        let Finding::PrivateInAShownBody {
            private: p,
            shown: d,
            may_be_abbreviations,
            may_go_on_the_line,
            ..
        } = &finding
        else {
            panic!("{finding:?}")
        };
        assert_eq!(
            (&*stands_at, code),
            (at, "private-name-in-a-body-that-other-modules-can-unfold"),
            "{rest}"
        );
        assert_eq!(listed(p), private, "{rest}");
        assert_eq!(shown(d), (None, is.0, &is.1, is.2), "{rest}");
        assert_eq!(
            (*may_be_abbreviations, *may_go_on_the_line),
            (abbreviations, line),
            "{rest}"
        );
    }

    // an `unfold … in`: in the body itself; in that of a private `abbrev`
    for (rest, at, opened, marks) in [
        (
            "abbrev pub x : N\nx = unfold q in s q\n",
            "q",
            vec![(own("q", "scratch.App.q"), None)],
            MarksThatShow::Abbrev,
        ),
        (
            "abbrev via : N\nvia = unfold p in p\n\nunfoldable pub x : N\nx = via\n",
            "via",
            vec![(
                own("p", "scratch.App.p"),
                Some(own("via", "scratch.App.via")),
            )],
            MarksThatShow::Unfoldable,
        ),
    ] {
        let (stands_at, code, finding) = found(rest, "x");
        let Finding::UnfoldInAShownBodyOpensMoreThanTheLine {
            opened: o,
            shown: d,
        } = &finding
        else {
            panic!("{finding:?}")
        };
        assert_eq!(
            (&*stands_at, code),
            (
                at,
                "unfold-in-a-body-that-other-modules-can-unfold-opens-more-than-its-line"
            ),
            "{rest}"
        );
        assert_eq!(listed(o), opened, "{rest}");
        assert_eq!(shown(d), (None, "x", &marks, false), "{rest}");
    }

    // in a `pub` signature: a definition; through a private `abbrev`; a private type of the same `mutual` block, which is no item yet
    const VC: &str = "pub data Vc : N → Type 0 where\n  vc : (n : N) → Vc n\n\n";
    const SIBLING: &str = "mutual\n  data A : Type 0 where\n    a0 : A\n\n  pub data B : Type 0 where\n    b0 : A → B\n";
    for (rest, name, at, private, abbreviations) in [
        (
            format!("{VC}pub x : Vc p\nx = vc _\n"),
            "x",
            "p",
            vec![(own("p", "scratch.App.p"), None)],
            true,
        ),
        (
            format!("{VC}abbrev via : N\nvia = s p\n\npub x : Vc via\nx = vc _\n"),
            "x",
            "via",
            vec![(
                own("p", "scratch.App.p"),
                Some(own("via", "scratch.App.via")),
            )],
            true,
        ),
        (
            SIBLING.to_string(),
            "B",
            "A",
            vec![((None, None, "A"), None)],
            false,
        ),
    ] {
        let (stands_at, code, finding) = found(&rest, name);
        let Finding::PrivateInAPublicSignature {
            private: p,
            declared,
            may_be_abbreviations,
            ..
        } = &finding
        else {
            panic!("{finding:?}")
        };
        assert_eq!(
            (&*stands_at, code),
            (at, "private-name-in-a-pub-signature"),
            "{rest}"
        );
        assert_eq!(listed(p), private, "{rest}");
        assert_eq!(item(declared), (None, None, name), "{rest}");
        assert_eq!(*may_be_abbreviations, abbreviations, "{rest}");
    }
}

/// Three sentences with a plural, a list or a block in them that no other test spells: whole, as `scope/shown.rs` said them before they were made of data.
#[test]
fn the_plurals_and_the_block_of_the_rarer_sentences() {
    const VC: &str = "pub data Vc : N → Type 0 where\n  vc : (n : N) → Vc n\n\n";
    const R: &str = "r : N\nr = z\n\n";
    for (rest, name, words) in [
        (
            format!("{VC}{R}abbrev via : N\nvia = s p\n\npub x : Vc r → Vc via\nx _ = vc _\n"),
            "x",
            "`r` and `p` are private and stand in the signature of `x`, which is `pub`, so other modules would meet names that they cannot write: mark each `pub` or `abbrev` (`p` stands in the body of `via`, which unfolds for them)",
        ),
        (
            format!("{R}abbrev via : N\nvia = unfold r p in p\n\nabbrev pub x : N\nx = via\n"),
            "x",
            "an `unfold … in` opens `r` and `p` and `x` is `abbrev pub`, so other modules would meet a stuck constant that they cannot write: define what you need in a `pub` definition of its own, with the `unfold … in` there, and use its name here; or name `r` and `p` on `x`'s `unfolding` line, and `x` unfolds only where those do; or take `abbrev` off `x` (the one for `r` stands in the body of `via`, the one for `p` in that of `via`, and those unfold for them)",
        ),
        (
            "unfoldable mutual\n  pub f : N → N\n  f z = unfold p in p\n  f (s n) = g n\n\n  g : N → N\n  g z = z\n  g (s n) = f n\n".to_string(),
            "f",
            "an `unfold … in` opens `p` and `f` is `pub` in an `unfoldable` `mutual` block, so other modules would meet a stuck constant that they cannot write: name it on the block's `unfolding` line",
        ),
    ] {
        let c = checked(&rest);
        assert!(c.stopped.is_none(), "{rest}: {:?}", c.stopped);
        assert_eq!(said(&c, name), (false, vec![words.to_string()]), "{rest}");
    }
}

/// What is refused, and the refusal's words whole: what is wrong, and the ways out that are open there.
#[test]
fn a_private_definition_in_a_shown_body_is_refused() {
    const MEET: &str = "so other modules would meet a name that they cannot write";
    for (rest, words) in [
        (
            "abbrev pub x : N\nx = s p\n".to_string(),
            format!("`p` is private and `x` is `abbrev pub`, {MEET}: mark `p` `pub` or `abbrev`, or take `abbrev` off `x`"),
        ),
        (
            "unfoldable pub x : N\nx = s p\n".to_string(),
            format!("`p` is private and `x` is `unfoldable pub`, {MEET}: mark `p` `pub` or `abbrev`, name it on `x`'s `unfolding` line, or take `unfoldable` off `x`"),
        ),
        // (an `abbrev` that has a line already can take the name on it)
        (
            "unfoldable abbrev pub x : N\nunfolding q\nx = s p\n".to_string(),
            format!("`p` is private and `x` is `unfoldable abbrev pub`, {MEET}: mark `p` `pub` or `abbrev`, name it on `x`'s `unfolding` line, or take `unfoldable` and `abbrev` off `x`"),
        ),
        (
            "abbrev pub x : N\nunfolding q\nx = s p\n".to_string(),
            format!("`p` is private and `x` is `abbrev pub`, {MEET}: mark `p` `pub` or `abbrev`, name it on `x`'s `unfolding` line, or take `abbrev` off `x`"),
        ),
        // (a private definition with a line of its own would not unfold everywhere as an `abbrev`; one in a block takes no mark)
        (
            "r : N\nunfolding q\nr = q\n\nabbrev pub x : N\nx = s r\n".to_string(),
            format!("`r` is private and `x` is `abbrev pub`, {MEET}: mark `r` `pub`, or take `abbrev` off `x`"),
        ),
        (
            format!("{BLOCK}abbrev pub x : N\nx = m2 z\n"),
            format!("`m2` is private and `x` is `abbrev pub`, {MEET}: mark `m2` `pub`, or take `abbrev` off `x`"),
        ),
        // (in a `where` block, which is part of the body: in a function's body, and in its type)
        (
            "abbrev pub x : N\nx = go\n  where\n    go : N\n    go = s p\n".to_string(),
            format!("`p` is private and `x` is `abbrev pub`, {MEET}: mark `p` `pub` or `abbrev`, or take `abbrev` off `x`"),
        ),
        (
            "pub data Vc : N → Type 0 where\n  vc : (n : N) → Vc n\n\nabbrev pub x : N\nx = z\n  where\n    go : Vc p → N\n    go w = z\n".to_string(),
            format!("`p` is private and `x` is `abbrev pub`, {MEET}: mark `p` `pub` or `abbrev`, or take `abbrev` off `x`"),
        ),
        // (in a clause of several)
        (
            "unfoldable pub x : N → N\nx z = z\nx (s n) = p\n".to_string(),
            format!("`p` is private and `x` is `unfoldable pub`, {MEET}: mark `p` `pub` or `abbrev`, name it on `x`'s `unfolding` line, or take `unfoldable` off `x`"),
        ),
        // (by its module's whole path, inside a `mod _` block)
        (
            "mod _ (k : N) where\n  pp : N\n  pp = k\n\n  abbrev pub x : N\n  x = scratch.App.pp z\n".to_string(),
            format!("`pp` is private and `x` is `abbrev pub`, {MEET}: mark `pp` `pub` or `abbrev`, or take `abbrev` off `x`"),
        ),
    ] {
        let c = checked(&rest);
        assert!(c.stopped.is_none(), "{rest}: {:?}", c.stopped);
        let (admitted, errors) = said(&c, "x");
        assert!(!admitted, "{rest}");
        assert_eq!(errors, [words], "{rest}");
        // (the private definition itself stands)
        assert!(said(&c, "p").0, "{rest}");
    }
}

/// What is allowed, and what the rule does not look at.
#[test]
fn what_a_shown_body_may_name() {
    for rest in [
        // (an `abbrev`; a `pub` definition)
        "abbrev pub x : N\nx = s a\n".to_string(),
        "abbrev pub x : N\nx = s q\n".to_string(),
        // (unfolded there: on the line; on the line of what is on the line)
        "unfoldable pub x : N\nunfolding p\nx = s p\n".to_string(),
        "r : N\nunfolding p\nr = p\n\nunfoldable pub x : N\nunfolding r\nx = s p\n".to_string(),
        // (to name one function of a `mutual` block is to unfold them all)
        format!("{BLOCK}unfoldable pub x : N\nunfolding m1\nx = m2 z\n"),
        // (no other module can come to see the body: the definition is abstract, or private)
        "pub x : N\nx = s p\n".to_string(),
        "abbrev x : N\nx = s p\n".to_string(),
        "unfoldable x : N\nx = s p\n".to_string(),
    ] {
        let c = checked(&rest);
        assert!(c.stopped.is_none(), "{rest}: {:?}", c.stopped);
        let (admitted, errors) = said(&c, "x");
        assert!(admitted, "{rest}: {errors:#?}");
    }
}

/// One refusal lists every private definition that the body names, each once, in the order of the text. It stands at the first.
#[test]
fn one_refusal_lists_them_all() {
    let c = checked(
        "p' : N\np' = z\n\ninfixl 6 ◌⊕◌\n◌⊕◌ : N → N → N\nm ⊕ n = m\n\nunfoldable pub x : N\nx = (p ⊕ p') ⊕ p\n",
    );
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    let (admitted, errors) = said(&c, "x");
    assert!(!admitted, "{errors:#?}");
    assert_eq!(
        errors,
        [
            "`p`, `◌⊕◌` and `p'` are private and `x` is `unfoldable pub`, so other modules would meet names that they cannot write: mark each `pub` or `abbrev`, name them on `x`'s `unfolding` line, or take `unfoldable` off `x`"
        ]
    );
}

/// What a print unfolds for an outsider is shown with the body: a private `abbrev` that the body names, and a definition that is unfolded there, private or not. Their
/// bodies are held to the rule too, and the refusal says in whose body the name stands.
#[test]
fn what_a_shown_body_unfolds_is_shown_with_it() {
    const MEET: &str = "so other modules would meet a name that they cannot write";
    for (rest, words) in [
        // (through a private `abbrev`; through two)
        (
            "abbrev via : N\nvia = s p\n\nabbrev pub x : N\nx = via\n",
            format!(
                "`p` is private and `x` is `abbrev pub`, {MEET}: mark `p` `pub` or `abbrev`, or take `abbrev` off `x` (`p` stands in the body of `via`, which unfolds for them)"
            ),
        ),
        (
            "abbrev far : N\nfar = s p\n\nabbrev via : N\nvia = far\n\nabbrev pub x : N\nx = via\n",
            format!(
                "`p` is private and `x` is `abbrev pub`, {MEET}: mark `p` `pub` or `abbrev`, or take `abbrev` off `x` (`p` stands in the body of `far`, which unfolds for them)"
            ),
        ),
        // (through a definition on the line: a private one, and a `pub` one that is abstract)
        (
            "r : N\nr = s p\n\nunfoldable pub x : N\nunfolding r\nx = r\n",
            format!(
                "`p` is private and `x` is `unfoldable pub`, {MEET}: mark `p` `pub` or `abbrev`, name it on `x`'s `unfolding` line, or take `unfoldable` off `x` (`p` stands in the body of `r`, which unfolds for them)"
            ),
        ),
        (
            "pub r : N\nr = s p\n\nunfoldable pub x : N\nunfolding r\nx = r\n",
            format!(
                "`p` is private and `x` is `unfoldable pub`, {MEET}: mark `p` `pub` or `abbrev`, name it on `x`'s `unfolding` line, or take `unfoldable` off `x` (`p` stands in the body of `r`, which unfolds for them)"
            ),
        ),
    ] {
        let c = checked(rest);
        assert!(c.stopped.is_none(), "{rest}: {:?}", c.stopped);
        assert_eq!(said(&c, "x"), (false, vec![words]), "{rest}");
    }
    // (a block that the body reaches by one member: the other member's body is gone through too)
    const PAIR: &str = "mutual\n  f : N → N\n  f z = z\n  f (s n) = g n\n\n  g : N → N\n  g z = p\n  g (s n) = f n\n\n";
    for (rest, words) in [
        (
            format!("abbrev {PAIR}abbrev pub x : N\nx = f (s z)\n"),
            format!("`p` is private and `x` is `abbrev pub`, {MEET}: mark `p` `pub` or `abbrev`, or take `abbrev` off `x` (`p` stands in the body of `g`, which unfolds for them)"),
        ),
        (
            format!("{PAIR}unfoldable pub x : N\nunfolding f\nx = f (s z)\n"),
            format!("`p` is private and `x` is `unfoldable pub`, {MEET}: mark `p` `pub` or `abbrev`, name it on `x`'s `unfolding` line, or take `unfoldable` off `x` (`p` stands in the body of `g`, which unfolds for them)"),
        ),
        // (two names in two bodies)
        (
            "p2 : N\np2 = z\n\nabbrev v1 : N\nv1 = p\n\nabbrev v2 : N\nv2 = p2\n\npub two : N → N → N\ntwo m n = m\n\nabbrev pub x : N\nx = two v1 v2\n".to_string(),
            "`p` and `p2` are private and `x` is `abbrev pub`, so other modules would meet names that they cannot write: mark each `pub` or `abbrev`, or take `abbrev` off `x` (`p` stands in the body of `v1`, `p2` in that of `v2`, and those unfold for them)".to_string(),
        ),
    ] {
        let c = checked(&rest);
        assert!(c.stopped.is_none(), "{rest}: {:?}", c.stopped);
        assert_eq!(said(&c, "x"), (false, vec![words]), "{rest}");
    }
    for rest in [
        // (the private `abbrev` names what is allowed; the line opens what it names; its own line does)
        "abbrev via : N\nvia = s a\n\nabbrev pub x : N\nx = via\n",
        "abbrev via : N\nvia = s p\n\nunfoldable pub x : N\nunfolding p\nx = via\n",
        "r : N\nunfolding p\nr = s p\n\nunfoldable pub x : N\nunfolding r\nx = r\n",
        // (a `pub` abstract definition that is not unfolded there shows nothing)
        "pub r : N\nr = s p\n\nabbrev pub x : N\nx = r\n",
    ] {
        let c = checked(rest);
        assert!(c.stopped.is_none(), "{rest}: {:?}", c.stopped);
        let (admitted, errors) = said(&c, "x");
        assert!(admitted, "{rest}: {errors:#?}");
    }
}

/// The verdict does not turn on the order in which an `abbrev` is met beneath different `unfold … in`s. What a line opens for other modules counts.
#[test]
fn what_a_line_opens_counts_and_the_order_of_names_does_not() {
    const TWO: &str = "r : N\nr = z\n\nabbrev g : N\ng = p\n\nabbrev u : N\nu = unfold p in g\n\nabbrev v : N\nv = unfold r in g\n\n\
                       pub o : N\no = p\n\nabbrev h : N\nh = o\n\nabbrev w : N\nw = unfold o in h\n\n\
                       pub data T : N → N → Type 0 where\n\n";
    for (ty, admitted) in [
        ("T h h", true),
        ("T u u", false),
        ("T u g", false),
        ("T g u", false),
        ("T u v", false),
        ("T v u", false),
        ("T w h", false),
        ("T h w", false),
    ] {
        let c = checked(&format!("{TWO}pub x : {ty} → N\nx _ = z\n"));
        assert_eq!(said(&c, "x").0, admitted, "{ty}");
        let signature = c.decls.last().expect("x").signature;
        assert_eq!(signature == crate::report::Signature::Admitted, admitted);
    }
    // (a shut `pub` definition is held where a line opens it for other modules)
    for (line, admitted) in [("o", false), ("o p", true)] {
        let c = checked(&format!(
            "{TWO}unfoldable pub y : N\nunfolding {line}\ny = z\n"
        ));
        assert_eq!(said(&c, "y").0, admitted, "{line}");
    }
}

/// The refusal names what each way out would ask for next, and behind that.
#[test]
fn what_the_ways_out_ask_for_next_is_told_at_once() {
    let text = "record In : Type 0 where\n  pub it : N\nrecord Out : Type 0 where\n  pub it : In\n\
        c : N\nc = z\nb : N\nb = s c\nof : Out → N\nof _ = b\nk : (Out → N) → N\nk _ = z\n";
    let body = checked(&format!(
        "{text}unfoldable pub x : N\nunfolding k\nx = k of\n"
    ));
    let next = "need it too: `Out`, `In`. If you unfold them, and then these in turn, you'll meet: `b`, `c`";
    assert!(
        said(&body, "x").1[0].ends_with(next),
        "{:?}",
        said(&body, "x")
    );
    let signature = checked(&format!("{text}pub y : Out → N\ny _ = z\n"));
    let said = said(&signature, "y").1;
    assert!(said[0].ends_with("these need it too: `In`"), "{said:?}");
}

/// Other modules see the signature of every `pub` declaration, and it is read with nothing unfolded. So it names nothing private but an `abbrev` with no line.
#[test]
fn a_pub_signature_names_nothing_private_that_stays_shut() {
    const VC: &str = "pub data Vc : N → Type 0 where\n  vc : (n : N) → Vc n\n\n";
    const MEET: &str = "so other modules would meet a name that they cannot write";
    for (rest, name, words) in [
        (
            "pub x : Vc p\nx = vc _\n",
            "x",
            format!(
                "`p` is private and stands in the signature of `x`, which is `pub`, {MEET}: mark `p` `pub` or `abbrev`"
            ),
        ),
        // (a name on the line is not unfolded in the signature)
        (
