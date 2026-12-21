// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What an error says is a list of typed parts, and `antt_syntax` spells it as
//! antt's own front ends print it.

use crate::message::{Message, Part, Place, antt_syntax, words};

#[test]
fn a_string_is_one_unsorted_part() {
    let literal = Message::from("a tuple needs a type here");
    let made = Message::from(String::from("a tuple needs a type here"));
    assert_eq!(literal, made);
    assert_eq!(
        literal.found(),
        [Part::Unsorted("a tuple needs a type here".into())]
    );
    assert_eq!(literal.advice(), None);
}

/// A place is a part of a message among the strings around it. antt's own words have its line and column, and another front end
/// writes the place its own way. A range is two places.
#[test]
fn a_place_is_a_part_among_the_words_around_it() {
    let src = "a\nbc d";
    let lines = crate::span::LineMap::new(src);
    let span = |start: u32, end: u32| crate::span::Span { start, end };
    let d = Place::new(src, &lines, span(5, 6));
    let said = Message::from(crate::m!["the hole at ", d, ", and so on"]);
    assert_eq!(said.to_string(), "the hole at 2:4, and so on");
    let theirs = antt_syntax::message_placing(&said, &|p| format!("byte {}", p.at().start));
    assert_eq!(theirs, "the hole at byte 5, and so on");
    // a range: the first place has all of it, and the second is empty, at its end; in the advice too
    let range = Place::range(src, &lines, span(2, 6));
    let [Part::Place(from), Part::Unsorted(dash), Part::Place(to)] = range.as_slice() else {
        panic!("{range:?}")
    };
    assert_eq!(
        (from.at(), dash.as_str(), to.at()),
        (span(2, 6), "–", span(6, 6))
    );
    let mut ranged = Message::from(range.clone());
    ranged.advise(crate::m!["look at ", d]);
    assert_eq!(ranged.to_string(), "2:1–2:5; look at 2:4");
    let theirs = antt_syntax::message_placing(&ranged, &|p| p.at().start.to_string());
    assert_eq!(theirs, "2–6; look at 5");
}

/// What `join`, `strip_prefix` and `is_empty` are for strings, for runs of parts.
#[test]
fn runs_of_parts_are_joined_stripped_and_asked_whether_they_are_empty() {
    use crate::message::Parts;
    let src = "ab";
    let place = Place::new(
        src,
        &crate::span::LineMap::new(src),
        crate::span::Span::new(1, 2),
    );
    let words = |parts: &Parts| antt_syntax::parts(parts.as_slice());
    let items = || {
        [
            crate::m!["x at ", place],
            Parts::from("y"),
            Parts::default(),
        ]
    };
    assert_eq!(words(&Parts::joined(items(), ", ")), "x at 1:2, y, ");
    assert_eq!(Parts::joined([], ", "), Parts::default());
    let clause = crate::m![" — here ", place];
    assert_eq!(
        clause.strip_prefix(" — ").as_ref().map(words).as_deref(),
        Some("here 1:2")
    );
    assert_eq!(clause.strip_prefix("; "), None);
    assert_eq!(Parts::from(place).strip_prefix(""), None);
    assert_eq!(Parts::default().strip_prefix(""), None);
    assert!(Parts::default().is_empty() && crate::m!["", String::new()].is_empty());
    assert!(!Parts::from(place).is_empty() && !Parts::from(" ").is_empty());
}

/// The places that a refusal's legend names ("introduced at 13:9") are parts of its message, with the ranges that the error's `related`
/// has. So a host that made the text from a file of its user's can print the refusal with places of that file
/// (`ElabError::words_placing`).
#[test]
fn a_place_that_a_legend_names_is_a_part_of_the_message() {
    use crate::elab::error::Related;
    const SRC: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Box (A : Type 0) : Type 0 where
  box : A → Box A

abbrev wantsBox : {A : Type 0} → Box A → ℕ
wantsBox b = zero

abbrev wrong : ℕ
wrong = wantsBox zero
";
    let e = super::with_large_stack(move |_| {
        let checked = crate::session::check_file(SRC, antt_terms::StackBudget::UNLIMITED);
        let wrong = (checked.decls.iter().find(|d| d.name == "wrong")).expect("declared");
        wrong.errors[0].clone()
    });
    let named: Vec<_> = (e.message.found().iter())
        .filter_map(|part| match part {
            Part::Place(place) => Some(place.at()),
            _ => None,
        })
        .collect();
    let related: Vec<_> = (e.related.iter())
        .filter_map(|r| match r {
            Related::Introduced { at, .. } => Some(*at),
            _ => None,
        })
        .collect();
    let [at] = named[..] else {
        panic!("{:?}", e.message)
    };
    assert_eq!(named, related, "{:?}", e.message);
    let (line, column) = crate::span::LineMap::new(SRC).line_col(SRC, at.start);
    let whose = "here `?0` is the implicit argument {A} of `wantsBox` (introduced at";
    let ours = format!("{whose} {line}:{column})");
    assert!(e.words().contains(&ours), "{}", e.words());
    let theirs = e.words_placing(&|place| format!("user.rs, byte {}", place.at().start));
    assert!(
        theirs.contains(&format!("{whose} user.rs, byte {})", at.start)),
        "{theirs}"
    );
    assert_eq!(
        theirs.replace(
            &format!("user.rs, byte {}", at.start),
            &format!("{line}:{column}")
        ),
        e.words()
    );
}

/// A refusal at a resource limit says where the elaborator was, in words such as "it was elaborating the text at 1:12–1:18". The two ends of that range
/// are parts of the message: the first has the whole range, and the second is empty and stands at its end.
#[test]
fn the_place_where_a_limit_was_met_is_a_part_of_the_message() {
    // (the λ needs the head form of its type, which needs all of `big 30`)
    let src = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nabbrev twofold : ℕ → ℕ\ntwofold zero = zero\ntwofold (suc n) = suc (suc (twofold n))\n\n\
               abbrev big : ℕ → ℕ\nbig zero = suc zero\nbig (suc n) = twofold (big n)\n\n\
               abbrev T : ℕ → Type 0\nT zero = ℕ → ℕ\nT (suc n) = T n\n\nf : ℕ\nf = let g : T (big 30) = λ x. x in zero\n";
    let limits = antt_terms::store::Limits::on(antt_terms::StackBudget::UNLIMITED);
    let options = crate::session::CheckOptions::under(limits.with_max_steps(50_000));
    let checked = crate::session::check_file_with(src, options);
    let e = &(checked.decls.iter().find(|d| d.name == "f"))
        .expect("f")
        .errors[0];
    let first = (e.message.found().iter()).position(|part| matches!(part, Part::Place(_)));
    let (before, from_there) = e.message.found().split_at(first.expect("a place"));
    let [Part::Place(from), Part::Unsorted(dash), Part::Place(to), ..] = from_there else {
        panic!("{:?}", e.message)
    };
    assert_eq!(
        (antt_syntax::parts(before).as_str(), dash.as_str()),
        ("in its elaboration (it was elaborating the text at ", "–")
    );
    let (whole, end) = (from.at(), to.at());
    assert!(whole.start < whole.end, "{whole:?}");
    assert_eq!((end.start, end.end), (whole.end, whole.end));
    let theirs = e.words_placing(&|place| format!("byte {}", place.at().start));
    let said = format!("the text at byte {}–byte {}", whole.start, whole.end);
    assert!(theirs.contains(&said), "{theirs}");
}

#[test]
fn words_put_around_what_was_found_leave_the_advice_last() {
    let mut said = Message::from("a tuple needs a type here");
    said.advise("use a typed `let`");
    said.prepend("in the proof given: ");
    said.append(" (checked late)");
    assert_eq!(
        said.finding(),
        "in the proof given: a tuple needs a type here (checked late)"
    );
    assert_eq!(
        said.to_string(),
        "in the proof given: a tuple needs a type here (checked late); use a typed `let`"
    );
}

#[test]
fn as_one_string_a_message_is_what_was_found_and_then_the_advice() {
    let mut said = Message::from("a tuple needs a type here");
    said.advise("use a typed `let`");
    let whole = "a tuple needs a type here; use a typed `let`";
    assert_eq!(said.to_string(), whole);
    assert_eq!(format!("{said}"), whole);
    assert_eq!(format!("{said:.7}"), "a tuple");
    assert_eq!(String::from(said), whole);
}

/// Which limits a message speaks of raising stands beside its words, not in them, whether it is noted before the advice or after.
#[test]
fn the_limits_that_a_message_speaks_of_raising_are_no_part_of_its_words() {
    use crate::message::{RunLimit, antt_syntax};
    let mut said = Message::from("stopped at the step limit");
    assert_eq!(said.raising().count(), 0);
    assert_eq!(antt_syntax::the_commands_flags(&said), "");
    said.speaks_of_raising(RunLimit::Memory);
    said.advise("split the proof");
    said.speaks_of_raising(RunLimit::Steps);
    said.speaks_of_raising(RunLimit::Steps);
    assert_eq!(
        said.to_string(),
        "stopped at the step limit; split the proof"
    );
    assert_eq!(
        said.raising().collect::<Vec<_>>(),
        [RunLimit::Steps, RunLimit::Memory]
    );
    assert_eq!(
        antt_syntax::the_commands_flags(&said),
        "; `--step-limit N` sets the step limit; `--memory-limit SIZE` sets the memory limit"
    );
}

#[test]
fn a_second_clause_about_the_print_follows_the_first() {
    let first = "as printed, the two types differ only where …: ";
    // the message begins with the first clause
    let mut begun = Message::from("expected type `A`");
    begun.prepend(Part::AsPrinted(first.into()));
    begun.add_as_printed(first, "unfolded, the two types are …");
    assert_eq!(
        begun.found(),
        [
            Part::AsPrinted("as printed, the two types differ only where …; ".into()),
            Part::AsPrinted("unfolded, the two types are …: ".into()),
            Part::Unsorted("expected type `A`".into()),
        ]
    );
    // no first clause in the message, `first` empty or not
    for first in ["", first] {
        let mut bare = Message::from("expected type `A`");
        bare.add_as_printed(first, "unfolded, the two types are …");
        assert_eq!(
            bare.finding(),
            "unfolded, the two types are …: expected type `A`"
        );
    }
    // words stand before the first clause
    let mut wrapped = Message::from("expected type `A`");
    wrapped.prepend(Part::AsPrinted(first.into()));
    wrapped.prepend("in the proof given: ");
    wrapped.add_as_printed(first, "unfolded, the two types are …");
    assert_eq!(
        wrapped.finding(),
        format!("unfolded, the two types are …: in the proof given: {first}expected type `A`")
    );
}

#[test]
fn a_front_ends_own_words_are_words() {
    let own = Message::from(words(String::from("no such field")));
    assert_eq!(own.found(), [Part::Words("no such field".into())]);
    assert_eq!(own.to_string(), "no such field");
}

/// The error that `wrong = g f` raises: a mismatch of two function types.
fn a_mismatch() -> crate::elab::error::ElabError {
    const SRC: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Bit : Type 0 where
  b0 : Bit
  b1 : Bit

abbrev f : ℕ → Bit
f n = b0

abbrev g : (ℕ → ℕ) → ℕ
g h = zero

abbrev wrong : ℕ
wrong = g f
";
    super::with_large_stack(move |_| {
        let checked = crate::session::check_file(SRC, antt_terms::StackBudget::UNLIMITED);
        let wrong = (checked.decls.iter().find(|d| d.name == "wrong")).expect("declared");
        wrong.errors[0].clone()
    })
}

#[test]
fn a_mismatch_holds_its_two_types_as_terms() {
    let e = a_mismatch();
    let [before, expected, between, actual, ..] = e.message.found() else {
        panic!("{:?}", e.message)
    };
    assert_eq!(
        (before, between),
        (
            &Part::Unsorted("expected type `".into()),
            &Part::Unsorted("`, but this has type `".into())
        )
    );
    assert!(matches!(expected, Part::Term(_)) && matches!(actual, Part::Term(_)));
    assert_eq!(
        (expected.print().into_text(), actual.print().into_text()),
        ("ℕ → ℕ".to_string(), "ℕ → Bit".to_string())
    );
    assert!(
        (e.words()).starts_with("expected type `ℕ → ℕ`, but this has type `ℕ → Bit`"),
        "{}",
        e.words()
    );
}

#[test]
fn another_front_end_can_spell_the_terms_its_own_way() {
    use antt_text::show::{Node, NodeId, Term};
    // (enough of a printer for these two types: `->` for antt's `→`)
    fn spell(t: &Term, n: NodeId) -> String {
        match t.node(n) {
            Node::Pi(None, a, b) => format!("{} -> {}", spell(t, *a), spell(t, *b)),
            Node::DataTy(sort, _) => sort.name.to_string(),
            other => panic!("{other:?}"),
        }
    }
    let said: String = (a_mismatch().message.found().iter())
        .map(|part| match part {
            Part::Term(t) => spell(t, t.root()),
            other => other.print().into_text(),
        })
        .collect();
    // (a name in the data is the kernel's, whole: how much of it to write is the front end's choice too)
    let (n, bit) = (super::own("ℕ"), super::own("Bit"));
    let expected = format!("expected type `{n} -> {n}`, but this has type `{n} -> {bit}`");
    assert!(said.starts_with(&expected), "{said}");
}

/// The kernel refuses a data declaration at the admitting call, and nothing holds the declaration afterward. Its
/// refusal names the declaration's own constructors all the same: it brings them along
/// (`antt_terms::published::Showing::of`). This is the elaborator's road, a copy over `Globals::showing` after `add_data`;
/// antt-text's test of the same sentence goes over a pool worker's `last_check`.
#[test]
fn a_refused_data_declarations_own_constructors_are_named() {
    let src =
        "data T : Type 0 where\n  a : T\n  b : T\n  sq : (i j : 𝕀) → T [ i = 0 ↦ a | j = 0 ↦ b ]\n";
    let said = antt_terms::with_large_stack(move |_| {
        let checked = crate::session::check_file(src, antt_terms::StackBudget::UNLIMITED);
        let refused = checked.decls.iter().find(|d| d.name == "T").expect("T");
        assert_eq!(refused.status, crate::session::Status::Rejected);
        refused.errors[0].words().into_owned()
    });
    // (each as it is written in its module, where its whole name cannot be written)
    assert!(said.contains("`a` versus `b` there"), "{said}");
}

/// Two faces that differ only in an implicit argument which no text can write are told apart all the same: what is left out elsewhere is written here, though it does not paste. (A
/// path's end computes to a parameter that a field hides.) And a field that the text leaves unnamed takes no name from a parameter: `c x`, not `c x'`.
#[test]
fn two_faces_are_told_apart_and_an_unnamed_field_hides_nothing() {
    let said = |text: &str| {
        let src = format!(
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata Is : ℕ → Type 0 where\n  is : (m : ℕ) → Is m\n\n\
             pk : {{k : ℕ}} → Is k\npk {{k}} = is k\n\nwi : {{k : ℕ}} → Is k → ℕ\nwi z = zero\n\n{text}"
        );
        antt_terms::with_large_stack(move |_| {
            let checked = crate::session::check_file(&src, antt_terms::StackBudget::UNLIMITED);
            let refused = checked.decls.iter().find(|d| d.name == "U").expect("U");
            refused.errors[0].words().into_owned()
        })
    };
    let apart = said(
        "data U {n : ℕ} (x : Is n) {m : ℕ} (x2 : Is m) : Type 0 where\n  e : U x x2\n  c : ℕ → U x x2\n  \
         sq : (y : Path ℕ n m) → (n m : ℕ) → (i j : 𝕀) → U x x2 [ i = 0 ↦ c (wi (pk {k = y 0})) | j = 0 ↦ c (wi (pk {k = y 1})) ]\n",
    );
    assert!(
        apart.contains("`c (wi {k = n'} (pk {k = n'}))` versus `c (wi {k = m'} (pk {k = m'}))`"),
        "{apart}"
    );
    // (so too where the two read unlike for another reason, here a bound name)
    let under_binders = said(
        "data U {n : ℕ} (x : Is n) {m : ℕ} (x2 : Is m) : Type 0 where\n  e : U x x2\n  c2 : (ℕ → ℕ) → U x x2\n  \
         sq : (y : Path ℕ n m) → (n m : ℕ) → (i j : 𝕀) → U x x2 [ i = 0 ↦ c2 (λ a. wi (pk {k = y 0})) | j = 0 ↦ c2 (λ b. wi (pk {k = y 1})) ]\n",
    );
    assert!(
        under_binders.contains("{k = n'}") && under_binders.contains("{k = m'}"),
        "{under_binders}"
    );
    let unnamed = said(
        "data U (x : ℕ) : Type 0 where\n  e : U x\n  c : ℕ → U x\n  sq : ℕ → (i j : 𝕀) → U x [ i = 0 ↦ c x | j = 0 ↦ e ]\n",
    );
    assert!(unnamed.contains("`c x` versus `e`"), "{unnamed}");
}

/// A boundary's refusal names its face by the dimensions that the text binds. Where the text binds one as `_`, the face shows a name that nothing binds, `x = 0`, and the refusal
/// says so, in words and as data. The face's variables are named as the two terms' are, which may stand beneath further
/// binders: in `λ _ x. suc x` the dimension gives way to the text's `x`. Of a dimension that the text names nothing is said.
#[test]
fn a_boundarys_refusal_says_that_its_face_shows_a_dimension_that_the_text_leaves_unnamed() {
    // the refusal's words, and the names that its data list as not in scope
    let said = |text: &str| {
        let src = format!(
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata S¹ : Type 0 where\n  base : S¹\n  \
             loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]\n\n{text}"
        );
        antt_terms::with_large_stack(move |_| {
            let checked = crate::session::check_file(&src, antt_terms::StackBudget::UNLIMITED);
            let refused = checked.decls.iter().find(|d| d.name == "p").expect("p");
            let listed: Vec<String> = (refused.errors[0].related.iter())
                .filter_map(|related| match related {
                    crate::elab::error::Related::NotInScope { name, .. } => Some(name.clone()),
                    _ => None,
                })
                .collect();
            (refused.errors[0].words().into_owned(), listed)
        })
    };
    for (text, shown, told) in [
        // a λ at a path; beside a variable `x` of the text's; the first of two dimensions; a clause's own pattern
        (
            "p : Path ℕ zero (suc zero)\np = λ _. suc zero\n",
            "on the face `x = 0` this λ's body is `1`",
            &["x"][..],
        ),
        (
            "p : (x : ℕ) → Path ℕ x (suc x)\np x = λ _. suc x\n",
            "on the face `x' = 0` this λ's body is `suc x`",
            &["x'"],
        ),
        (
            "p : (i j : 𝕀) → ℕ [ i = 0 ↦ zero | j = 0 ↦ zero ]\np = λ _ j. suc zero\n",
            "on the face `x = 0`",
            &["x"],
        ),
        (
            "p : (i : 𝕀) → ℕ [ i = 0 ↦ zero ]\np _ = suc zero\n",
            "on the face `x = 0` this clause's body is `1`",
            &["x"],
        ),
        // beneath further binders: one that the text names `x`; two dimensions and a face between them; a second `_`
        (
            "p : Path (ℕ → ℕ) (λ n. n) (λ n. suc n)\np = λ _ x. suc x\n",
            "on the face `x' = 0` this λ's body is `suc x`, but the extension (path) type requires `x`",
            &["x'"],
        ),
        (
            "p : (f : 𝕀 → ℕ → ℕ) (i j : 𝕀) → (ℕ → ℕ) [ i = j ↦ f j ]\np f = λ _ _ x. suc x\n",
            "on the face `x' = x''` this λ's body is `suc x`, but the extension (path) type requires `f x' x`",
            &["x'", "x''"],
        ),
        (
            "p : Path ((x : ℕ) → ℕ) (λ n. n) (λ n. suc n)\np = λ _ _. suc zero\n",
            "on the face `x' = 0` this λ's body is `1`, but the extension (path) type requires `x`",
            &["x'", "x"],
        ),
        // a path constructor's case whose sides are moved to the clause's body, beside an argument that the clause names `i`
        (
            "p : S¹ → ℕ → ℕ\np base n = n\np (loop _) i = suc i\n",
            "on the face `i' = 0` the case `p (loop i') i` gives `suc i`",
            &["i'"],
        ),
        // a term against a subtype's face; a part of a system against an earlier part
        (
            "p : (i : 𝕀) → (ℕ [ i = 0 ↦ zero ])\np _ = suc zero\n",
            "on the face `i = 0` this term is `1`",
            &["i"],
        ),
        (
            "p : (i j : 𝕀) → [ i = 0 ∨ j = 0 ] → ℕ\np _ j = [ 0 = 0 ↦ zero | 0 = 0 ↦ suc zero ]\n",
            "where `i = 0` this face is `1`",
            &["i"],
        ),
        // named
        (
            "p : Path ℕ zero (suc zero)\np = λ i. suc zero\n",
            "on the face `i = 0`",
            &[],
        ),
        // a path constructor's case whose sides name no dimension: the face and the case's label do
        (
            "p : S¹ → ℕ\np base = zero\np (loop _) = suc zero\n",
            "on the face `i = 0` the case `p (loop i)` gives `1`",
            &["i"],
        ),
    ] {
        let (words, listed) = said(text);
        assert!(words.contains(shown), "{words}");
        assert_eq!(listed, told, "{words}");
        let names: Vec<String> = told.iter().map(|name| format!("`{name}`")).collect();
        let sentence = match told.len() {
            0 => "not in scope here".to_string(),
            1 => format!("{} is not in scope here", names[0]),
            _ => format!("{} are not in scope here", names.join(", ")),
        };
        assert_eq!(
            words.matches(&sentence).count(),
            told.len().min(1),
            "{words}"
        );
    }
    // What to do about it fits a binder that is written `_`: a dimension is never implicit, and `{name = …}` is refused for one. (The text starts at line 9.)
    let (one, _) = said("p : Path ℕ zero (suc zero)\np = λ _. suc zero\n");
    assert!(
        one.contains("does not paste back as it stands: the text binds it as `_`, at 10:7; write a name there first"),
        "{one}"
    );
    let (two, _) = said("p : Path ((x : ℕ) → ℕ) (λ n. n) (λ n. suc n)\np = λ _ _. suc zero\n");
    assert!(
        two.contains("the text binds them as `_`, at 10:7 and 10:9; write names there first"),
        "{two}"
    );
    for words in [one, two] {
        assert!(!words.contains("{name = …}"), "{words}");
    }
}

/// Which variables a refusal tells of as bound by a `_` of the text's, and where: a clause's, and a field's in a
/// constructor's pattern, however deep, and in a case of `elim e as … [ … ]`. An implicit argument that the clause passes over keeps the sentence whose advice fits it, after the other.
#[test]
fn a_refusal_tells_where_the_text_binds_as_a_blank_what_it_shows() {
    let said = |text: &str| {
        let src = format!(
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata P : ℕ → Type 0 where\n  mk : (n : ℕ) → P n\n\n\
             abbrev idP : (n : ℕ) → P n\nidP n = mk n\n\n{text}"
        );
        antt_terms::with_large_stack(move |_| {
            let checked = crate::session::check_file(&src, antt_terms::StackBudget::UNLIMITED);
            let refused = checked.decls.iter().find(|d| d.name == "t").expect("t");
            refused.errors[0].words().into_owned()
        })
    };
    // (the text starts at line 11)
    let new = |at: &str| format!("the text binds it as `_`, at {at}; write a name there first");
    let old = "name it there first: `{name = …}`";
    for (text, at) in [
        ("t : (n : ℕ) → P (suc n)\nt _ = idP zero\n", "12:3"),
        (
            "t : (n : ℕ) → P n\nt zero = idP zero\nt (suc _) = idP zero\n",
            "13:8",
        ),
        (
            "t : (n : ℕ) → P n\nt zero = idP zero\nt (suc zero) = idP (suc zero)\nt (suc (suc _)) = idP zero\n",
            "14:13",
        ),
        (
            "t : (n : ℕ) → P n\nt n = elim n as (λ k. P k) [ zero ↦ idP zero | suc _ ↦ idP zero ]\n",
            "12:52",
        ),
    ] {
        let words = said(text);
        assert!(words.contains(&new(at)), "{words}");
        assert!(!words.contains(old), "{words}");
    }
    let words = said("t : {n : ℕ} → P (suc n)\nt = idP zero\n");
    assert!(
        words.contains(old) && !words.contains("binds it as"),
        "{words}"
    );
    let both = said(
        "data Q : ℕ → ℕ → Type 0 where\n  q : (a b : ℕ) → Q a b\n\nabbrev idQ : (a b : ℕ) → Q a b\nidQ a b = q a b\n\nt : {n : ℕ} → (m : ℕ) → Q n m\nt _ = idQ zero zero\n",
    );
    let (first, second) = (both.find(&new("18:3")), both.find(old));
    assert!(first.is_some() && first < second, "{both}");
}

/// A refusal of the kernel's that shows a variable which the declaration's own text hides says so: no text names it where the refusal stands, so what is shown does not paste
/// back. It says nothing of a variable that the print leaves out, or that the text can write.
#[test]
fn a_refusal_of_the_kernels_says_which_variables_the_text_hides() {
    let said = |text: &str| {
        let src = format!(
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata P : ℕ → Type 0 where\n  p : (n : ℕ) → P n\n\n\
             pick : {{k : ℕ}} → P k → ℕ\npick z = zero\n\n{text}"
        );
        antt_terms::with_large_stack(move |_| {
            let checked = crate::session::check_file(&src, antt_terms::StackBudget::UNLIMITED);
            let refused = checked.decls.iter().find(|d| d.name == "U").expect("U");
            refused.errors[0].words().into_owned()
        })
    };
    // two parameters that two fields hide, reached through a path's ends
    let both = said(
        "data U {n : ℕ} (x : P n) {m : ℕ} (x2 : P m) : Type 0 where\n  e : U x x2\n  c : ℕ → U x x2\n  \
         sq : (y : Path ℕ n m) → (n m : ℕ) → (i j : 𝕀) → U x x2 [ i = 0 ↦ c (pick (p (y 0))) | j = 0 ↦ c (pick (p (y 1))) ]\n",
    );
    assert!(both.contains("(p n'))` versus"), "{both}");
    for name in ["n", "m"] {
        let sentence = format!(
            "`{name}'` is the `{name}` that is bound further out, which a nearer `{name}` hides here, so what is shown does not paste back as it stands"
        );
        assert_eq!(both.matches(&sentence).count(), 1, "{both}");
    }
    // one variable in both faces is told of once
    let twice = said(
        "data U {n : ℕ} (x : P n) : Type 0 where\n  e : U x\n  c : ℕ → U x\n  \
         sq : (y : Path ℕ n n) → (n : ℕ) → (i j : 𝕀) → U x [ i = 0 ↦ c (pick (p (y 0))) | j = 0 ↦ c (suc (pick (p (y 1)))) ]\n",
    );
    assert_eq!(
        twice
            .matches("`n'` is the `n` that is bound further out")
            .count(),
        1,
        "{twice}"
    );
    // A face wants an implicit field of the declaration's own constructor given. So the field is written, and the hidden variable in it is told of, for a path constructor as for a
    // point constructor: left out, what is shown would draw `ImplicitRequired` when pasted, even after the advice is taken.
    for (constructor, first, second, shown) in [
        (
            "pc : {k : ℕ} → P k → (i : 𝕀) → U x [ i = 0 ↦ e | i = 1 ↦ e ]",
            "pc {k = y 0} x l",
            "pc {k = zero} (p zero) l",
            "`pc {k = n'} x l` versus",
        ),
        (
            "cc : {k : ℕ} → P k → U x",
            "cc {k = y 0} x",
            "cc {k = zero} (p zero)",
            "`cc {k = n'} x` versus",
        ),
    ] {
        let field = said(&format!(
            "data U {{n : ℕ}} (x : P n) : Type 0 where\n  e : U x\n  {constructor}\n  \
             sq : (y : Path ℕ n n) → (n : ℕ) → (i j l : 𝕀) → U x [ i = 0 ↦ {first} | j = 0 ↦ {second} ]\n",
        ));
        assert!(field.contains(shown), "{field}");
        assert_eq!(
            field
                .matches("`n'` is the `n` that is bound further out")
                .count(),
            1,
            "{field}"
        );
    }
    // a path constructor of an EARLIER data type may leave its field out in a face, so there it is still left out, and nothing is said
    let earlier = said(
        "data W {n : ℕ} (x : P n) : Type 0 where\n  ev : W x\n  pv : {k : ℕ} → P k → (i : 𝕀) → W x [ i = 0 ↦ ev | i = 1 ↦ ev ]\n\n\
         data U {n : ℕ} (x : P n) : Type 0 where\n  e : U x\n  cv : W x → U x\n  \
         sq : (y : Path ℕ n n) → (n : ℕ) → (i j l : 𝕀) → U x [ i = 0 ↦ cv (pv {k = y 0} x l) | j = 0 ↦ cv (pv {k = zero} (p zero) l) ]\n",
    );
    assert!(earlier.contains("`cv (pv x l)` versus"), "{earlier}");
    assert!(!earlier.contains("does not paste back"), "{earlier}");
    // a parameter `n'` that nothing hides keeps its name beside two fields `n`, and nothing is said of it
    let primed = said(
        "data U {n' : ℕ} (x : P n') : Type 0 where\n  e : U x\n  c : ℕ → U x\n  \
         sq : (y : Path ℕ n' n') → (n : ℕ) → (n : ℕ) → (i j : 𝕀) → U x [ i = 0 ↦ c (pick (p (y 0))) | j = 0 ↦ e ]\n",
    );
    assert!(primed.contains("(p n'))` versus `e`"), "{primed}");
    assert!(!primed.contains("does not paste back"), "{primed}");
    // the hidden parameter stands only where the print leaves it out; and nothing is hidden, beside a field that the text leaves unnamed
    for text in [
        "data U {n : ℕ} (x : P n) : Type 0 where\n  e : U x\n  c : ℕ → U x\n  \
         sq : (n : ℕ) → (i j : 𝕀) → U x [ i = 0 ↦ c (pick x) | j = 0 ↦ e ]\n",
        "data U (x : ℕ) : Type 0 where\n  e : U x\n  c : ℕ → U x\n  sq : ℕ → (i j : 𝕀) → U x [ i = 0 ↦ c x | j = 0 ↦ e ]\n",
    ] {
        let words = said(text);
        assert!(words.contains("versus `e`"), "{words}");
        assert!(!words.contains("does not paste back"), "{words}");
    }
}

/// What the kernel shows of two faces that disagree can be written in a face. antt reads a face by a grammar of its own: a composition stands there without its
/// type, which elsewhere a full print writes in a `let`. A field that is spelled like a parameter keeps its name, by which the face
/// writes it, and an implicit argument that would show the parameter is left out. Each text is checked again with what was shown for its first face in that face's place, and says
/// the same.
#[test]
fn what_is_shown_of_a_refused_face_is_read_in_a_face() {
    let said = |text: String| {
        let src = format!(
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata P : ℕ → Type 0 where\n  p : (n : ℕ) → P n\n\n{text}"
        );
        antt_terms::with_large_stack(move |_| {
            let checked = crate::session::check_file(&src, antt_terms::StackBudget::UNLIMITED);
            let refused = checked.decls.iter().find(|d| d.name == "U").expect("U");
            refused.errors[0].words().into_owned()
        })
    };
    // the declaration, with `#` for its first face; that face as written; the two faces as shown
    for (declared, written, shown) in [
        (
            "data U {n : ℕ} (x : P n) : Type 0 where\n  e : U x\n  f : U x\n  sq : (i j : 𝕀) → U x [ i = 0 ↦ # | j = 0 ↦ f ]\n",
            "hcom 0 1 e [ ]",
            "`hcom 0 1 e [ ]` versus `f` there",
        ),
        (
            "data U {n : ℕ} (x : P n) : Type 0 where\n  e : U x\n  f : U x\n  c : {m : ℕ} → P m → U x\n  \
             sq : (i j : 𝕀) → U x [ i = 0 ↦ # | j = 0 ↦ f ]\n",
            "hcom 0 1 (hcom 1 0 (c {m = n} x) [ ]) [ ]",
            "`hcom 0 1 (hcom 1 0 (c {m = n} x) [ ]) [ ]` versus `f` there",
        ),
        (
            "data U {n : ℕ} (x : P n) : Type 0 where\n  e : U x\n  f : ℕ → U x\n  sq : (n : ℕ) → (i j : 𝕀) → U x [ i = 0 ↦ # | j = 0 ↦ e ]\n",
            "hcom 0 1 (f n) [ ]",
            "`hcom 0 1 (f n) [ ]` versus `e` there",
        ),
        // (a block's variable is hidden by the field likewise)
        (
            "mod _ {n : ℕ} (w : P n) where\n  data U {m : ℕ} (x : P m) : Type 0 where\n    e : U x\n    f : ℕ → U x\n    \
             sq : (n : ℕ) → (i j : 𝕀) → U x [ i = 0 ↦ # | j = 0 ↦ e ]\n",
            "hcom 0 1 (f n) [ ]",
            "`hcom 0 1 (f n) [ ]` versus `e` there",
        ),
        // (An implicit parameter of the declaration's own type is written as one, though no row tells of it yet. Inside a block the type is written without the block's
        // variables, and the positions are counted past them.)
        (
            "data U {n : ℕ} (x : P n) : ℕ → Type 0 where\n  e : U x zero\n  f : U x zero\n  \
             sq : (i j : 𝕀) → U x zero [ i = 0 ↦ # | j = 0 ↦ f ]\n",
            "fcoe 0 1 (z. U x zero) e",
            "`fcoe 0 1 (z. U {n = n} x 0) e` versus `f` there",
        ),
        (
            "mod _ {k : ℕ} (w : P k) where\n  data U {n : ℕ} (x : P n) : ℕ → Type 0 where\n    e : U x zero\n    f : U x zero\n    \
             sq : (i j : 𝕀) → U x zero [ i = 0 ↦ # | j = 0 ↦ f ]\n",
            "fcoe 0 1 (z. U x zero) e",
            "`fcoe 0 1 (z. U {n = n} x 0) e` versus `f` there",
        ),
        // (An implicit parameter that a field hides has no name in the face. So it is left out, though the print is a full one, and antt fills it in.)
        (
            "data U {n : ℕ} (x : P n) : ℕ → Type 0 where\n  e : U x zero\n  f : ℕ → U x zero\n  \
             sq : (n : ℕ) → (i j : 𝕀) → U x zero [ i = 0 ↦ # | j = 0 ↦ e ]\n",
            "fcoe 0 1 (z. U x zero) (f n)",
            "`fcoe 0 1 (z. U x 0) (f n)` versus `e` there",
        ),
        (
            "data U {n : ℕ} (x : P n) {m : ℕ} (y : P m) : ℕ → Type 0 where\n  e : U x y zero\n  f : ℕ → U x y zero\n  \
             sq : (n : ℕ) → (i j : 𝕀) → U x y zero [ i = 0 ↦ # | j = 0 ↦ e ]\n",
            "fcoe 0 1 (z. U x y zero) (f n)",
            "`fcoe 0 1 (z. U x {m = m} y 0) (f n)` versus `e` there",
        ),
        // (so too one that the argument after it tells, here a call, which a print that is not full leaves out for that reason)
        (
            "abbrev same : {k : ℕ} → P k → P k\nsame z = z\n\npick : {k : ℕ} → P k → ℕ\npick z = zero\n\n\
             data U {n : ℕ} (x : P n) : Type 0 where\n  e : U x\n  c : ℕ → U x\n  sq : (n : ℕ) → (i j : 𝕀) → U x [ i = 0 ↦ # | j = 0 ↦ e ]\n",
            "c (pick (same x))",
            "`c (pick (same x))` versus `e` there",
        ),
        // (What stands in a field of another type is a term like any other: there `coe` is read, and is shown as what it computes to.)
        (
            "data U (q : Path ℕ zero (suc zero)) (a : P zero) : Type 0 where\n  e : U q a\n  c : P (suc zero) → U q a\n  \
             sq : (i j : 𝕀) → U q a [ i = 0 ↦ # | j = 0 ↦ e ]\n",
            "c (coe 0 1 (k. P (q k)) a)",
            "`c (fcoe 0 1 (k. P (q k)) ",
        ),
    ] {
        let first = said(declared.replace('#', written));
        assert!(first.contains(shown), "{first}");
        let face = first[first.find(shown).expect("just seen") + 1..]
            .split('`')
            .next()
            .expect("the first face");
        assert_eq!(said(declared.replace('#', face)), first, "{face}");
    }
}

/// A refusal of the kernel's inside a task shows what a solved metavariable stands for, as every other message does. A `where` function is such a metavariable while its declaration
/// is elaborated: `cc`'s refusal read `P (?0 k) i` for `P (w k) i`, and antt reads `?0 k` as a blank. It now reads as with no `where` function.
#[test]
fn a_refusal_of_the_kernels_inside_a_task_shows_no_solved_metavariable() {
    let said = |argument: &str, below: &str| {
        let src = format!(
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata Two (A : Type 0) : Type 0 where\n  l r : Two A\n\n\
             data Tree : Type 0 where\n  leaf : ℕ → Tree\n  node : Tree → Tree → Tree\n\nsize : Tree → ℕ\nsize t = zero\n\n\
             ua : (e : Path (Type 0) (Two ℕ) (Two (Two ℕ))) (P : ℕ → Path (Two ℕ) l r) (k : ℕ) → Path (Two (Two ℕ)) l r\n\
             ua e P k = cc (e, P ({argument}))\n{below}"
        );
        antt_terms::with_large_stack(move |_| {
            let checked = crate::session::check_file(&src, antt_terms::StackBudget::UNLIMITED);
            let refused = checked.decls.iter().find(|d| d.name == "ua").expect("ua");
            refused.errors[0].words().into_owned()
        })
    };
    let shown = "`P (suc k) i` has type `Two ℕ`";
    let plain = said("suc k", "");
    assert!(plain.contains(shown), "{plain}");
    let under_a_where = said("w k", "  where\n    w : ℕ → ℕ\n    w x = suc x\n");
    assert!(
        under_a_where.contains(shown) && !under_a_where.contains("?0"),
        "{under_a_where}"
    );
    // (Where the functions written out would be too large, no term is shown, and the refusal is still told: each of these functions calls the one before twice, at two
    // arguments, so the last one written out is a tree of 2⁴⁰ leaves.)
    let mut chain = String::from("  where\n    w0 : ℕ → Tree\n    w0 x = leaf x\n");
    for n in 1..=40 {
        let m = n - 1;
        chain += &format!(
            "    w{n} : ℕ → Tree\n    w{n} x = node (w{m} (suc x)) (w{m} (suc (suc x)))\n"
        );
    }
    let large = said("size (w40 k)", &chain);
    assert!(
        large.contains("the proof that is read off is not well typed") && !large.contains('?'),
        "{large}"
    );
}

/// In such a refusal an implicit argument of an admitted item is written as one, so that what is shown reads as text of the module.
#[test]
fn a_refusal_at_an_admitting_call_writes_an_implicit_argument_as_one() {
    let src = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\
         data Vec (A : Type 0) : ℕ → Type 0 where\n  nil : Vec A zero\n  cons : {n : ℕ} → A → Vec A n → Vec A (suc n)\n\
         data T : Type 0 where\n  d : Vec ℕ (suc zero) → T\n  sq : (i j : 𝕀) → T [ i = 0 ↦ d (cons zero nil) | j = 0 ↦ d (cons (suc zero) nil) ]\n";
    let said = antt_terms::with_large_stack(move |_| {
        let checked = crate::session::check_file(src, antt_terms::StackBudget::UNLIMITED);
        let refused = checked.decls.iter().find(|d| d.name == "T").expect("T");
        refused.errors[0].words().into_owned()
    });
    assert!(
        said.contains("`d (cons {n = 0} 0 nil)` versus `d (cons {n = 0} 1 nil)` there"),
        "{said}"
    );
}

/// So is an implicit field of the refused declaration's own constructor, of which no row tells yet.
#[test]
fn a_refusal_at_an_admitting_call_writes_an_implicit_field_of_the_declarations_own_constructor_as_one()
 {
    let src = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\
         data P : ℕ → Type 0 where\n  p : (n : ℕ) → P n\n\
         data U : Type 0 where\n  c : {n : ℕ} → P n → U\n  d : U\n  sq : (i j : 𝕀) → U [ i = 0 ↦ c {n = suc zero} (p (suc zero)) | j = 0 ↦ d ]\n";
    let said = antt_terms::with_large_stack(move |_| {
        let checked = crate::session::check_file(src, antt_terms::StackBudget::UNLIMITED);
        let refused = checked.decls.iter().find(|d| d.name == "U").expect("U");
        refused.errors[0].words().into_owned()
    });
    assert!(
        said.contains("`c {n = 1} (p 1)` versus `d` there"),
        "{said}"
    );
    // (the positions are counted from the constructor's first field, whatever parameters the type has)
    let src = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\
         data P : ℕ → Type 0 where\n  p : (n : ℕ) → P n\n\
         data U (A : Type 0) : Type 0 where\n  c : A → {n : ℕ} → P n → U A\n  d : U A\n  sq : (a : A) → (i j : 𝕀) → U A [ i = 0 ↦ c a {n = suc zero} (p (suc zero)) | j = 0 ↦ d ]\n";
    let said = antt_terms::with_large_stack(move |_| {
        let checked = crate::session::check_file(src, antt_terms::StackBudget::UNLIMITED);
        let refused = checked.decls.iter().find(|d| d.name == "U").expect("U");
        refused.errors[0].words().into_owned()
    });
    assert!(
        said.contains("`c a {n = 1} (p 1)` versus `d` there"),
        "{said}"
    );
}

/// What such a refusal shows is printed in full, and still as one writes it where the surface language reads no other spelling, so that each side reads back:
/// a path's λ, an element of an extension type, an `elim`, another type's path constructor, and a constructor that
/// shares its spelling with another type's and with a definition that is derived for its own. Each print is
/// pasted as an end of a path whose other end is the text that it came from, so it converts with that.
#[test]
fn a_refusal_at_an_admitting_call_shows_no_form_that_the_surface_language_does_not_read() {
    const PRE: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n\
         data S {ℓ} (A : Type ℓ) : Type ℓ where\n  b : A → S A\n  lp : (a : A) (i : 𝕀) → S A [ i = 0 ↦ b a | i = 1 ↦ b a ]\n\n\
         data A1 : Type 0 where\n  no_confusion : A1\n\ndata A2 : Type 0 where\n  no_confusion : A2\n\n";
    let said_of = |text: String| {
        antt_terms::with_large_stack(move |_| {
            let checked = crate::session::check_file(&text, antt_terms::StackBudget::UNLIMITED);
            let t = checked.decls.iter().find(|d| d.name == "T").expect("T");
            t.errors[0].words().into_owned()
        })
    };
    // the type of `e`'s field; what `sq` binds; the type of `k`, if it binds one; the field as it is written; the field as it is shown
    let rows = [
        (
            "Path ℕ zero zero",
            "(i j : 𝕀)",
            None,
            "(λ l. zero)",
            "(λ l. 0)",
        ),
        (
            "(l : 𝕀) → ℕ [ l = 0 ↦ zero ]",
            "(i j : 𝕀)",
