// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A term is shown in two steps: `antt_text::copy::Copier` copies it out of the arena, and
//! `antt_text::show::layout` spells the copy. Here both print the type and the body of
//! every definition that the core fixtures hold, and the text is held to the plain printer's, whole
//! and cut at several caps. `layout_noting_names` is held to the same text, and each place that it gives to
//! the name that stands there. `Copier::term_under_with_referents` is held to the same copy, and each referent
//! to the name that its node has.
//!
//! One difference is meant: the copy holds a closed term of a type shaped like the natural numbers as a
//! numeral, and the plain printer writes its constructors out. So the copy is held to that printer's text
//! with its numerals written out again, and the numerals have tests of their own at the end.

use antt_elab::session::kernel::core_session;
use antt_terms::syntax::TmId;
use antt_text::copy::{Copier, NOTHING_WRITTEN, Referent};
use antt_text::names::{text_label, text_name};
use antt_text::print::{Names, Printer};
use antt_text::show::{self, NameWriter, layout, layout_noting_names};
use antt_text::{Item, Session};
use std::path::{Path, PathBuf};

/// Every form of `antt_text::show::Node`, read from its source so that a new one is not left out.
fn forms_of_a_node() -> Vec<&'static str> {
    let source = include_str!("../../antt-text/src/show.rs");
    let (_, after) = source.split_once("pub enum Node {\n").expect("the enum");
    let (body, _) = after.split_once("\n}\n").expect("its end");
    (body.lines())
        .filter_map(|l| l.strip_prefix("    "))
        .filter(|l| l.starts_with(|c: char| c.is_ascii_uppercase()))
        .map(|l| l.split(['(', ',']).next().expect("a name"))
        .collect()
}

/// Those that only a term built by hand has.
const BY_HAND: [&str; 4] = ["ExtBody", "ExtLayer", "Meta", "Unbound"];

fn core_texts(dir: &Path, out: &mut Vec<PathBuf>) {
    let mut entries: Vec<PathBuf> = (std::fs::read_dir(dir).expect("a directory"))
        .map(|e| e.expect("an entry").path())
        .collect();
    entries.sort();
    for path in entries {
        if path.is_dir() {
            core_texts(&path, out);
        } else if path.to_string_lossy().ends_with(".core.antt") {
            out.push(path);
        }
    }
}

/// In how many copies [`differs`] has seen a call read.
static CALLS_READ: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

/// The first difference between the two prints of `t`, if any: under each cap, with names as they are and
/// as core text writes them.
fn differs(
    s: &Session,
    levels: &[std::sync::Arc<str>],
    t: TmId,
    forms: &mut std::collections::BTreeSet<String>,
) -> Option<String> {
    let g = s.globals();
    let writers: [Option<(NameWriter, NameWriter)>; 2] = [None, Some((text_name, text_label))];
    for (cap, write) in [
        None,
        Some(0),
        Some(1),
        Some(5),
        Some(17),
        Some(80),
        Some(400),
    ]
    .into_iter()
    .flat_map(|cap| writers.map(|w| (cap, w)))
    {
        let mut printer =
            Printer::of(g, antt_terms::StackBudget::UNLIMITED).with_level_names(levels.to_vec());
        let mut copier =
            Copier::of(g, antt_terms::StackBudget::UNLIMITED).with_level_names(levels.to_vec());
        if let Some((names, labels)) = write {
            printer = printer.writing_names(names).writing_labels(labels);
            copier = copier.writing_names(names);
        }
        if let Some(bytes) = cap {
            printer = printer.with_output_cap(bytes);
            copier = copier.with_output_cap(bytes);
        }
        let mut taken = Names::default();
        for n in levels {
            taken.push(n.clone());
        }
        printer.collect_fixed_names(t, &mut taken);
        let floor = taken.len();
        let kernels = printer.term_under(&mut taken, floor, t);
        let copy = copier.term_under(&mut taken, floor, &[], NOTHING_WRITTEN, t);
        forms.extend(copy.nodes().map(|n| {
            let shown = format!("{n:?}");
            shown
                .split(['(', ' '])
                .next()
                .unwrap_or_default()
                .to_string()
        }));
        let written_out = copy.with_numerals_written_out();
        let ours = layout(&written_out, write.map(|w| w.0), write.map(|w| w.1));
        if ours != kernels {
            return Some(format!(
                "cap {cap:?}, written {}:\n  kernel: {kernels}\n  copy:   {ours}",
                write.is_some()
            ));
        }
        for (copy, text) in [
            (&written_out, ours),
            (&copy, layout(&copy, write.map(|w| w.0), write.map(|w| w.1))),
        ] {
            if let Some(how) = names_misplaced(copy, write, cap.is_none(), &text) {
                return Some(format!("cap {cap:?}, written {}: {how}", write.is_some()));
            }
        }
        // A copier that shows calls keeps the plain copy beside what it shows (`Copier::showing_calls`, `show::Term::plain`). Here one reads
        // EVERY application of an eliminator as a call, of whatever definition comes first: what it shows is nonsense, and the copy beside
        // it must be, node for node, the copy of the copier that is asked nothing.
        let mut asked = Copier::of(g, antt_terms::StackBudget::UNLIMITED)
            .with_level_names(levels.to_vec())
            .showing_calls(Box::new(|t, _| {
                let (ts, mut head, mut args) = (g.terms(), t, Vec::new());
                while let antt_terms::syntax::Tm::App(f, u) = ts.get(head) {
                    args.push(Some(antt_text::copy::ShownArg::new(u, 0, Vec::new())));
                    head = f;
                }
                args.reverse();
                let first = antt_terms::syntax::DefId(0);
                Some(antt_text::copy::ShownCall::new(first, Vec::new(), args, 0))
            }));
        if let Some((names, _)) = write {
            asked = asked.writing_names(names);
        }
        if let Some(bytes) = cap {
            asked = asked.with_output_cap(bytes);
        }
        let shown = asked.term_under(&mut taken, floor, &[], NOTHING_WRITTEN, t);
        if *shown.plain() != copy {
            return Some(format!(
                "cap {cap:?}: the plain copy beside a term that shows calls is not the copy that shows none"
            ));
        }
        if shown.shows_a_call_that_was_read() {
            CALLS_READ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            if shown == copy {
                return Some(format!(
                    "cap {cap:?}: a call was read, and nothing is shown of it"
                ));
            }
        }
        let (again, referents) =
            copier.term_under_with_referents(&mut taken, floor, &[], NOTHING_WRITTEN, t);
        if again != copy {
            return Some(format!(
                "cap {cap:?}: another copy when referents are asked for"
            ));
        }
        let named = copy.nodes().filter(|n| name_of(n).is_some()).count();
        if referents.len() != named {
            return Some(format!(
                "cap {cap:?}: {} referents, {named} names",
                referents.len()
            ));
        }
        for (id, referent) in referents {
            let its_name = match referent {
                // (these terms are closed, so each variable is one that the term binds: all that is held of it is
                // that its position is past the caller's names)
                Referent::Variable(position) => (position >= floor)
                    .then(|| name_of(copy.node(id)))
                    .flatten(),
                Referent::Def(d) => g.def(d).map(|d| &*d.name),
                Referent::Sort(s) => (g.data(s.data)).map(|d| &*d.sorts[s.sort as usize].name),
                Referent::Record(r) => g.record(r).map(|r| &*r.name),
                Referent::Con(c) => g.data(c.data).map(|d| &*d.cons[c.con as usize].name),
                // (no node refers to one)
                Referent::Field(..) | Referent::ConOfParameters(_) => None,
            };
            if its_name.is_none() || its_name != name_of(copy.node(id)) {
                return Some(format!("cap {cap:?}: {referent:?} at {:?}", copy.node(id)));
            }
        }
    }
    None
}

/// The name by which a node refers to something (a constructor's own, however it is written); `None` for a node that
/// refers to nothing, and for an item that the tables do not hold.
fn name_of(node: &show::Node) -> Option<&str> {
    use show::{Item, Node};
    Some(match node {
        Node::Var(_, r) | Node::DataTy(r, _) | Node::RecordTy(r, _) => &r.name,
        Node::Elim(sort, _) => &sort.name,
        Node::Def(item, _) | Node::PathCon(item, _) | Node::Con(item, _) => match item {
            Item::Known(r) => &r.name,
            Item::BySort(_, c) => c,
            Item::Lost(_) => return None,
        },
        _ => return None,
    })
}

/// How a node that refers to something by name spells that name; `None` for any other node.
fn spelled(node: &show::Node, write: Option<NameWriter>) -> Option<String> {
    use show::{Item, Node};
    let name = |n: &str| write.unwrap_or(antt_text::print::as_it_is)(n).into_owned();
    let reference = |r: &show::Ref| match r.past {
        0 => name(&r.name),
        k => format!("{}@{k}", name(&r.name)),
    };
    Some(match node {
        Node::Var(_, r) | Node::DataTy(r, _) | Node::RecordTy(r, _) => reference(r),
        Node::Elim(sort, _) => name(&sort.name),
        Node::Def(item, _) | Node::PathCon(item, _) | Node::Con(item, _) => match item {
            Item::Known(r) => reference(r),
            Item::BySort(sort, c) => format!("{}.{}", reference(sort), name(c)),
            Item::Lost(text) => text.to_string(),
        },
        _ => return None,
    })
}

/// What is wrong with `layout_noting_names` on `copy`, if anything. Its text is `text`; its places come in the
/// text's order without overlap, and at each stands its node's name; and where the text is `whole`, every
/// node that has such a name has a place.
fn names_misplaced(
    copy: &show::Term,
    write: Option<(NameWriter, NameWriter)>,
    whole: bool,
    text: &str,
) -> Option<String> {
    let (noting, noted) = layout_noting_names(
        antt_text::show::Syntax::Core,
        copy,
        write.map(|w| w.0),
        write.map(|w| w.1),
    );
    if noting != text {
        return Some(format!("another text when names are noted: {noting}"));
    }
    let mut end = 0;
    for (id, at) in &noted {
        let expected = spelled(copy.node(*id), write.map(|w| w.0));
        if at.start < end || text.get(at.clone()) != expected.as_deref() {
            return Some(format!("at {at:?} of {text}: expected {expected:?}"));
        }
        end = at.end;
    }
    let named = copy.nodes().filter(|n| spelled(n, None).is_some()).count();
    (whole && noted.len() != named).then(|| format!("{} of {named} names in {text}", noted.len()))
}

#[test]
fn every_definition_of_the_core_fixtures_prints_alike() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../fixtures");
    let mut texts = Vec::new();
    for dir in ["accept", "reject", "native"] {
        core_texts(&root.join(dir), &mut texts);
    }
    assert!(texts.len() > 1_000, "{} core texts", texts.len());
    let (mut terms, mut wrong) = (0, Vec::new());
    let mut forms = std::collections::BTreeSet::new();
    for path in &texts {
        let src = std::fs::read_to_string(path).expect("a text");
        let mut s = core_session(antt_terms::StackBudget::UNLIMITED);
        // (a rejected text's items before the one refused are in the session)
        let _ = s.load(&src);
        for item in s.items() {
            let Item::Def(d) = *item else { continue };
            let def = s.globals().def(d).expect("admitted");
            for t in [Some(def.ty), def.body.term()].into_iter().flatten() {
                terms += 1;
                if let Some(how) = differs(&s, &def.level_names, t, &mut forms) {
                    wrong.push(format!("{}: {}: {how}", path.display(), def.name));
                }
            }
        }
    }
    assert!(terms > 5_000, "{terms} terms");
    let read = CALLS_READ.load(std::sync::atomic::Ordering::Relaxed);
    assert!(read > 1_000, "a call was read in {read} copies only");
    // (the forms that no text can state are in the test below; a native literal is met by neither, nor is the mark for one that is too long to be written:
    // cli_native_flag's a_numeral_too_long_for_its_display_is_shown_as_a_mark; a sibling only by
    // a copier that is told of a `mod _` block: a_copy_at_home_holds_whole_names_and_its_layout_writes_the_modules_own_short,
    // an implicit argument only by one that is told the telescopes: a_copier_that_knows_the_implicit_positions_marks_them,
    // an implicit binder only by a copy that is told that it is a signature's: a_copy_of_a_signature_marks_its_implicit_binders,
    // a text only by a copier that is told a node's text: a_copier_that_is_told_a_nodes_text_shows_the_text,
    // a record type with binders apart from its labels only by a copier at home: antt-elab's a_goal_shows_a_record_type_with_no_name_as_it_is_written,
    // and what was not copied only by a capped copier that is told the telescopes: a_copier_that_knows_the_implicit_positions_marks_them)
    let all = forms_of_a_node();
    assert!(all.len() > 50, "{all:?}");
    let unmet: Vec<&str> = (all.into_iter())
        .filter(|f| !forms.contains(*f) && !BY_HAND.contains(f))
        .collect();
    assert_eq!(
        unmet,
        [
            "Written",
            "Parted",
            "ImplicitPi",
            "Implicit",
            "Sibling",
            "Lit",
            "TooLong",
            "Uncopied"
        ]
    );
    assert!(
        wrong.is_empty(),
        "{} of {terms} terms differ, the first:\n{}",
        wrong.len(),
        wrong[0]
    );
}

#[test]
fn the_forms_that_no_text_can_state_print_alike() {
    use antt_terms::syntax::{Ix, MetaId, Tm};
    let s = core_session(antt_terms::StackBudget::UNLIMITED);
    let ts = s.globals().terms();
    let i = ts.add(Tm::IType);
    let no_faces = ts.add(Tm::Sys(ts.args(&[])));
    let built = [
        ts.add(Tm::Var(Ix(5))),
        ts.add(Tm::Meta(MetaId(3))),
        // (an extension type's layers end in no body)
        ts.add(Tm::Ext(ts.name("i"), i)),
        ts.add(Tm::ExtBody(i, no_faces)),
    ];
    let mut forms = std::collections::BTreeSet::new();
    for t in built {
        // (under an application too, for the parentheses)
        for t in [t, ts.add(Tm::App(t, t))] {
            assert_eq!(differs(&s, &[], t, &mut forms), None);
        }
    }
    for form in BY_HAND {
        assert!(forms.contains(form), "{form}: {forms:?}");
    }
}

/// A bare use of an item whose name is the empty string writes nothing where names are written as they
/// are, so the copy may not count it toward the cap.
#[test]
fn a_name_that_is_empty_does_not_cut_the_copy_short() {
    use antt_terms::syntax::Tm;
    let mut s = core_session(antt_terms::StackBudget::UNLIMITED);
    s.load("\"\" : Type 1\n\"\" = Type 0\ny : Type 1\ny = Type 0\n")
        .expect("two definitions");
    let [Item::Def(empty), Item::Def(y)] = *s.items() else {
        panic!("two definitions")
    };
    let ts = s.globals().terms();
    let none = ts.level_args(&[]);
    let (d, y) = (ts.add(Tm::Def(empty, none)), ts.add(Tm::Def(y, none)));
    let mut t = d;
    for arg in [d, d, d, y] {
        t = ts.add(Tm::App(t, arg));
    }
    assert_eq!(differs(&s, &[], t, &mut Default::default()), None);
}

/// A session that holds `N`, a type shaped like the natural numbers with its successor declared first, and
/// its two constructors.
fn numbers() -> (
    Session,
    antt_terms::syntax::ConRef,
    antt_terms::syntax::ConRef,
) {
    let mut s = core_session(antt_terms::StackBudget::UNLIMITED);
    s.load("data N : Type 0 where\n  s : N → N\n  z : N\n")
        .expect("a data type");
    let [Item::Data(data)] = *s.items() else {
        panic!("one data type")
    };
    let con = |con| antt_terms::syntax::ConRef { data, con };
    (s, con(1), con(0))
}

/// `count` successors on `under`.
fn successors(s: &Session, suc: antt_terms::syntax::ConRef, count: u32, under: TmId) -> TmId {
    let ts = s.globals().terms();
    (0..count).fold(under, |t, _| {
        ts.add(antt_terms::syntax::Tm::Con(suc, ts.args(&[t])))
    })
}

fn shown(s: &Session, t: TmId, cap: Option<usize>) -> String {
    let mut copier = Copier::of(s.globals(), antt_terms::StackBudget::UNLIMITED);
    if let Some(bytes) = cap {
        copier = copier.with_output_cap(bytes);
    }
    layout(
        &copier.term_under(&mut Names::default(), 0, &[], NOTHING_WRITTEN, t),
        None,
        None,
    )
}

#[test]
fn a_closed_number_is_shown_in_digits_and_copied_as_one_node() {
    use antt_terms::syntax::Tm;
    let (s, zero, suc) = numbers();
    let ts = s.globals().terms();
    let z = ts.add(Tm::Con(zero, ts.args(&[])));
    for value in [0u32, 1, 2, 9, 10, 2730, 2731, 100_000] {
        let t = successors(&s, suc, value, z);
        assert_eq!(shown(&s, t, None), value.to_string());
        let copier = Copier::of(s.globals(), antt_terms::StackBudget::UNLIMITED);
        let copy = copier.term_under(&mut Names::default(), 0, &[], NOTHING_WRITTEN, t);
        assert_eq!(copy.nodes().count(), 1, "{value}");
        // (the plain printer recurses as deep as the number is large, so only the small ones are held to it)
        if value <= 10 {
            assert_eq!(differs(&s, &[], t, &mut Default::default()), None);
        }
    }
    // as an argument it takes no parentheses, and two numbers that differ by one are told apart
    let pair = |a, b| {
        let f = ts.add(Tm::Var(antt_terms::syntax::Ix(0)));
        ts.add(Tm::App(ts.add(Tm::App(f, a)), b))
    };
    let t = pair(successors(&s, suc, 2730, z), successors(&s, suc, 2731, z));
    assert!(
        shown(&s, t, None).ends_with(" 2730 2731"),
        "{}",
        shown(&s, t, None)
    );
}

#[test]
fn successors_on_something_else_are_written_out_however_many() {
    use antt_terms::syntax::{Ix, Tm};
    let (s, _, suc) = numbers();
    let ts = s.globals().terms();
    let x = ts.add(Tm::Var(Ix(0)));
    assert_eq!(
        differs(&s, &[], successors(&s, suc, 3, x), &mut Default::default()),
        None
    );
    let text = shown(&s, successors(&s, suc, 3, x), None);
    assert_eq!(text.matches("s (").count(), 2, "{text}");
    // (by a loop: a recursion this deep would end the thread)
    let deep = successors(&s, suc, 1_000_000, x);
    let copier = Copier::of(s.globals(), antt_terms::StackBudget::UNLIMITED);
    let (copy, referents) =
        copier.term_under_with_referents(&mut Names::default(), 0, &[], NOTHING_WRITTEN, deep);
    assert_eq!(copy.nodes().count(), 1_000_001);
    assert_eq!(referents.len(), 1_000_000);
}

/// Two constants, a type with a parameter and a type with a third constructor have no numerals.
#[test]
fn a_type_of_another_shape_has_no_numerals() {
    for (text, written) in [
        (
            "data B : Type 0 where\n  f : B\n  t : B\nx : B\nx = f\n",
            "f",
        ),
        (
            "data B : Type 0 where\n  f : B\ndata L (A : Type 0) : Type 0 where\n  nil : L A\n  cons : L A → L A\n\
             x : L B\nx = cons (cons nil)\n",
            "cons (cons nil)",
        ),
        (
            "data M : Type 0 where\n  z : M\n  s : M → M\n  o : M\nx : M\nx = s (s z)\n",
            "s (s z)",
        ),
    ] {
        let mut s = core_session(antt_terms::StackBudget::UNLIMITED);
        s.load(text).expect("a definition of a closed term");
        let Some(Item::Def(x)) = s.items().last().copied() else {
            panic!("a definition")
        };
        let body = (s.globals().def(x).expect("admitted").body.term()).expect("a body");
        assert_eq!(shown(&s, body, None), written);
    }
}

/// The first digits of a number read as another number, so a display that is cut shows a number whole or not at all.
#[test]
fn a_number_is_not_cut_inside_its_digits() {
    use antt_terms::syntax::{Ix, Tm};
    let (s, zero, suc) = numbers();
    let ts = s.globals().terms();
    let z = ts.add(Tm::Con(zero, ts.args(&[])));
    let number = successors(&s, suc, 2731, z);
    let f = ts.add(Tm::Var(Ix(0)));
    let t = ts.add(Tm::App(f, number));
    let whole = shown(&s, t, None);
    let before = whole.strip_suffix(" 2731").expect("the number comes last");
    for cap in 0..whole.len() {
        let text = shown(&s, t, Some(cap));
        let kept = (text.strip_suffix(antt_text::print::CUT_MARKER)).expect("a cut text");
        assert!(before.starts_with(kept.trim_end()), "cap {cap}: {text}");
    }
    assert_eq!(shown(&s, t, Some(whole.len())), whole);
}

/// Written out, a zero whose name is the empty string writes nothing, so the copy may not count it toward the cap.
#[test]
fn a_zero_whose_name_is_empty_does_not_cut_the_copy_short() {
    use antt_terms::syntax::{ConRef, Tm};
    let mut s = core_session(antt_terms::StackBudget::UNLIMITED);
    s.load("data N : Type 0 where\n  \"\" : N\n  s : N → N\ng : Type 1\ng = Type 0\n")
        .expect("a data type and a definition");
    let [Item::Data(data), Item::Def(g)] = *s.items() else {
        panic!("two items")
    };
    let ts = s.globals().terms();
    let z = ts.add(Tm::Con(ConRef { data, con: 0 }, ts.args(&[])));
    let g = ts.add(Tm::Def(g, ts.level_args(&[])));
    let t = ts.add(Tm::App(ts.add(Tm::App(ts.add(Tm::App(g, z)), z)), g));
    assert_eq!(differs(&s, &[], t, &mut Default::default()), None);
}

/// An operator one of whose places takes a face's proof has fewer written arguments than places, since a proof is not written,
/// and stays prefix. So it does under every cap: a capped copy may hold a cut where the proof stood, and then
/// the argument counts as written both for the operator form and for the layout. (It once counted for the one alone, and the
/// layout ran out of arguments.)
#[test]
fn an_operator_with_a_proof_at_a_place_is_laid_out_under_every_cap() {
    use antt_terms::syntax::Tm;
    use antt_text::show::{Home, Syntax, layout_as};
    let mut s = core_session(antt_terms::StackBudget::UNLIMITED);
    // (the copier asks no type: all that counts is the name, and what it is applied to)
    s.load("◌▸◌ : Type 1\n◌▸◌ = Type 0\n")
        .expect("a definition");
    let [Item::Def(op)] = *s.items() else {
        panic!("one definition")
    };
    let ts = s.globals().terms();
    let head = ts.add(Tm::Def(op, ts.level_args(&[])));
    let t = ts.add(Tm::App(
        ts.add(Tm::App(head, ts.add(Tm::I0))),
        ts.add(Tm::Prf),
    ));
    let copier = || {
        Copier::of(s.globals(), antt_terms::StackBudget::UNLIMITED)
            .at_home(Home {
                operators: ["◌▸◌".into()].into(),
                ..Home::default()
            })
            .knowing_implicits(Box::new(|_| None))
    };
    let whole = layout_as(Syntax::Surface, &copier().term(&[], t), None, None);
    assert_eq!(whole, "◌▸◌ 0");
    for bytes in 0..=whole.len() + 4 {
        let cut = copier().with_output_cap(bytes).term(&[], t);
        let text = layout_as(Syntax::Surface, &cut, None, None);
        assert!(
            text == whole || text.ends_with(antt_text::print::CUT_MARKER),
            "{bytes}: {text}"
        );
    }
}

/// A copier that is told the text of a node (`Copier::showing_as_written`) copies that node as the text and does not enter it. The node
/// is told by its handle: another node of the same form is copied as what it is. Both syntaxes write the text as it is, in parentheses where it is
/// nested and is more than one word. A binder of the term keeps off each word of the text, which it would otherwise capture.
#[test]
fn a_copier_that_is_told_a_nodes_text_shows_the_text() {
    use antt_terms::syntax::{Ix, Tm};
    use antt_text::show::{Node, Syntax, layout_as};
    let mut s = core_session(antt_terms::StackBudget::UNLIMITED);
    s.load("f : Type 1\nf = Type 0\n").expect("a definition");
    let [Item::Def(f)] = *s.items() else {
        panic!("a definition")
    };
    let ts = s.globals().terms();
    let stack = antt_terms::StackBudget::UNLIMITED;
    let f = ts.add(Tm::Def(f, ts.level_args(&[])));
    // (two nodes of one form: the first two are marks, the third is not)
    let (words, word, plain) = (ts.add(Tm::I0), ts.add(Tm::I0), ts.add(Tm::I0));
    let texts: antt_text::copy::Texts = [(words, "g x y".into()), (word, "h".into())].into();
    let told = || Copier::of(s.globals(), stack).showing_as_written(texts.clone());
    let both = |t: TmId| {
        let term = told().term(&[], t);
        let surface = layout_as(Syntax::Surface, &term, None, None);
        assert_eq!(surface, layout(&term, None, None), "the two syntaxes");
        surface
    };
    // alone, and as arguments
    assert_eq!(both(words), "g x y");
    let applied = [words, word, plain]
        .into_iter()
        .fold(f, |t, x| ts.add(Tm::App(t, x)));
    assert_eq!(both(applied), "f (g x y) h 0");
    let term = told().term(&[], applied);
    let written = |n: &&Node| matches!(n, Node::Written(_));
    assert_eq!(term.nodes().filter(written).count(), 2);
    // without the texts the marks are what they are
    let untold = Copier::of(s.globals(), stack).term(&[], applied);
    assert_eq!(layout(&untold, None, None), "f 0 0 0");
    // a binder whose hint is a word of the text keeps off it
    let under = ts.add(Tm::Lam(
        ts.name("x"),
        ts.add(Tm::App(ts.add(Tm::App(f, words)), ts.add(Tm::Var(Ix(0))))),
    ));
    assert_eq!(both(under), "λ x'. f (g x y) x'");
    // so does one whose hint is an escaped name of the text, or a segment of a dotted one; and one whose hint is an item of the term, as ever
    let escaped = ts.add(Tm::I0);
    let texts: antt_text::copy::Texts = [(escaped, "«in» z.w".into())].into();
    let lam = |hint: &str| {
        let body = ts.add(Tm::App(ts.add(Tm::App(f, escaped)), ts.add(Tm::Var(Ix(0)))));
        let t = ts.add(Tm::Lam(ts.name(hint), body));
        let term = (Copier::of(s.globals(), stack).showing_as_written(texts.clone())).term(&[], t);
        layout(&term, None, None)
    };
    assert_eq!(lam("in"), "λ in'. f («in» z.w) in'");
    assert_eq!(lam("w"), "λ w'. f («in» z.w) w'");
    assert_eq!(lam("f"), "λ f'. f («in» z.w) f'");
    assert_eq!(lam("i"), "λ i. f («in» z.w) i");
    // a label that is a word of the text gives up its binder
    let fields = [
        (ts.name("z"), f),
        (ts.name("y"), ts.add(Tm::App(f, escaped))),
    ];
    let home = antt_text::show::Home {
