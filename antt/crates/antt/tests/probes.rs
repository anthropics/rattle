





















                 abbrev mutual\n  sT : Tr → N\n  sT leaf = ze\n  sT (node f) = sF f\n  sF : Fo → N\n  sF nil = pair {filling} ze\n  sF (cons t f) = sT t\n"
                "{name}: {:?}",
                "{PRELUDE}abbrev useQ : (b : B) → Q b\nuseQ b = mk\nabbrev m : Q tt\nm = {body}\n"
                "{PRELUDE}mutual\n  data Tr : Type 0 where\n    leaf : Tr\n    node : Fo → Tr\n  data Fo : Type 0 where\n    nil : Fo\n    cons : Tr → Fo → Fo\n\
                "{PRELUDE}{more}abbrev first : N\nfirst = two {filling} ze\n{rest}"
                && told.contains(" was not determined\n"),
                (b.status, b.assumed),
                (p.status, p.assumed),
                .collect()
                .map(|(d, id)| (&d.name, c.globals.iface_hash(id), c.globals.body_hash(id)))
                .map(|(name, iface_hash, body_hash)| format!("{name} {iface_hash:?} {body_hash:?}"))
                .map(|d| (d, c.globals.lookup(&d.name).expect("held")))
                assert_eq!(p.steps, b.steps, "{name}");
                format!("let y : B = tt in let z = {{! idf {{A = B}} ({value}) !}} in useQ z");
                p.errors
             abbrev both : N\nboth = two ({{! idf !}} ze) {{! tt !}}\n"
             abbrev filled : B\nfilled = if tt then tt else (then)\nabbrev probed : B\nprobed = if tt then tt else {{! then !}}\n"
             abbrev len : {{n : N}} → Vec N n → N\nlen {{n = n}} v = n\nabbrev t : N\nt = two (len {{! cons ze nil !}}) (len ?)\n"
             abbrev mutual\n  sT : Tr → N\n  sT leaf = tt\n  sT (node f) = sF f\n  sF : Fo → N\n  sF nil = {{! ze !}}\n  sF (cons t f) = sT t\n"
             abbrev unfit : N\nunfit = two {{! tt {{! ze !}} !}} ze\nabbrev outer : N\nouter = {{! two {{! tt !}} !}} ze\n"
             mutual\n  data Tr : Type 0 where\n    leaf : Tr\n    node : Fo → Tr\n  data Fo : Type 0 where\n    nil : Fo\n    cons : Tr → Fo → Fo\n\
            !named(&filled, "first").auxiliary.is_empty(),
            "let k = m in two k nosuch"
            "n = two (app (λ m. □) n) n",
            "N → N",
            "nb (Type 0)"
            "nb = app (λ x. pair □ (nb (Type 0))) ze",
            "the contents bring auxiliary definitions"
            "{:?}",
            "{:?}",
            "{PRELUDE}abbrev alone : N\nalone = two tt (two {{! ze !}} {{! tt !}})\nabbrev synthesized : N\nsynthesized = {{! tt !}} ze\n\
            "{PRELUDE}abbrev h : N\nh = two {{! pair ? tt !}} ze\n"
            "{PRELUDE}abbrev head : N\nhead = two {{! {{! idf !}} ze !}} ze\nabbrev argument : N\nargument = two {{! su {{! tt !}} !}} ze\n\
            "{PRELUDE}abbrev k : {{A : Type 0}} → N → A → N\nk n a = n\nabbrev w : N\nw = {{! k ze _ !}}\nabbrev filled : N\nfilled = k ze _\n"
            "{PRELUDE}abbrev m : N\nm = pair {{! tt !}} {{! ze !}}\n"
            "{PRELUDE}abbrev m : N\nm = search only {{! ze !}}\n"
            "{PRELUDE}abbrev s : N → N → N\ns ze m = ze\ns (su n) ze = ze\ns (su n) (su m) = two (s (su n) m) ({{! idf !}} ze)\n"
            "{PRELUDE}abbrev s1 : N\ns1 = {{! idf !}} ze\nabbrev s1bare : N\ns1bare = ? ze\nabbrev s1bad : N\ns1bad = {{! tt !}} ze\n\
            "{PRELUDE}abbrev then : B\nthen = tt\ninfix 0 if◌then◌else◌\nabbrev if◌then◌else◌ : B → B → B → B\nif tt then a else b = a\nif ff then a else b = b\n\
            "{PRELUDE}abbrev told : N\ntold = two {{! nosuch !}} ze\nabbrev head : N\nhead = {{! nosuch !}} ze\nabbrev after : N\nafter = told\n"
            "{PRELUDE}data D : Type 0 where\n  c : Q {{! tt !}} → D\n"
            "{PRELUDE}data Vec (A : Type 0) : N → Type 0 where\n  nil : Vec A ze\n  cons : {{n : N}} → A → Vec A n → Vec A (su n)\n\
            "{told}"
            ("alone", 2, "the declaration has an error"),
            ("sF", 1, "the `mutual` block has an error"),
            (c.globals.defs().iter().flatten())
            (h.status, h.goals.len()),
            (st.status, sf.status, record.map(|p| p.fits))
            (Status::HasHoles, 1),
            (Status::HasHoles, Status::HasHoles, Some(false))
            (Status::HasHoles, Status::HasHoles, Some(true))
            )
            ))
            ));
            );
            .as_ref()
            .collect();
            .collect();
            .collect();
            .expect("judged");
            .expect("judged");
            .find_map(|g| g.probe.as_ref())
            .map(|g| (g.probe.is_some(), g.goal.as_ref().map(|t| t.glued.as_str())))
            .map(|g| g.probe.as_ref().expect("a record").fits)
            .map(|g| g.probe.as_ref().expect("judged").fits)
            .probe
            assert!(notes.iter().all(|n| n.contains(what)), "{notes:?}");
            assert!(notes[0].contains("inside another probe"), "{notes:?}");
            assert!(outer.fits, "{name}: {outer:?}");
            assert_eq!(
            assert_eq!(d.goals.len(), 2, "{name}: the inner one's goal is listed");
            assert_eq!(d.status, Status::HasHoles, "{name}: {:?}", d.errors);
            assert_eq!(d.status, Status::Rejected, "{name}");
            assert_eq!(m.goals.len(), 1 + value.matches('?').count(), "{value}");
            assert_eq!(notes.len(), 1, "{name}: {notes:?}");
            assert_eq!(notes.len(), count, "{name}: {notes:?}");
            assert_eq!(p.depends_on_holes, b.depends_on_holes, "{name}");
            assert_eq!(Vec::from_iter(judged.map(|it| it.fits)), [fits], "{value}");
            check(&format!(
            format!(
            h.goals
            if name != "first" {
            let (p, b) = (named(&probed, name), named(&bare, name));
            let (st, sf) = (named(&c, "sT"), named(&c, "sF"));
            let body =
            let c = check(&block(filling));
            let c = check(&format!(
            let d = named(&c, name);
            let d = named(&c, name);
            let judged = m.goals.iter().filter_map(|g| g.probe.as_ref());
            let m = named(&c, "m");
            let notes = not_judged(d);
            let notes = not_judged(named(&c, name));
            let outer = d.goals[0].probe.as_ref().expect("judged");
            let record = (st.goals.iter().chain(&sf.goals)).find_map(|g| g.probe.clone());
            named(&c2, "s").errors
            named(&c2, "s").status,
            nb,
            Status::HasHoles,
            told("{! su ze !}"),
            told("{! tt !}"),
            told.starts_with("with the contents in place ")
            with("?"),
            with(&format!("({chain})")),
            with(&format!("{{! {chain} !}}")),
            }
        "{body}: {record:?}"
        "{PRELUDE}{}{}{}",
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
        ..CheckOptions::on(antt_terms::StackBudget::UNLIMITED)
        .collect()
        .filter(is_one)
        // (a function that antt compiles only at its second attempt, which alone reaches the probe: the first is refused at the call)
        // (a note on a probe is reported where the probe's goal is: on the member that it lies in)
        // (contents that bind a name before the error)
        // (in `unfit` the outer one's run is refused before it comes to the inner one, which leaves no goal)
        // (one of each kind in one declaration)
        // (the contents are read as between parentheses: a single name that spells a part of an operator is the identifier)
        // (what the probe's run took, in the kernel too, is counted with the declaration's)
        // (what the text leaves open with a bare hole there too is not the contents' doing)
        // a comparison in the contents waits for a `_` and fails later
        // a hole inside the contents
        // the contents are right, and need the application's expected type: the look-ahead of §4.5 sees them in place
        // the contents decide an outside implicit argument, and blameless text outside does not fit
        // the text around the probe is wrong whatever fills it
        ] {
        allow_holes: true,
        assert!(
        assert!(
        assert!(!laws(
        assert!(!laws(
        assert!(!laws("N → N", "n = two □ n", "λ m. two m nosuch"));
        assert!(!laws("N → N", "ze = ze\nNAME (su n) = □", "NAME (su n)"));
        assert!(!laws("N → N", go, "go (su k)"));
        assert!(!laws("N → N", go, "tt"));
        assert!(!laws("N", "= pair ze □", "tt"));
        assert!(!laws("N", "= pair □ ze", "tt"));
        assert!(!laws("N", "= two □ tt", "ze"));
        assert!(!laws("N", "= two □ ze", "nosuch ze"));
        assert!(!laws(g, "g q = □", "useL _ g q"));
        assert!(!laws(g, "g q = □", "useR _ q g"));
        assert!(d.goals.iter().all(|g| g.probe.is_none()));
        assert!(h.goals[0].probe.as_ref().is_some_and(|p| p.fits));
        assert!(laws("N → N × N", "n = map2 n □", "λ m. (m, m)"));
        assert!(laws("N → N", "ze = ze\nNAME (su n) = □", "NAME n"));
        assert!(laws("N → N", go, "go k"));
        assert!(laws("N", "= pair □ ze", "idf ?"));
        assert!(laws("N", "= pair □ ze", "su ze"));
        assert!(named(&c, "argument").goals[1].probe.is_none());
        assert!(named(&c, "head").goals[1].probe.is_none());
        assert!(not_judged(named(&c, "sT")).is_empty());
        assert!(not_judged(outer).is_empty());
        assert!(notes[0].contains("only in a function's"), "{notes:?}");
        assert!(probed.goals.iter().all(|g| g.probe.is_none()), "{body}");
        assert!(record.fits && record.error.is_none(), "{record:?}");
        assert!(record.fits && record.unchecked.is_none(), "{record:?}");
        assert!(record.fits, "{record:?}");
        assert!(record.is_some_and(|p| p.fits), "{record:?}");
        assert!(steps(&probed).elaboration > steps(&filled).elaboration);
        assert!(steps(&probed).kernel > steps(&bare).kernel + steps(&filled).kernel / 2);
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!((m.status, fits), (Status::Rejected, true));
        assert_eq!(both.status, Status::HasHoles, "{:?}", both.errors);
        assert_eq!(d.status, Status::HasHoles, "{:?}", d.errors);
        assert_eq!(fits, [true, false]);
        assert_eq!(fits, [true, true]);
        assert_eq!(h.status, Status::HasHoles, "{:?}", h.errors);
        assert_eq!(head.errors[0].kind.name(), "Scope", "{:?}", head.errors);
        assert_eq!(head.status, Status::Rejected);
        assert_eq!(kernel(&probed), kernel(&bare));
        assert_eq!(m.status, Status::HasHoles, "{:?}", m.errors);
        assert_eq!(named(&c, "after").status, Status::Admitted);
        assert_eq!(named(&c, "filled").status, Status::Admitted);
        assert_eq!(named(&c, "filled").status, Status::Unsolved);
        assert_eq!(named(&c, "s1").status, Status::HasHoles);
        assert_eq!(named(&c, "s1bad").status, Status::Rejected);
        assert_eq!(named(&c, "s1bare").status, Status::Rejected);
        assert_eq!(named(&c, "sT").goals.len(), 1);
        assert_eq!(named(&c, "synthesized").status, Status::Rejected);
        assert_eq!(named(&c, "unfit").goals.len(), 1);
        assert_eq!(not_judged(named(&c, "sF")).len(), 1);
        assert_eq!(not_judged(named(&c, "synthesized")).len(), 1);
        assert_eq!(not_judged(probed).len(), 1, "{body}: {:?}", probed.notes);
        assert_eq!(notes.len(), 1, "{:?}", d.notes);
        assert_eq!(probed.status, Status::HasHoles, "{:?}", probed.errors);
        assert_eq!(refusal.expect("refused").kind.name(), "Scope");
        assert_eq!(shown, [(true, Some("N")), (false, Some("B"))]);
        assert_eq!(told("?"), (Status::HasHoles, Status::HasHoles, None));
        assert_eq!(told, [Some(false), Some(true)], "{:?}", outer.errors);
        assert_eq!(told.kind.name(), theirs.kind.name(), "{body}");
        assert_eq!(told.status, Status::HasHoles, "{:?}", told.errors);
        assert_eq!(w.status, Status::HasHoles, "{:?}", w.errors);
        filled.status != Status::Rejected,
        for (name, count, what) in [
        for (value, fits) in [("tt", true), ("ff", false), ("idf ?", true)] {
        for name in ["first", "after", "later"] {
        for name in ["head", "argument", "unfit"] {
        for name in ["head", "argument"] {
        format!("abbrev {name} : {signature}\n{name} {body}\n")
        let (probed, bare, filled) = (
        let block = |filling: &str| {
        let body = body.replace('□', filling).replace("NAME", name);
        let both = named(&c, "both");
        let c = check(&block("{! su {! ze !} !}").replace("sT leaf = ze", "sT leaf = ?"));
        let c = check(&format!(
        let c = check(&format!(
        let c = check(&format!(
        let c = check(&format!(
        let c = check(&format!(
        let c = check(&format!(
        let c = check(&format!(
        let c = check(&format!(
        let c = check(&format!(
        let c = check(&format!(
        let c = check(&format!(
        let c = check(&format!("{PRELUDE}abbrev h : N\nh = two {{! ?x !}} ze\n"));
        let c2 = check(&format!(
        let chain = "unfold shut in pair shut ze";
        let d = named(&c, "D");
        let fits = m.goals[0].probe.as_ref().is_some_and(|it| it.fits);
        let fits = |g: &antt_elab::report::Goal| g.probe.as_ref().map(|p| p.fits);
        let fits: Vec<bool> = (both.goals.iter())
        let fits: Vec<bool> = (m.goals.iter())
        let g = "(g : N → N) (q : Q ff) → N";
        let go = "m = go m\n  where\n    go : N → N\n    go ze = ze\n    go (su k) = □";
        let h = named(&c, "h");
        let h = named(&c, "h");
        let head = named(&c, "head");
        let kernel = |c: &Checked| -> Vec<String> {
        let m = named(&c, "m");
        let m = named(&c, "m");
        let more = "shut : N\nshut = ze\n";
        let mut told: Vec<_> = outer.goals.iter().map(fits).collect();
        let nb = "((X : Type 1) → X) → N";
        let notes = not_judged(d);
        let outer = named(&c, "outer");
        let probed = named(&c, "probed");
        let record = (named(&c, "t").goals.iter())
        let record = named(&probed, "first").goals[0]
        let record = probed.goals[0].probe.as_ref();
        let record = w.goals[0].probe.as_ref().expect("judged");
        let refusal = (told.goals[0].probe.as_ref()).and_then(|p| p.refusal.as_ref());
        let rest = "abbrev after : N\nafter = pair (su ze) first\nabbrev later : N → N\nlater ze = ze\nlater (su n) = later n\n";
        let shown: Vec<(bool, Option<&str>)> = (h.goals.iter())
        let steps = |c: &Checked| named(c, "first").steps;
        let told = named(&c, "told");
        let told = record.unchecked.as_deref().expect("told");
        let told = |filling: &str| {
        let w = named(&c, "w");
        let with = |filling: &str| {
        record.fits,
        return false;
        text("bare", "?"),
        text("filled", &format!("({contents})")),
        text("probed", &format!("{{! {contents} !}}")),
        told.sort();
        |d: &DeclReport| -> Vec<String> { d.errors.iter().map(|e| e.kind.name()).collect() };
        }
        }
        }
        }
        }
        };
        };
        };
        };
    (d.notes.iter().map(|(_, n)| n.as_str()))
    );
    );
    antt_terms::with_large_stack(|_| {
    antt_terms::with_large_stack(|_| {
    antt_terms::with_large_stack(|_| {
    antt_terms::with_large_stack(|_| {
    antt_terms::with_large_stack(|_| {
    antt_terms::with_large_stack(|_| {
    antt_terms::with_large_stack(|_| {
    antt_terms::with_large_stack(|_| {
    antt_terms::with_large_stack(|_| {
    antt_terms::with_large_stack(|_| {
    antt_terms::with_large_stack(|_| {
    antt_terms::with_large_stack(|_| {
    antt_terms::with_large_stack(|_| {
    antt_terms::with_large_stack(|_| {
    antt_terms::with_large_stack(|_| {
    assert!(not_judged(probed).is_empty(), "{body}: {:?}", probed.notes);
    assert_eq!(
    assert_eq!(kinds(probed), kinds(bare), "{body}");
    assert_eq!(probed.status, bare.status, "{body}: {:?}", probed.errors);
    assert_eq!(record.fits, record.refusal.is_none(), "{body}");
    c.decls.iter().find(|d| d.name == name).expect("declared")
    check_file_with(src, opts)
    if bare.status == Status::Rejected {
    if let (Some(told), Some(theirs)) = (&record.refusal, filled.errors.first()) {
    let (probed, bare, filled) = (named(&c, "probed"), named(&c, "bare"), named(&c, "filled"));
    let c = check(&src);
    let is_one = |n: &&str| antt_elab::report::note_kind(n) == Some("probe-not-judged");
    let kinds =
    let opts = CheckOptions {
    let record = (probed.goals.iter()).find_map(|g| g.probe.as_ref());
    let record = record.unwrap_or_else(|| panic!("{body}: no probe's record"));
    let src = format!(
    let text = |name: &str, filling: &str| {
    record.fits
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
    };
    };
  mk : Q b
  su : N → N
  tt ff : B
  ze : N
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
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! fits if and only if the same text with `e` in the probe's place is not rejected.
//! the declaration's status is that of the same text with a bare `?` in the probe's place; and, where that is no rejection, the probe
//! The two laws of a probe `{! e !}` that stands where a type is expected (docs/elaborator/s4 §4.7):
/// `(contents)`; `NAME` stands for the declaration's own name. Both laws are held, and what the probe was told is handed back: whether it
/// `signature` and `body`, in which `□` marks the probe's place, three times over: with `{! contents !}` there, with `?`, and with
/// A `where`-bound function has a syntax tree of its own, and a probe in it is a probe of the declaration: judged by a run of the whole
/// A probe inside another probe's contents is read as a bare hole in the outer one's run, or, where a type is synthesized, as part of the
/// A probe that gives the hole its type is judged like any other, and the holes inside it have one goal each.
/// A recursive call inside a probe: nothing of the contents is read in the declaration's own run, not by the clause compiler's scans
/// A scope error in a probe's contents is what the probe is told, and no error of the declaration; what follows the probe in the same
/// admits `first` and, for the `unfold … in` of the contents, auxiliary definitions, and all of it is
/// and what follows is reported alike.
/// are part of the text, and the inner one is judged.
/// arguments. They guard against a rejection of the first, third and fifth for what stands in their probe, and against a hole at the fourth
/// Contents that are a hole themselves: one goal, and the probe fits.
/// Contents that leave something undetermined: the text with them in place is withheld, not rejected, so the probe fits, and is told what
/// contents. It is not judged, and a note says so. But where a type is synthesized at the OUTER probe, the contents
/// declaration is scoped as ever. Where a type is synthesized the contents are part of the text, and the error is the declaration's.
/// declaration, and unread in the declaration's own run.
/// fits.
/// Five faults of probes that are about elaboration (s4 §4.7), each in both orders of its
/// In a `mutual` block of functions too.
/// note at each says so. Where a type is synthesized the probe is tried all the same, since the refusal may be for its hole, and is told if it fits.
/// Nothing is asked about the probes of a declaration, or of a `mutual` block, that is refused with its probes taken for bare holes, and a
/// of the clauses' text either. (Row 5 of the table: a call in a probe reached an induction hypothesis that no finished clause
/// Outside a function's declaration nobody judges a probe: it is read as a bare hole, and a note says so.
/// stays open.
/// the declaration's. A bare hole has nothing to go on there.
/// The goals of the holes inside a probe's contents are listed with the declaration's, in the order of the text.
/// The notes of `d` that say of a probe that it was not judged.
/// The run that judges a probe leaves nothing in the kernel or the session. Here the text with the contents in place is complete, so that run
/// though the text around the probe is wrong.
/// Two probes of one declaration are judged each alone, the other a bare hole: here each fits, and the two together would not.
/// uses, and another clause was refused for it.) And the call is judged like any: the first is structural, the second is not.
/// Where a type is SYNTHESIZED a probe's contents are part of the text, as they were: `{! f !} x` has `f`'s type, and an error in the contents is
/// withdrawn. Then `first` stands by its signature, as with a bare hole; the kernel holds the same definitions, by name and by hash;
abbrev pub app : {C : Type 0} → (C → N) → C → N
abbrev pub idf : {A : Type 0} → A → A
abbrev pub map2 : {A C : Type 0} → A → (A → C) → C
abbrev pub pair : {A : Type 0} → A → A → N
abbrev pub T : B → Type 0
abbrev pub two : N → N → N
abbrev pub useL : (b : B) → T b → Q b → N
abbrev pub useR : (b : B) → Q b → T b → N
app f b = f b
const PRELUDE: &str = "\
fn a_hole_inside_the_contents_has_its_goal() {
fn a_probe_in_a_data_declaration_is_read_as_a_bare_hole_and_said_to_be() {
fn a_probe_in_a_mutual_block() {
fn a_probe_in_a_where_bound_function() {
fn a_probe_inside_a_probes_contents() {
fn a_probe_where_no_type_is_expected_is_judged() {
fn a_recursive_call_in_a_probe_is_read_only_in_the_probes_own_run() {
fn a_scope_error_in_a_probe_is_the_probes() {
fn check(src: &str) -> Checked {
fn contents_that_are_a_hole() {
fn contents_that_leave_something_undetermined_fit_and_are_told_so() {
fn laws(signature: &str, body: &str, contents: &str) -> bool {
fn named<'c>(c: &'c Checked, name: &str) -> &'c DeclReport {
fn not_judged(d: &DeclReport) -> Vec<&str> {
fn the_probes_of_what_is_refused_are_said_not_to_be_judged() {
fn two_probes_are_judged_each_alone() {
fn what_follows_a_probe_is_as_after_a_bare_hole() {
fn what_stands_in_a_probe_does_not_move_the_declarations_status() {
fn where_a_type_is_synthesized_the_contents_are_part_of_the_text() {
idf x = x
map2 a f = f a
pair a b = ze
pub data B : Type 0 where
pub data N : Type 0 where
pub data Q (b : B) : Type 0 where
T ff = N
T tt = N → N
two a b = ze
use antt_elab::session::{CheckOptions, Checked, DeclReport, Status, check_file_with};
use antt_text::digest::Hashed as _;
useL b t q = ze
useR b q t = ze
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
