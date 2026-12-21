// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The two laws of a probe `{! e !}` that stands where a type is expected (docs/elaborator/s4 §4.7):
//! the declaration's status is that of the same text with a bare `?` in the probe's place; and, where that is no rejection, the probe
//! fits if and only if the same text with `e` in the probe's place is not rejected.

use antt_elab::session::{CheckOptions, Checked, DeclReport, Status, check_file_with};
use antt_text::digest::Hashed as _;

const PRELUDE: &str = "\
pub data B : Type 0 where
  tt ff : B
pub data N : Type 0 where
  ze : N
  su : N → N
abbrev pub T : B → Type 0
T tt = N → N
T ff = N
pub data Q (b : B) : Type 0 where
  mk : Q b
abbrev pub useL : (b : B) → T b → Q b → N
useL b t q = ze
abbrev pub useR : (b : B) → Q b → T b → N
useR b q t = ze
abbrev pub pair : {A : Type 0} → A → A → N
pair a b = ze
abbrev pub app : {C : Type 0} → (C → N) → C → N
app f b = f b
abbrev pub idf : {A : Type 0} → A → A
idf x = x
abbrev pub two : N → N → N
two a b = ze
abbrev pub map2 : {A C : Type 0} → A → (A → C) → C
map2 a f = f a
";

fn check(src: &str) -> Checked {
    let opts = CheckOptions {
        allow_holes: true,
        ..CheckOptions::on(antt_terms::StackBudget::UNLIMITED)
    };
    check_file_with(src, opts)
}

fn named<'c>(c: &'c Checked, name: &str) -> &'c DeclReport {
    c.decls.iter().find(|d| d.name == name).expect("declared")
}

/// The notes of `d` that say of a probe that it was not judged.
fn not_judged(d: &DeclReport) -> Vec<&str> {
    let is_one = |n: &&str| antt_elab::report::note_kind(n) == Some("probe-not-judged");
    (d.notes.iter().map(|(_, n)| n.as_str()))
        .filter(is_one)
        .collect()
}

/// `signature` and `body`, in which `□` marks the probe's place, three times over: with `{! contents !}` there, with `?`, and with
/// `(contents)`; `NAME` stands for the declaration's own name. Both laws are held, and what the probe was told is handed back: whether it
/// fits.
fn laws(signature: &str, body: &str, contents: &str) -> bool {
    let text = |name: &str, filling: &str| {
        let body = body.replace('□', filling).replace("NAME", name);
        format!("abbrev {name} : {signature}\n{name} {body}\n")
    };
    let src = format!(
        "{PRELUDE}{}{}{}",
        text("probed", &format!("{{! {contents} !}}")),
        text("bare", "?"),
        text("filled", &format!("({contents})")),
    );
    let c = check(&src);
    let (probed, bare, filled) = (named(&c, "probed"), named(&c, "bare"), named(&c, "filled"));
    assert_eq!(probed.status, bare.status, "{body}: {:?}", probed.errors);
    let kinds =
        |d: &DeclReport| -> Vec<String> { d.errors.iter().map(|e| e.kind.name()).collect() };
    assert_eq!(kinds(probed), kinds(bare), "{body}");
    if bare.status == Status::Rejected {
        assert!(probed.goals.iter().all(|g| g.probe.is_none()), "{body}");
        assert_eq!(not_judged(probed).len(), 1, "{body}: {:?}", probed.notes);
        return false;
    }
    assert!(not_judged(probed).is_empty(), "{body}: {:?}", probed.notes);
    let record = (probed.goals.iter()).find_map(|g| g.probe.as_ref());
    let record = record.unwrap_or_else(|| panic!("{body}: no probe's record"));
    assert_eq!(
        record.fits,
        filled.status != Status::Rejected,
        "{body}: {record:?}"
    );
    assert_eq!(record.fits, record.refusal.is_none(), "{body}");
    if let (Some(told), Some(theirs)) = (&record.refusal, filled.errors.first()) {
        assert_eq!(told.kind.name(), theirs.kind.name(), "{body}");
    }
    record.fits
}

/// Five faults of probes that are about elaboration (s4 §4.7), each in both orders of its
/// arguments. They guard against a rejection of the first, third and fifth for what stands in their probe, and against a hole at the fourth
/// though the text around the probe is wrong.
#[test]
fn what_stands_in_a_probe_does_not_move_the_declarations_status() {
    antt_terms::with_large_stack(|_| {
        let g = "(g : N → N) (q : Q ff) → N";
        // a comparison in the contents waits for a `_` and fails later
        assert!(!laws(g, "g q = □", "useL _ g q"));
        assert!(!laws(g, "g q = □", "useR _ q g"));
        // the contents decide an outside implicit argument, and blameless text outside does not fit
        assert!(!laws("N", "= pair □ ze", "tt"));
        assert!(!laws("N", "= pair ze □", "tt"));
        assert!(laws("N", "= pair □ ze", "su ze"));
        // the text around the probe is wrong whatever fills it
        let nb = "((X : Type 1) → X) → N";
        assert!(!laws(
            nb,
            "nb = app (λ x. pair □ (nb (Type 0))) ze",
            "nb (Type 0)"
        ));
        assert!(!laws("N", "= two □ tt", "ze"));
        // the contents are right, and need the application's expected type: the look-ahead of §4.5 sees them in place
        assert!(laws("N → N × N", "n = map2 n □", "λ m. (m, m)"));
        // a hole inside the contents
        assert!(laws("N", "= pair □ ze", "idf ?"));
    })
}

/// Two probes of one declaration are judged each alone, the other a bare hole: here each fits, and the two together would not.
#[test]
fn two_probes_are_judged_each_alone() {
    antt_terms::with_large_stack(|_| {
        let c = check(&format!(
            "{PRELUDE}abbrev m : N\nm = pair {{! tt !}} {{! ze !}}\n"
        ));
        let m = named(&c, "m");
        assert_eq!(m.status, Status::HasHoles, "{:?}", m.errors);
        let fits: Vec<bool> = (m.goals.iter())
            .map(|g| g.probe.as_ref().expect("judged").fits)
            .collect();
        assert_eq!(fits, [true, true]);
    })
}

/// The goals of the holes inside a probe's contents are listed with the declaration's, in the order of the text.
#[test]
fn a_hole_inside_the_contents_has_its_goal() {
    antt_terms::with_large_stack(|_| {
        let c = check(&format!(
            "{PRELUDE}abbrev h : N\nh = two {{! pair ? tt !}} ze\n"
        ));
        let h = named(&c, "h");
        assert_eq!(h.status, Status::HasHoles, "{:?}", h.errors);
        let shown: Vec<(bool, Option<&str>)> = (h.goals.iter())
            .map(|g| (g.probe.is_some(), g.goal.as_ref().map(|t| t.glued.as_str())))
            .collect();
        assert_eq!(shown, [(true, Some("N")), (false, Some("B"))]);
    })
}

/// A recursive call inside a probe: nothing of the contents is read in the declaration's own run, not by the clause compiler's scans
/// of the clauses' text either. (Row 5 of the table: a call in a probe reached an induction hypothesis that no finished clause
/// uses, and another clause was refused for it.) And the call is judged like any: the first is structural, the second is not.
#[test]
fn a_recursive_call_in_a_probe_is_read_only_in_the_probes_own_run() {
    antt_terms::with_large_stack(|_| {
        assert!(laws("N → N", "ze = ze\nNAME (su n) = □", "NAME n"));
        assert!(!laws("N → N", "ze = ze\nNAME (su n) = □", "NAME (su n)"));
    })
}

/// The run that judges a probe leaves nothing in the kernel or the session. Here the text with the contents in place is complete, so that run
/// admits `first` and, for the `unfold … in` of the contents, auxiliary definitions, and all of it is
/// withdrawn. Then `first` stands by its signature, as with a bare hole; the kernel holds the same definitions, by name and by hash;
/// and what follows is reported alike.
#[test]
fn what_follows_a_probe_is_as_after_a_bare_hole() {
    antt_terms::with_large_stack(|_| {
        let more = "shut : N\nshut = ze\n";
        let rest = "abbrev after : N\nafter = pair (su ze) first\nabbrev later : N → N\nlater ze = ze\nlater (su n) = later n\n";
        let with = |filling: &str| {
            check(&format!(
                "{PRELUDE}{more}abbrev first : N\nfirst = two {filling} ze\n{rest}"
            ))
        };
        let chain = "unfold shut in pair shut ze";
        let (probed, bare, filled) = (
            with(&format!("{{! {chain} !}}")),
            with("?"),
            with(&format!("({chain})")),
        );
        assert!(
            !named(&filled, "first").auxiliary.is_empty(),
            "the contents bring auxiliary definitions"
        );
        let record = named(&probed, "first").goals[0]
            .probe
            .as_ref()
            .expect("judged");
        assert!(record.fits, "{record:?}");
        // (what the probe's run took, in the kernel too, is counted with the declaration's)
        let steps = |c: &Checked| named(c, "first").steps;
        assert!(steps(&probed).kernel > steps(&bare).kernel + steps(&filled).kernel / 2);
        assert!(steps(&probed).elaboration > steps(&filled).elaboration);
        for name in ["first", "after", "later"] {
            let (p, b) = (named(&probed, name), named(&bare, name));
            assert_eq!(
                (p.status, p.assumed),
                (b.status, b.assumed),
                "{name}: {:?}",
                p.errors
            );
            assert_eq!(p.depends_on_holes, b.depends_on_holes, "{name}");
            if name != "first" {
                assert_eq!(p.steps, b.steps, "{name}");
            }
        }
        let kernel = |c: &Checked| -> Vec<String> {
            (c.globals.defs().iter().flatten())
                .map(|d| (d, c.globals.lookup(&d.name).expect("held")))
                .map(|(d, id)| (&d.name, c.globals.iface_hash(id), c.globals.body_hash(id)))
                .map(|(name, iface_hash, body_hash)| format!("{name} {iface_hash:?} {body_hash:?}"))
                .collect()
        };
        assert_eq!(kernel(&probed), kernel(&bare));
    })
}

/// Where a type is SYNTHESIZED a probe's contents are part of the text, as they were: `{! f !} x` has `f`'s type, and an error in the contents is
/// the declaration's. A bare hole has nothing to go on there.
#[test]
fn where_a_type_is_synthesized_the_contents_are_part_of_the_text() {
    antt_terms::with_large_stack(|_| {
        let c = check(&format!(
            "{PRELUDE}abbrev s1 : N\ns1 = {{! idf !}} ze\nabbrev s1bare : N\ns1bare = ? ze\nabbrev s1bad : N\ns1bad = {{! tt !}} ze\n\
             abbrev both : N\nboth = two ({{! idf !}} ze) {{! tt !}}\n"
        ));
        assert_eq!(named(&c, "s1").status, Status::HasHoles);
        assert_eq!(named(&c, "s1bare").status, Status::Rejected);
        assert_eq!(named(&c, "s1bad").status, Status::Rejected);
        // (a function that antt compiles only at its second attempt, which alone reaches the probe: the first is refused at the call)
        let c2 = check(&format!(
            "{PRELUDE}abbrev s : N → N → N\ns ze m = ze\ns (su n) ze = ze\ns (su n) (su m) = two (s (su n) m) ({{! idf !}} ze)\n"
        ));
        assert_eq!(
