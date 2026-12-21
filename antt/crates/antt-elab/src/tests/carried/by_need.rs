// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A check over parts goes by need, and a part leaves out the bodies that no step above can unfold.

use super::*;

pub(super) type Library = Vec<(&'static str, String)>;

/// Runs the step of the library `own`, whose module is `own.Top`, over the outputs of `below`. The libraries `absent` are not at hand.
pub(super) fn top(
    room: &Room,
    (own, text): (&'static str, &str),
    at_hand: &[(&'static str, &Library)],
    (absent, below): (&[&'static str], &[&str]),
) -> (LibraryChecked, Library) {
    let name: &'static str = format!("{own}.Top").leak();
    let of_it = vec![(name, text.to_string())];
    let handed = (absent.iter().map(|library| (*library, Vec::new())))
        .chain(
            at_hand
                .iter()
                .map(|(library, it)| (*library, (*it).clone())),
        )
        .chain([(own, of_it.clone())]);
    let _ = std::fs::remove_dir_all(room.0.join(own));
    (step(room, own, &[name], handed.collect(), below), of_it)
}

/// The names of the items in `step`'s part of `Aa.Top`, and those whose bodies were left out.
fn carried_of_aa(room: &Room, step: &str) -> (Vec<String>, Vec<String>) {
    let at = room.0.join(step).join("carried").join("Aa.Top.oantt");
    let bytes = std::fs::read(at).expect("carried");
    let header = crate::artifact::Header::parse(&bytes).expect("parsed");
    let clusters = crate::carried::listed(&header, &bytes).expect("listed");
    let left_out = clusters.iter().filter(|(_, items)| {
        let items = items.clone();
        let print = move |stack| antt_text::binary::print(&items, stack).expect("printed");
        antt_terms::with_large_stack(print).contains("its body was left out")
    });
    let left_out = left_out.map(|(key, _)| key.clone()).collect();
    (clusters.into_iter().map(|(key, _)| key).collect(), left_out)
}

fn aa() -> String {
    format!(
        "{HEAD}help : N\nhelp = z\n\npub shut : N\nunfolding help\nshut = s help\n\nlow : N\nlow = z\n\nunfoldable pub open₁ : N\nunfolding low\nopen₁ = s low\n"
    )
}

#[test]
fn a_body_is_carried_only_if_a_step_above_can_unfold_it() {
    let room = Room::new("left-out");
    let (a, aa) = top(&room, ("Aa", &aa()), &[], (&[], &[]));
    assert!(a.accepted(), "{}", brief(&a));
    let over_aa = |own, text| {
        let (made, of_it) = top(&room, (own, text), &[("Aa", &aa)], (&[], &["Aa"]));
        assert!(matches!(made.carried, Some(Ok(_))), "{}", brief(&made));
        of_it
    };
    let b = over_aa(
        "Bb",
        "pub from Aa.Top use N, z, s, Path, shut\nunfoldable pub from Aa.Top use open₁\n",
    );
    let (keys, left_out) = carried_of_aa(&room, "Bb");
    assert_eq!(left_out, ["Aa.Top.shut.@unfolding"]);
    assert!(!keys.iter().any(|key| key == "Aa.Top.help"), "{keys:?}");
    // (this one passes the name on, and not the leave to unfold it)
    let g = over_aa("Gg", "pub from Aa.Top use open₁\n");
    assert_eq!(carried_of_aa(&room, "Gg").1, ["Aa.Top.open₁.@unfolding"]);
    let c = "from Bb.Top use N, z, s, Path, shut, open₁\nuse Gg.Top as G\n\npub e : Path N G.open₁ (s z)\nunfolding open₁\ne = λ _. s z\n\npub k : N\nk = shut\n";
    for below in [["Bb", "Gg"], ["Gg", "Bb"]] {
        let (c, _) = top(
            &room,
            ("Cc", c),
            &[("Bb", &b), ("Gg", &g)],
            (&["Aa"], &below),
        );
        assert!(c.accepted() && c.first_attempt.is_none(), "{}", brief(&c));
        assert!(matches!(c.carried, Some(Ok(_))), "{:?}", c.carried);
    }
}

/// A body that opens by a name of another library is carried, though no text of the step unfolds that name. One that opens by a name of its own is not.
#[test]
fn a_body_that_opens_by_another_librarys_name_is_carried() {
    let room = Room::new("opens-by");
    LIB_NOW.set(format!("{LIB}\nunfoldable pub m : U\nm = u\n"));
    let a = "from Lib use U, m\n\nabbrev pub x : U\nunfolding m\nx = m\n\nk : U\nk = m\n\nabbrev pub w : U\nunfolding k\nw = k\n";
    let (_, aa) = top(&room, ("Aa", a), &[], (&[], &[]));
    let b = "pub from Aa.Top use x, w\n";
    let (_, bb) = top(&room, ("Bb", b), &[("Aa", &aa)], (&[], &["Aa"]));
    assert_eq!(carried_of_aa(&room, "Bb").1, ["Aa.Top.w.@unfolding"]);
    let c =
        "from Lib use U, u, m\nfrom Bb.Top use x\n\npub e : Id U x u\nunfolding m\ne = Prim.refl\n";
    let (c, _) = top(&room, ("Cc", c), &[("Bb", &bb)], (&["Aa"], &["Bb"]));
    assert!(c.accepted(), "{}", brief(&c));
    LIB_NOW.set(LIB.to_string());
}

/// The help on unfolding does not try a definition whose body no step carried, and says so.
#[test]
fn the_help_on_unfolding_tries_no_body_that_was_not_carried() {
    let room = Room::new("help-not-carried");
    let (_, aa) = top(&room, ("Aa", &aa()), &[], (&[], &[]));
    let b = "pub from Aa.Top use N, z, s, Path, open₁\n";
    let (_, b) = top(&room, ("Bb", b), &[("Aa", &aa)], (&[], &["Aa"]));
    let c = "from Bb.Top use N, z, s, Path, open₁\n\npub e : Path N open₁ (s z)\ne = λ _. s z\n";
    let c = vec![("Cc.Top", c.to_string())];
    let handed = vec![("Aa", Vec::new()), ("Bb", b), ("Cc", c)];
    let c = step_as(&room, "Cc", &["Cc.Top"], handed, &["Bb"], false);
    let said = brief(&c);
    assert!(said.contains("has no body for: `open₁`"), "{said}");
    assert!(!said.contains("resource limit"), "{said}");
}

/// A body that no step carried is wanted: antt cannot tell, and says nothing against the text. (`Gg`'s part stands where `Bb`'s was.)
#[test]
fn a_body_that_was_not_carried_is_no_verdict() {
    let room = Room::new("not-carried");
    let (_, aa) = top(&room, ("Aa", &aa()), &[], (&[], &[]));
    let names = "pub from Aa.Top use N, z, s, Path\n";
    let [b, _] = [("Bb", "unfoldable "), ("Gg", "")].map(|(own, mark)| {
        let text = format!("{names}{mark}pub from Aa.Top use open₁\n");
        top(&room, (own, &text), &[("Aa", &aa)], (&[], &["Aa"])).1
    });
    let part = |step: &str| room.0.join(step).join("carried").join("Aa.Top.oantt");
    std::fs::copy(part("Gg"), part("Bb")).expect("copied");
    let c = "from Bb.Top use N, z, s, Path, open₁\n\npub e : Path N open₁ (s z)\nunfolding open₁\ne = λ _. s z\n";
    let (c, _) = top(&room, ("Cc", c), &[("Bb", &b)], (&["Aa"], &["Bb"]));
    let errors = (c.modules.iter().flat_map(|m| &m.decls)).flat_map(|d| &d.errors);
    let limits: Vec<_> = errors.map(|e| e.limit).collect();
    assert_eq!(
        limits,
        [Some(crate::elab::error::Limit::Body)],
        "{}",
        brief(&c)
    );
    assert!(c.first_attempt.is_none());
    let verdict = c.module("Cc.Top").expect("reported").verdict();
    assert_eq!(verdict, crate::session::Verdict::BodyNotHanded);
    // (a step that passes the leave to unfold it on can carry no more than it was handed)
    let d = "unfoldable pub from Bb.Top use open₁\n";
    let (d, _) = top(&room, ("Dd", d), &[("Bb", &b)], (&["Aa"], &["Bb"]));
    assert!(matches!(d.carried, Some(Ok(_))), "{}", brief(&d));
    assert_eq!(carried_of_aa(&room, "Dd").1, ["Aa.Top.open₁.@unfolding"]);
}

/// `B1` and `B2` were made over two states of `Aa`, which differ in a body alone. Each passes on a lemma that holds of its own, and the two contradict each other.
#[test]
fn statements_of_two_states_do_not_meet() {
    let room = Room::new("two-states");
    let state = |d: &str, u: &str| {
        format!(
            "{HEAD}d : N\nd = {d}\n\npub t : N\nunfolding d\nt = d\n\npub {u} : Path N t ({d})\nunfolding t\n{u} = λ _. {d}\n"
        )
    };
    let made = [("B1", "z", "u₁"), ("B2", "s z", "u₂")].map(|(own, d, u)| {
        let (a, aa) = top(&room, ("Aa", &state(d, u)), &[], (&[], &[]));
        assert!(a.accepted(), "{}", brief(&a));
        let text = format!("pub from Aa.Top use N, z, s, Path, t, {u}\n");
        let (b, of_it) = top(&room, (own, &text), &[("Aa", &aa)], (&[], &["Aa"]));
        assert!(matches!(b.carried, Some(Ok(_))), "{}", brief(&b));
        of_it
    });
    let c = "from B1.Top use N, z, s, Path, t, u₁\nfrom B2.Top use u₂\n\npub a : Path N t z\na = u₁\n\npub b : Path N t (s z)\nb = u₂\n";
    let at_hand = [("B1", &made[0]), ("B2", &made[1])];
    let (c, _) = top(&room, ("Cc", c), &at_hand, (&["Aa"], &["B1", "B2"]));
    assert!(
        brief(&c).contains(crate::carried::DISAGREE),
        "{}",
        brief(&c)
    );
}

/// A part that nothing needs stays shut, though it mentions a text that every step has.
#[test]
fn a_part_is_opened_when_it_is_needed() {
    let room = Room::new("shut-parts");
    let link = |name: &'static str, below: &str, more: &str| {
        let text = format!(
            "from Lib use U, v as l\nfrom Aa.Top use N, z\nfrom {below} use x as y\n{more}\npub x : U → N\nx = y\n\nabbrev pub w : N\nw = y l\n"
        );
        (name, text)
    };
    let aa = vec![
        (
            "Aa.Top",
            format!("from Lib use U\n\n{HEAD}pub x : U → N\nx _ = z\n"),
        ),
        link("Aa.L1", "Aa.Top", ""),
        link("Aa.L2", "Aa.L1", ""),
        link("Aa.L3", "Aa.L2", "pub from Aa.L2 use w as v\n"),
    ];
    let a = step(&room, "Aa", &["Aa.L3"], vec![("Aa", aa.clone())], &[]);
    assert!(a.accepted(), "{}", brief(&a));
    let b = "pub from Aa.Top use N\npub from Aa.L3 use x, v\n";
    let (_, b) = top(&room, ("Bb", b), &[("Aa", &aa)], (&[], &["Aa"]));
    let d = "pub from Bb.Top use N, x\n\nabbrev pub far : N\nfar = Bb.Top.v\n";
    let (_, d) = top(&room, ("Dd", d), &[("Bb", &b)], (&["Aa"], &["Bb"]));
    let e = "from Dd.Top use N, x\n\npub k : N\nk = x Lib.v\n";
    let (e, _) = top(&room, ("Ee", e), &[("Dd", &d)], (&["Aa", "Bb"], &["Dd"]));
    assert!(e.accepted() && e.first_attempt.is_none(), "{}", brief(&e));
    let shut = (e.modules.iter()).filter(|m| {
        use crate::{artifact::Validity::Unopened, session::CheckedFile::Held};
        matches!(m.checked_file, Held(Unopened { .. }))
    });
    let shut: Vec<&str> = shut.map(|m| m.name.as_str()).collect();
    assert_eq!(shut, ["Bb.Top", "Aa.L1", "Aa.L2"]);
}

/// Of a part that is open, a definition enters when it is asked for. The check says and writes what it would with all of the part in: of names that a header brings
/// and nothing uses, of the order in which definitions unfold, of a call that is shown for another function of a `mutual` block, and of what a line must unfold.
#[test]
pub(super) fn a_parts_definition_enters_when_it_is_asked_for() {
    let room = Room::new("clusters");
    let a = format!(
        "{HEAD}abbrev pub a : N\na = s z\n\nabbrev pub b : N\nb = s z\n\nabbrev pub idle : N\nidle = a\n\npub lemma : Path N a b\nlemma = λ _. a\n\npub ruleset rules = lemma\n\n\
         unfoldable pub k : N\nk = z\n\npub law : unfold k in Path N z z\nlaw = unfold k in λ _. z\n\n\
         abbrev mutual\n  pub even : N → N\n  even z = z\n  even (s n) = odd n\n  pub odd : N → N\n  odd z = z\n  odd (s n) = even n\n"
    );
    let (made, aa) = top(&room, ("Aa", &a), &[], (&[], &[]));
    assert!(made.accepted(), "{}", brief(&made));
    let b = "pub from Aa.Top use N, z, s, Path, a, b, idle, rules, even, odd, law\nunfoldable pub from Aa.Top use k\n";
    let (_, bb) = top(&room, ("Bb", b), &[("Aa", &aa)], (&[], &["Aa"]));
    let part = std::fs::read(room.0.join("Bb/carried/Aa.Top.oantt")).expect("carried");
    let its_head = crate::artifact::Header::parse(&part).expect("a head");
    let index = crate::carried::shelf::Index::of(&part, &its_head);
    let number = |name| index.cluster_of(name).expect("carried");
    let holder = index.entry(number("Aa.Top.k.@unfolding")).expect("listed");
    assert!(holder.here.contains(&(number("Aa.Top.k") as u32)));
    let head = "from Bb.Top use N, z, s, Path, a, b, idle, rules, even, law\n\nabbrev first : N\nfirst = b\n\npub c : Path N a b\nc = λ _. a\n\n";
    let wrong = "w : (n : N) → Path N (even (s n)) z\nw n = λ _. n\n\nd : N\nd = law 0\n";
    for (more, accepted) in [("", true), (wrong, false)] {
        let made = [false, true].map(|wanted| {
            SESSION_WANTED.set(wanted);
            let cc = vec![("Cc.Top", format!("{head}{more}"))];
            let handed = vec![("Aa", Vec::new()), ("Bb", bb.clone()), ("Cc", cc)];
            let _ = std::fs::remove_dir_all(room.0.join("Cc"));
            let c = step_as(&room, "Cc", &["Cc.Top"], handed, &["Bb"], false);
            SESSION_WANTED.set(false);
            assert!(c.accepted() == accepted && c.first_attempt.is_none());
            let number = |it: &str| Some(c.globals.def(c.globals.lookup(it)?)?.unfold_rank);
            assert!(number("Aa.Top.a") < number("Aa.Top.b"));
            let never = ["idle", "lemma"].map(|name| (name, false));
            for (name, asked) in [never, ["odd", "k"].map(|name| (name, !accepted))].concat() {
                let is_in = number(&format!("Aa.Top.{name}")).is_some();
                assert_eq!(is_in, asked || wanted, "{name}");
            }
            (brief(&c), files(&room.0.join("Cc")))
        });
        assert_eq!(made[0].0, made[1].0);
        let of_modules = |all: &[(PathBuf, Vec<u8>)]| {
            Vec::from_iter(all.iter().filter(|it| !it.0.ends_with("judged")).cloned())
        };
        assert!(of_modules(&made[0].1) == of_modules(&made[1].1));
    }
}

fn with_records() -> String {
    let idle = (0..9).map(|n| {
        format!(
            "pub record Idle{n} : Type 0 where\n  pub x : N\n\npub idle{n} : N\nidle{n} = z\n\n"
        )
    });
    format!(
        "mod Top {{ℓ}} where\n{HEAD}pub record Way : Type 0 where\n\npub record In : Type ℓ where\n  pub deep : N\n\npub record R : Type ℓ where\n  pub a : N\n  pub i : In\n  pub open i use *\n  hid : N\n\n\
         pub record C (A : Type 0) : Type 1 where\n  pub c : A\n\ninstance pub inst : C N\ninst = record {{ c = z }}\n\nabbrev pub the : (A : Type 0) ⦃x : C A⦄ → A\nthe A ⦃x⦄ = x.c\n\n\
         pub mk : N → R\nmk n = record {{ a = n ; i = record {{ deep = n }} ; hid = n }}\n\nunfoldable pub k : N\nk = s z\n\npattern abbrev pub one : N\none = s z\n\n\
         infixr 5 ◌⊕◌\nabbrev pub ◌⊕◌ : N → N → N\nx ⊕ y = y\n\npub lemma : Path N (z ⊕ z) z\nlemma = λ _. z\n\npub ruleset rules = lemma\n\n{}",
        String::from_iter(idle)
    )
}

/// The output of a step that shows `Aa.Top`, which is [`with_records`].
fn shown_with_records(room: &Room) -> PathBuf {
    let (made, aa) = top(room, ("Aa", &with_records()), &[], (&[], &[]));
    assert!(made.accepted(), "{}", brief(&made));
    SHOWS.set(Some("Aa.Top"));
    let b = "pub from Aa.Top use N, R, mk\npub use Aa.Top {0} as At0\n";
    top(room, ("Bb", b), &[("Aa", &aa)], (&[], &["Aa"]));
    SHOWS.set(None);
    room.0.join("Bb/carried/Aa.Top.oantt")
}

fn over_records(room: &Room, text: &str) -> LibraryChecked {
    let handed = vec![("Aa", Vec::new()), ("Cc", vec![("Cc.Top", text.into())])];
    let _ = std::fs::remove_dir_all(room.0.join("Cc"));
    step_as(room, "Cc", &["Cc.Top"], handed, &["Bb"], true)
}

/// A record enters when it is asked for, and a row is read when it is looked at. The check says and writes what it would if all of the part entered at the opening.
#[test]
pub(super) fn a_parts_rows_are_read_when_they_are_looked_at() {
    let room = Room::new("shelf");
    let at = shown_with_records(&room);
    let shelved = std::fs::read(&at).expect("carried");
    let all_in = crate::carried::with_nothing_shelved(&shelved);
    let q = "mod Top {ℓ} where\nuse Aa.Top {ℓ} as Q\nfrom Aa.Top {0} use N, z, s, Path, R, C, inst, the, one, k, rules, ◌⊕◌\n\n";
    for (text, accepted) in [
        ("pub f : Q.R → Q.N\nf r = r.deep\n", true),
        ("pub f : R → N\nf r = R.a r\n\npub g : N\ng = the N\n", true),
        ("pub f : R → N\nf r = a\n  where\n    open r use a\n", true),
        ("pub f : N → N\nf one = z\nf n = n ⊕ k\n", true),
        ("pub f : Path N (z ⊕ z) z\nf = simp (rules)\n", true),
        ("pub f : Q.R\nf = Q.mk Q.z\n\npub g : Q.In\ng = f.i\n", true),
        ("pub f : R → N\nf r = r.hid\n", false),
        ("pub f : Q.R → N\nf r = r\n", false),
        ("pub f : Q.In\nf = Q.mk\n", false),
        ("pub f : Path N k (s z)\nf = λ _. s z\n", false),
        ("pub f : Path Q.N Q.k (Q.s Q.z)\nf = λ _. Q.s Q.z\n", false),
        ("pub f : Q.In\nf = ?\n\npub g : C N → R\ng x = ?\n", false),
        ("pub f : N\nf = Q.idel3\n\npub g : N\ng = idle4\n", false),
        ("pub record In : Type 0 where\n  x : Q.In\n", false),
        (
            "from Aa.Top {0} use Way as Path\n\npub v : Prim.Path (Unit {0}) tt tt\nv = ?\n",
            false,
        ),
    ] {
        let made = [true, false].map(|on_the_shelf| {
            let part = if on_the_shelf { &shelved } else { &all_in };
            std::fs::write(&at, part).expect("written");
            let q = if text.starts_with("use") || text.starts_with("from") {
                ""
            } else {
                q
            };
            let c = over_records(&room, &format!("{q}{text}"));
            assert!(c.first_attempt.is_none(), "{text}: {:?}", c.first_attempt);
            assert_eq!(c.accepted(), accepted, "{text}: {}", brief(&c));
            let idle = c.globals.lookup_data("Aa.Top.Idle3").is_some();
            assert_eq!(idle, !on_the_shelf);
            let first = c.table.common.shelved("Aa.Top.mk");
            let shelf = first.and_then(|g| c.table.common.shelf(g));
            let read = shelf.map_or(Vec::new(), |it| it.read_so_far());
            let idle = read.iter().any(|it| it.to_lowercase().starts_with("idle"));
            assert!(!(accepted && idle), "{text}: {read:?}");
            let mut wrote = files(&room.0.join("Cc"));
            wrote.retain(|it| !it.0.ends_with("judged"));
            (brief(&c), wrote)
        });
        assert_eq!(made[0].0, made[1].0);
        assert!(made[0].1 == made[1].1, "{text}");
    }
}

/// A row that another module passes on is written by the marks of the index as it would be by the row.
#[test]
fn a_row_that_is_passed_on_is_written_as_if_it_were_read() {
    let room = Room::new("passed-on");
    let (_, aa) = top(&room, ("Aa", &with_records()), &[], (&[], &[]));
    let b = "pub from Aa.Top {0} use N, z, s, Path, R, mk\nunfoldable pub from Aa.Top {0} use k\n";
    let (_, bb) = top(&room, ("Bb", b), &[("Aa", &aa)], (&[], &["Aa"]));
    let at = room.0.join("Bb/carried/Aa.Top.oantt");
    let shelved = std::fs::read(&at).expect("carried");
    let c = "use Bb.Top as B\n\npub f : B.R\nf = B.mk\n\npub g : B.Path B.N B.k (B.s B.z)\ng = λ _. B.s B.z\n";
    let said = [crate::carried::with_nothing_shelved(&shelved), shelved].map(|part| {
        std::fs::write(&at, part).expect("written");
        brief(&top(&room, ("Cc", c), &[("Bb", &bb)], (&["Aa"], &["Bb"])).0)
    });
    assert!(
        said[0].contains("`B.R`") && said[0].contains("unfolding B.k"),
        "{}",
        said[0]
    );
    assert_eq!(said[0], said[1]);
}

/// Damage is found in what is read of a part: its head, its index, a cluster that enters, and one of which only a row is looked at.
#[test]
pub(super) fn a_part_is_held_to_its_checksums_as_it_is_read() {
    let room = Room::new("shelf-damaged");
    let at = shown_with_records(&room);
    let part = std::fs::read(&at).expect("carried");
    let text = "from Aa.Top {0} use N, k, idle1\n\npub f : N\nf = k\n";
    let index = part.windows(4).rposition(|it| it == b"APX1");
    let line = |said: &str| (part.windows(said.len())).position(|it| it == said.as_bytes());
    let row = |name: &str| line(&format!("\"name\":\"{name}\",\"pattern\""));
    for (byte, found) in [
        (None, false),
        (Some(40), true),
        (index.map(|it| it + 99), true),
        (row("k"), true),
        (row("idle1"), true),
        (row("idle2"), false),
        (line("--@ interface ").map(|it| it + 20), false),
    ] {
        let mut damaged = part.clone();
        byte.into_iter().for_each(|byte| damaged[byte] ^= 1);
        std::fs::write(&at, damaged).expect("written");
        let c = over_records(&room, text);
        assert_eq!(c.accepted(), !found, "{byte:?}: {}", brief(&c));
        // (a check that goes by the record of what was judged forgets the refusal once the part is whole again)
        let handed = || vec![("Aa", Vec::new()), ("Cc", vec![("Cc.Top", text.into())])];
        let again = || brief(&step_as(&room, "Cc", &["Cc.Top"], handed(), &["Bb"], false));
        let _ = std::fs::remove_dir_all(room.0.join("Cc"));
        let said = again();
        assert_eq!(said.is_empty(), !found, "{byte:?}: {said}");
        std::fs::write(&at, &part).expect("written");
        assert_eq!(again(), "", "{byte:?}");
    }
}

/// Of an archive that begins anywhere, a part is held without its clusters. The file can be had whole, unless it has been written anew.
#[test]
fn a_part_is_held_without_its_clusters() {
    use crate::carried::{as_one, shelf::Afar};
    let room = Room::new("afar");
    let at = shown_with_records(&room);
    let part = std::fs::read(&at).expect("carried");
    let head = crate::artifact::Header::parse(&part).expect("a head");
    let archive = archive::anywhere(&room.0.join("Bb"), None);
    let below = crate::session::Lower::of(&[]);
    let held = Afar::part(&archive, "Aa.Top", &below).expect("it has an index");
    assert!(held.len() + head.kernel_items(&part).len() < part.len());
    let (held, its_head) = as_one(vec![(held, 0)]).expect("a part");
    assert_eq!(its_head.content, head.content);
    let afar = held.2.as_ref().expect("still afar");
    assert_eq!(afar.whole(&head.content).expect("as it was").0, part);
    let again = Afar::part(&archive, "Aa.Top", &below).expect("it has an index");
    assert!((again.2.expect("afar").whole("another content")).is_err());
    let cut = part[..part.len() - 1].to_vec();
    let cut = archive::anywhere(
        &room.0.join("Bb"),
        Some(("carried/Aa.Top.oantt".into(), cut)),
    );
    assert!(Afar::part(&cut, "Aa.Top", &below).is_none());
}

/// Two copies of a cluster are told apart by their hashes, and one that is read late is held to its hash. A part with no seal is refused.
#[test]
fn a_cluster_goes_by_its_hash_and_a_part_has_a_seal() {
    use crate::carried::as_one;
    use crate::carried::shelf::{Afar, Index};
    use antt_formats::envelope::{head_digest_of, line_end, resealed, seal_of};
    let room = Room::new("cluster-hash");
    let at = shown_with_records(&room);
    let part = std::fs::read(&at).expect("carried");
    let head = crate::artifact::Header::parse(&part).expect("a head");
    let index = part.windows(4).rposition(|it| it == b"APX1");
    let index = index.expect("an index")..index.unwrap_or_default() + head.directory - 8;
    // (in the first cluster's entry: the checksum, and the hash)
    for (byte, counts) in [(8, false), (32, true), (40, true)] {
        let mut other = part.clone();
        other[index.start + 48 + byte] ^= 1;
        let sum = crate::judged::sum(&other[index.clone()]);
        other[index.end..][..8].copy_from_slice(&sum.to_le_bytes());
        let other = resealed(&other).expect("a file");
        std::fs::write(&at, &other).expect("written");
        let both = vec![(part.clone().into(), 0), (other.into(), 1)];
        assert_eq!(as_one(both).is_err(), counts, "{byte}");
        let archive = archive::anywhere(&room.0.join("Bb"), None);
        let held = Afar::part(&archive, "Aa.Top", &crate::session::Lower::of(&[]));
        let (held, head) = as_one(vec![(held.expect("it has an index"), 0)]).expect("a part");
        assert_eq!(Index::of(&held, &head).cluster(0).is_err(), counts);
    }
    let (lines, seal) = (head.head_in(&part), seal_of(&part).expect("a seal").len());
    let bare = [&part[..line_end(&part, 0)], &lines[seal..]].concat();
    let sum = format!("--@ head {}\n", head_digest_of(&bare));
    let rest = &part[line_end(&part, lines.len())..];
    let bare = [&bare, sum.as_bytes(), rest].concat();
    let why = as_one(vec![(bare.into(), 0)]).expect_err("it has no seal");
    assert!(why.contains("seal"), "{why}");
}

/// A cluster that cannot be read is no damage: the check carries nothing, and the next one goes through.
#[test]
fn a_cluster_that_cannot_be_read_leaves_no_mark() {
    let opened = archive::over_archives(&[|| {
        let room = Room::new("afar-fails");
        shown_with_records(&room);
        let text = "from Aa.Top {0} use N, k\n\npub f : N\nf = k\n";
        archive::FAILS_LATE.set(true);
        let first = over_records(&room, text);
        archive::FAILS_LATE.set(false);
        assert_eq!(first.accepted(), matches!(first.carried, Some(Ok(_))));
        FAILED.set(FAILED.get() + u32::from(!first.accepted()));
        let handed = vec![("Aa", Vec::new()), ("Cc", vec![("Cc.Top", text.into())])];
        assert!(step_as(&room, "Cc", &["Cc.Top"], handed, &["Bb"], true).accepted());
    }]);
    thread_local!(static FAILED: std::cell::Cell<u32> = const { std::cell::Cell::new(0) });
    assert!(FAILED.get() == 1 && !opened.is_empty());
}

#[test]
fn the_lines_above_a_part_are_read_off_a_head_that_is_whole() {
    let room = Room::new("shelf-lines");
    let at = shown_with_records(&room);
    let below = Below {
        dir: room.0.join("Bb"),
        modules: Default::default(),
        under: Vec::new(),
        archive: None,
    };
    assert_eq!(crate::session::lines_not_pub(&below, "Aa.Top"), Some(0));
    let mut part = std::fs::read(&at).expect("carried");
    let line = part.windows(10).position(|it| it == b"--@ part 0");
    part[line.expect("a part") + 9] ^= 1;
    std::fs::write(&at, part).expect("written");
    assert_eq!(crate::session::lines_not_pub(&below, "Aa.Top"), None);
}

/// `rw` reads a recursive call through its clause over parts too, whether the function is named or only reached, and one or two steps up.
#[test]
pub(super) fn a_functions_clauses_enter_with_it() {
    let room = Room::new("clauses");
    let a = format!(
        "{HEAD}infix 4 ◌≡◌\nabbrev pub ◌≡◌ : N → N → Type 0\n◌≡◌ a b = Path N a b\n\n\
         abbrev pub plain : N → N\nplain z = z\nplain (s n) = s (plain n)\n\nabbrev pub via : N → N\nvia n = plain n\n\n\
         abbrev mutual\n  pub even : N → N\n  even z = z\n  even (s n) = s (odd n)\n  pub odd : N → N\n  odd z = z\n  odd (s n) = s (even n)\n\n\
         unfoldable pub shut : N → N\nshut z = z\nshut (s n) = s (shut n)\n\n\
         abbrev pub out : N → N\nout n = go n\n  where\n    go : N → N\n    go z = z\n    go (s m) = s (go m)\n"
    );
    let (made, aa) = top(&room, ("Aa", &a), &[], (&[], &[]));
    assert!(made.accepted(), "{}", brief(&made));
    let pass = |from: &str| {
        format!(
            "pub from {from}.Top use N, z, s, ◌≡◌, via, even, odd, out\nunfoldable pub from {from}.Top use shut\n"
        )
    };
    let (_, bb) = top(&room, ("Bb", &pass("Aa")), &[("Aa", &aa)], (&[], &["Aa"]));
    let (_, gg) = top(
        &room,
        ("Gg", &pass("Bb")),
        &[("Bb", &bb)],
        (&["Aa"], &["Bb"]),
    );
    for (from, below) in [("Bb", &bb), ("Gg", &gg)] {
        for (call, left) in [
            ("via", "via"),
            ("even", "odd"),
            ("shut", "shut"),
            ("out", "out"),
        ] {
            for wanted in [false, true] {
                let text = format!(
                    "from {from}.Top use N, z, s, ◌≡◌, {call}, {left} as left, shut as opened\n\n\
                     pub t : (n k : N) → z ≡ k → s (left n) ≡ k → {call} (s n) ≡ z\nunfolding opened\nt n k e h = rw e h\n"
                );
                SESSION_WANTED.set(wanted);
                let absent: &[&str] = if from == "Bb" { &["Aa"] } else { &["Aa", "Bb"] };
                let (c, _) = top(&room, ("Cc", &text), &[(from, below)], (absent, &[from]));
                SESSION_WANTED.set(false);
                assert!(
                    c.accepted() && c.first_attempt.is_none(),
                    "{from} {call} {wanted}: {}",
                    brief(&c)
                );
            }
        }
    }
}

/// `Cc` found no kept clauses of `f` in a part that leaves its body out. A check that has `Aa` whole takes `Cc`'s file all the same.
#[test]
fn kept_clauses_that_a_part_left_out_are_forgiven_where_the_module_is_whole() {
    let room = Room::new("clauses-left-out");
    let a = format!("{HEAD}pub f : N → N\nf z = z\nf (s n) = s (f n)\n");
    let (_, aa) = top(&room, ("Aa", &a), &[], (&[], &[]));
    let b = "pub from Aa.Top use N, z, s, Path, f\n";
    let (_, bb) = top(&room, ("Bb", b), &[("Aa", &aa)], (&[], &["Aa"]));
    let c = "from Bb.Top use N, s, Path, f\n\npub h : (a b : N) → Path N a b → Path N (f (s a)) (f (s b))\nh a b e = first_of (rw e, cc)\n";
    let (made, cc) = top(&room, ("Cc", c), &[("Bb", &bb)], (&["Aa"], &["Bb"]));
    assert!(made.accepted(), "{}", brief(&made));
    let dd = vec![("Dd.Top", "from Cc.Top use h\n".to_string())];
    let handed = vec![("Aa", aa), ("Bb", bb), ("Cc", cc), ("Dd", dd)];
    let d = step_as(&room, "Dd", &["Dd.Top"], handed, &["Aa", "Bb", "Cc"], false);
    let taken = |m: &crate::session::ModuleReport| m.origin.taken_from_its_file().is_some();
    assert!(d.module("Cc.Top").is_some_and(taken), "{}", brief(&d));
}

/// What a step carries is the same bytes, whether it went by need, found its own files, or held all that it could.
#[test]
pub(super) fn what_is_carried_does_not_go_by_the_road() {
    let room = Room::new("roads");
    let (_, aa) = top(&room, ("Aa", &aa()), &[], (&[], &[]));
    let b = "pub from Aa.Top use N, z, s, Path, shut\nunfoldable pub from Aa.Top use open₁\n\npub t : N\nt = shut\n";
    let (_, b) = top(&room, ("Bb", b), &[("Aa", &aa)], (&[], &["Aa"]));
    let c = vec![(
        "Cc.Top",
        "pub from Bb.Top use N, t\nunfoldable pub from Bb.Top use open₁\n\npub k : N\nk = t\n"
            .to_string(),
    )];
    for (own, texts, handed, below) in [
        ("Bb", &b, vec![("Aa", aa.clone())], "Aa"),
        ("Cc", &c, vec![("Aa", Vec::new()), ("Bb", b.clone())], "Bb"),
    ] {
        let carried =
            [(true, false), (false, false), (false, true), (true, true)].map(|(anew, wanted)| {
                if anew {
                    let _ = std::fs::remove_dir_all(room.0.join(own));
                }
                SESSION_WANTED.set(wanted);
                let handed = [handed.clone(), vec![(own, texts.clone())]].concat();
                let made = step(&room, own, &[texts[0].0], handed, &[below]);
                SESSION_WANTED.set(false);
                assert!(
                    matches!(made.carried, Some(Ok(_))) && made.first_attempt.is_none(),
                    "{}",
                    brief(&made)
                );
                files(&room.0.join(own).join("carried"))
            });
        let shown = |files: &Vec<(PathBuf, Vec<u8>)>| -> Vec<String> {
            let text = |(at, bytes): &(PathBuf, Vec<u8>)| {
                format!("{}: {}", at.display(), String::from_utf8_lossy(bytes))
            };
            files.iter().map(text).collect()
        };
        for other in &carried {
            assert_eq!(shown(other), shown(&carried[0]), "{own}");
        }
    }
}

#[derive(Debug)]
struct Lends;
impl antt_terms::native::NativeExtension for Lends {
    fn name(&self) -> &'static str {
        "lends"
    }
    fn summary(&self) -> &'static str {
        "binds nothing"
    }
    fn module(&self) -> Option<antt_terms::native::NativeModule> {
        Some(antt_terms::native::NativeModule {
            name: "Prim.Native.Lends",
            source: "pub data Lent : Type 0 where\n  lent : Lent\n",
        })
    }
    fn children(&self) -> &'static [antt_terms::native::NativeModule] {
        &[antt_terms::native::NativeModule {
            name: "Prim.Native.Lends.kid",
            source: "pub data Kid : Type 0 where\n  one : Kid\n",
        }]
    }
    // (it stands for one of antt's own, which a step may enable over steps that had no registry)
    fn comes_with_antt(&self) -> bool {
        true
    }
}
static LENDS: Lends = Lends;
static ALL_NATIVE: [antt_terms::native::ExtensionRef; 1] = [&LENDS];

pub(super) fn lends() -> antt_terms::native::NativeSet {
    antt_terms::native::NativeRegistry::new(&ALL_NATIVE)
        .select("lends")
        .expect("the one extension")
}

/// A body that was left out rests on a native extension, through a module that got no part. A run without the extension does not take it.
#[test]
fn an_extension_under_a_body_that_was_left_out_is_stated() {
    let room = Room::new("native-beneath");
    let low = "from Prim.Native.Lends use Lent, lent\nfrom Aa.Nat use N, z\n\nf : Lent → N\nf lent = z\n\npub q : N\nq = f lent\n";
    let over = "pub from Aa.Nat use N\nfrom Aa.Low use q\n\npub g : N\ng = q\n";
    let aa = [("Aa.Nat", HEAD), ("Aa.Low", low), ("Aa.Top", over)];
    let aa: Library = aa.map(|(name, text)| (name, text.to_string())).into();
    NATIVES.set(Some(lends()));
    step(&room, "Aa", &["Aa.Top"], vec![("Aa", aa.clone())], &[]);
    let (_, b) = top(
        &room,
        ("Bb", "pub from Aa.Top use N, g\n"),
        &[("Aa", &aa)],
        (&[], &["Aa"]),
    );
    let c = || {
        let text = "from Bb.Top use N, g\n\npub k : N\nk = g\n";
        top(&room, ("Cc", text), &[("Bb", &b)], (&["Aa"], &["Bb"])).0
    };
    let with = c();
    assert!(with.accepted(), "{}", brief(&with));
    assert_eq!(with.cached_with_natives, ["Aa.Top", "Bb.Top"]);
    NATIVES.set(None);
    let said = brief(&c());
    assert!(
        said.contains("needs the native extension `lends`"),
        "{said}"
    );
}

/// An extension that has the set which `grind` names for itself, and none of the theorems.
#[derive(Debug)]
struct HasTheSet;
impl antt_terms::native::NativeExtension for HasTheSet {
    fn name(&self) -> &'static str {
        "has-the-set"
    }
    fn summary(&self) -> &'static str {
        "binds nothing"
    }
    fn module(&self) -> Option<antt_terms::native::NativeModule> {
        Some(antt_terms::native::NativeModule {
            name: "Prim.Native.Nat",
            source: "",
        })
    }
    fn children(&self) -> &'static [antt_terms::native::NativeModule] {
        &[antt_terms::native::NativeModule {
            name: "Prim.Native.Nat.Arith",
            source: "pub u : Unit {0}\nu = tt\n\npub ruleset arith = (u)\n",
        }]
    }
}

/// A call of `grind` imports the extension that has its theorems, though no line names it. The steps above state that, with the caller at hand or as a part.
#[test]
fn the_extension_of_a_tactics_call_is_stated_for_the_steps_above() {
    static ALL: [antt_terms::native::ExtensionRef; 1] = [&HasTheSet];
    let it = antt_terms::native::NativeRegistry::new(&ALL).select("has-the-set");
    let it = it.expect("the one extension");
    let room = Room::new("native-by-a-call");
    let low = "from Aa.Nat use N\n\npub q : N → N\nq n = first_of (grind, assumption)\n";
    let aa = [("Aa.Nat", HEAD), ("Aa.Low", low)];
    let aa: Library = aa.map(|(name, text)| (name, text.to_string())).into();
    let a = || step(&room, "Aa", &["Aa.Low"], vec![("Aa", aa.clone())], &[]);
    NATIVES.set(Some(it));
    assert!(a().accepted(), "{}", brief(&a()));
    let text = "pub from Aa.Nat use N\nfrom Aa.Low use q\n\npub g : N → N\ng = q\n";
    let (_, b) = top(&room, ("Bb", text), &[("Aa", &aa)], (&[], &["Aa"]));
    let c = || {
        let text = "from Bb.Top use N, g\n\npub k : N → N\nk = g\n";
        top(&room, ("Cc", text), &[("Bb", &b)], (&["Aa"], &["Bb"])).0
    };
    let with = c();
    assert!(with.accepted(), "{}", brief(&with));
    NATIVES.set(None);
    let said = brief(&c());
    assert!(
        said.contains("needs the native extension `has-the-set`"),
        "{said}"
    );
    assert!(!a().accepted());
}

/// A plug-in drops the refusal of a path into an extension that is not enabled. The module is stopped, so nothing is kept of it for a run that enables the extension.
#[test]
fn a_path_into_an_extension_that_is_not_enabled_stops_the_module() {
    let top = "from Sx.Syn use syntax ⟦◌⟧\nfrom Aa.Nat use N, z\n\nabbrev q : Type 0\nq = ⟦PATH else N⟧\n\np : q\np = z\n";
    for path in ["Prim.Native.Lends.Lent", "Prim.Native.Lends.kid.Kid"] {
        let room = Room::new("native-dropped");
        for natives in [None, Some(lends())] {
            let all = vec![
                ("Aa", vec![("Aa.Nat", HEAD.to_string())]),
                ("Sx", vec![("Sx.Syn", String::new())]),
                ("Cc", vec![("Cc.Top", top.replace("PATH", path))]),
            ];
            let without = natives.is_none();
            NATIVES.set(natives);
            let c = step_as(&room, "Cc", &["Cc.Top"], all, &[], false);
            NATIVES.set(None);
            let stopped = c.module("Cc.Top").expect("reported").stopped.is_some();
            assert!(stopped == without && !c.accepted(), "{path}");
        }
    }
}

/// A part does not tell of a private child. So a `use` of a child that parts lack stops the file, as the private child does where the library is at hand.
#[test]
fn a_use_of_a_child_that_parts_lack_stops_the_file() {
    let room = Room::new("child-that-parts-lack");
    let aa = [("Aa.Nat", HEAD), ("Aa.Nat.Hid", "")];
    let aa: Library = aa.map(|(name, text)| (name, text.to_string())).into();
    let roots = ["Aa.Nat", "Aa.Nat.Hid"];
    step(&room, "Aa", &roots, vec![("Aa", aa.clone())], &[]);
    let text = "pub use Aa.Nat as f\n";
    let (_, b) = top(&room, ("Bb", text), &[("Aa", &aa)], (&[], &["Aa"]));
    let text = "from Aa.Nat.Hid use x\n\npub k : Type 1\nk = Type 0\n";
    let (c, _) = top(&room, ("Cc", text), &[("Bb", &b)], (&["Aa"], &["Bb"]));
    assert!(c.module("Cc.Top").expect("reported").stopped.is_some());
}

/// A part passes on a child of an extension's module, and an item of it. A step above reads both, and a run without the extension does not take the part.
#[test]
fn a_part_passes_on_a_child_of_an_extensions_module() {
    let room = Room::new("native-child-beneath");
    let over = "pub use Prim.Native.Lends.kid\npub from Prim.Native.Lends.kid use Kid\n\npub g : Kid\ng = kid.one\n";
    let aa: Library = vec![("Aa.Top", over.to_string())];
    NATIVES.set(Some(lends()));
    step(&room, "Aa", &["Aa.Top"], vec![("Aa", aa.clone())], &[]);
    let text = "pub use Aa.Top.kid\npub from Aa.Top use Kid, g\n";
    let (_, b) = top(&room, ("Bb", text), &[("Aa", &aa)], (&[], &["Aa"]));
    let c = || {
        let text = "use Bb.Top.kid\nfrom Bb.Top use Kid, g\n\npub k : Kid\nk = g\n\npub l : Kid\nl = kid.one\n";
        top(&room, ("Cc", text), &[("Bb", &b)], (&["Aa"], &["Bb"])).0
    };
    let with = c();
    assert!(with.accepted(), "{}", brief(&with));
    NATIVES.set(None);
    let said = brief(&c());
    assert!(
        said.contains("needs the native extension `lends`"),
        "{said}"
    );
}

/// What the top step rests on is listed alike over parts, cold and warm, and with every library at hand; and each item that came without its body is listed as on trust.
#[test]
fn the_lists_of_what_is_trusted_do_not_go_by_the_road() {
    let room = Room::new("lists");
    let low = format!("{HEAD}axiom pub hid : N\n\naxiom pub idle : N\n");
    let over = "pub from Aa.Low use N\nfrom Aa.Low use hid\n\npub g : N\ng = hid\n";
    let aa = vec![("Aa.Low", low), ("Aa.Top", over.to_string())];
    step(&room, "Aa", &["Aa.Top"], vec![("Aa", aa.clone())], &[]);
    let b = "pub from Aa.Top use N, g as g'\n\npub h : N\nh = g'\n";
    let (_, b) = top(&room, ("Bb", b), &[("Aa", &aa)], (&[], &["Aa"]));
    let c = vec![(
        "Cc.Top",
        "from Bb.Top use N, h, g'\n\npub k : N\nk = h\n\npub l : N\nl = g'\n".to_string(),
    )];
    let roads = [(Vec::new(), true), (Vec::new(), false), (aa.clone(), true)];
    let lists = roads.map(|(aa, anew)| {
        if anew {
            let _ = std::fs::remove_dir_all(room.0.join("Cc"));
        }
        let below: &[&str] = if aa.is_empty() {
            &["Bb"]
        } else {
            &["Aa", "Bb"]
        };
        let handed = vec![("Aa", aa), ("Bb", b.clone()), ("Cc", c.clone())];
        let made = step(&room, "Cc", &["Cc.Top"], handed, below);
        let trust = made.globals.trust_report();
        assert!(trust.withheld.iter().all(|it| trust.on_trust.contains(it)));
        let shut = trust.withheld.iter().any(|it| it.starts_with("Aa.Top.g"));
        assert!(shut, "{below:?} {anew}: {trust:?} {}", brief(&made));
        let all: Vec<String> = (made.axioms_rested_on().iter().map(|a| a.whole_name())).collect();
        let of = ["Aa.Top", "Bb.Top", "Cc.Top"].map(|module| rested_on(&made, module));
        let verdict = made.module("Cc.Top").expect("reported").verdict();
        (all, of, verdict, trust.assumed)
    });
    assert_eq!(lists[0].1[2], ["Aa.Low.hid"]);
    assert_eq!(lists[0], lists[1]);
    assert_eq!((&lists[0].1, lists[0].2), (&lists[2].1, lists[2].2));
    // (with the library at hand, an axiom that nothing uses is listed too, as a declaration of a module that was reached)
    assert_eq!(lists[0].0, ["Aa.Low.hid"]);
}

/// A step that only passes a module on opens it, and what its statements need: not what lies under its bodies.
#[test]
fn a_module_that_is_passed_on_is_opened_without_its_imports() {
    let room = Room::new("passed-on-alone");
    let aa = [
        ("Aa.Nat", AA_NAT),
        ("Aa.L1", "filled: x : Aa.Nat.N = Aa.Nat.one"),
        ("Aa.L2", "filled: x : Aa.Nat.N = Aa.L1.x"),
        ("Aa.L3", "filled: shut : Aa.Nat.N = Aa.L2.x"),
    ];
    let aa: Library = aa.map(|(name, text)| (name, text.to_string())).into();
    let a = step(&room, "Aa", &["Aa.L3"], vec![("Aa", aa.clone())], &[]);
    assert!(a.accepted(), "{}", brief(&a));
    SHOWS.set(Some("Aa.L3"));
    let (b, _) = top(
        &room,
        ("Bb", "pub from Aa.Nat use N\n"),
        &[("Aa", &aa)],
        (&[], &["Aa"]),
    );
    SHOWS.set(None);
    assert!(
        matches!(b.carried, Some(Ok(_))) && b.first_attempt.is_none(),
        "{}",
        brief(&b)
    );
    let shut = (b.modules.iter()).filter(|m| {
        use crate::{artifact::Validity::Unopened, session::CheckedFile::Held};
        matches!(m.checked_file, Held(Unopened { .. }))
    });
    let shut: Vec<&str> = shut.map(|m| m.name.as_str()).collect();
    assert_eq!(shut, ["Aa.L1", "Aa.L2"]);
}

/// A module may unfold its own definitions, and a step above may not: what lies under them does not travel, whichever way the module was opened.
#[test]
fn an_own_leave_to_unfold_opens_nothing_above() {
    let room = Room::new("own-leave");
    let text = format!("{}\npub only : N\nonly = z\n", aa());
    let (_, aa) = top(&room, ("Aa", &text), &[], (&[], &[]));
    let b = "pub from Aa.Top use N\n\npub t : N\nt = Aa.Top.only\n";
    top(&room, ("Bb", b), &[("Aa", &aa)], (&[], &["Aa"]));
    let (keys, _) = carried_of_aa(&room, "Bb");
    assert!(!keys.iter().any(|key| key.contains("only")), "{keys:?}");
    for wanted in [false, true] {
        SHOWS.set(Some("Aa.Top"));
        SESSION_WANTED.set(wanted);
        top(
            &room,
            ("Gg", "pub from Aa.Top use N\n"),
            &[("Aa", &aa)],
            (&[], &["Aa"]),
        );
        SHOWS.set(None);
        SESSION_WANTED.set(false);
        let shut = ["Aa.Top.only.@unfolding", "Aa.Top.shut.@unfolding"];
        assert_eq!(carried_of_aa(&room, "Gg").1, shut);
    }
}

/// A step that carries takes a lower step's file in part though it lacks no library. A check that carries nothing makes that module again.
#[test]
fn a_step_that_carries_takes_a_file_in_part() {
    let room = Room::new("carries-in-part");
    let half = format!("{HEAD}pub good : N\ngood = z\n\npub ill : N\nill = N\n");
    let (_, aa) = top(&room, ("Aa", &half), &[], (&[], &[]));
    let b = vec![(
        "Bb.Top",
        "from Aa.Top use N, good\n\npub k : N\nk = good\n".to_string(),
    )];
    for carries in [true, false] {
        let _ = std::fs::remove_dir_all(room.0.join("Bb"));
        let handed = vec![("Aa", aa.clone()), ("Bb", b.clone())];
        let made = step_as(&room, "Bb", &["Bb.Top"], handed, &["Aa"], carries);
        let lower = made.module("Aa.Top").expect("reported");
        assert_eq!(lower.origin.taken_from_its_file().is_some(), carries);
        assert!(
            !lower.verdict().builds() && made.module("Bb.Top").expect("reported").all_admitted()
        );
    }
}

/// A text that is only reached is opened as others see it: what it uses for itself stays shut. A module that it passes on is opened, with what that imports.
#[test]
fn a_text_that_is_reached_opens_only_what_it_passes_on() {
    let room = Room::new("text-reached");
    let aa = [
        ("Aa.Nat", AA_NAT),
        ("Aa.L0", "filled: x : Aa.Nat.N = Aa.Nat.one"),
        ("Aa.L1", "filled: x : Aa.Nat.N = Aa.L0.x"),
        ("Aa.L2", "filled: shut : Aa.Nat.N = Aa.L1.x"),
        ("Aa.Own", "filled: x : Aa.Nat.N = Aa.Nat.one"),
        (
            "Aa.Deep",
            "from Aa.Nat use N\nfrom Aa.Own use x\npub use Aa.L2 as ns\n\npub d : N\nd = x\n",
        ),
        ("Aa.Mid", "pub from Aa.Deep use d\npub use Aa.Deep.ns\n"),
        (
            "Aa.Top",
            "pub from Aa.Mid use d\npub use Aa.Mid.ns\npub from Aa.Nat use N\n",
        ),
    ];
    let aa: Library = aa.map(|(name, text)| (name, text.to_string())).into();
    let a = step(&room, "Aa", &["Aa.Top"], vec![("Aa", aa.clone())], &[]);
    assert!(a.accepted(), "{}", brief(&a));
    let b = "from Aa.Top use N, d\nuse Aa.Top.ns\n\npub k : N\nk = d\n\npub l : N\nl = ns.shut\n";
    let handed = vec![("Aa", aa), ("Bb", vec![("Bb.Top", b.to_string())])];
    let b = step_as(&room, "Bb", &["Bb.Top"], handed, &["Aa"], false);
    assert!(b.accepted() && b.first_attempt.is_none(), "{}", brief(&b));
    let shut = (b.modules.iter()).filter(|m| {
        use crate::{artifact::Validity::Unopened, session::CheckedFile::Held};
        matches!(m.checked_file, Held(Unopened { .. }))
    });
    let mut shut: Vec<&str> = shut.map(|m| m.name.as_str()).collect();
    shut.sort();
    assert_eq!(shut, ["Aa.L0", "Aa.Own"]);
}

/// Two libraries come as statements alone, each from a step that owns nothing of them. A program refuses them if the upper one was made over another state of the lower.
#[test]
fn a_program_over_statements_alone_refuses_a_stale_library() {
    let room = Room::new("kits");
    let aa = |n: &str| -> Library {
        let text = format!(
            "{HEAD}pub c : N\nc = {n}\n\npub is : Path N c ({n})\nunfolding c\nis = λ _. {n}\n"
        );
        vec![("Aa.Top", text)]
    };
    let b = "from Aa.Top use N, z, Path, c, is\n\npub thm : Path N c z\nthm = is\n";
    let bb: Library = vec![("Bb.Top", b.to_string())];
    let kit = |own, shown, at_hand: &[(&'static str, &Library)], below: &[&str]| {
        SHOWS.set(Some(shown));
        let (made, _) = top(&room, (own, ""), at_hand, (&[], below));
        SHOWS.set(None);
        assert!(matches!(made.carried, Some(Ok(_))), "{}", brief(&made));
    };
    let program = |n: &str| {
        let text = format!(
            "from Aa.Top use N, z, s, Path, c, is\nfrom Bb.Top use thm\n\nx : Path N c z\nx = thm\n\ny : Path N c ({n})\ny = is\n"
        );
