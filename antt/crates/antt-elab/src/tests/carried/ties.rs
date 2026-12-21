// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each tie of an item, where no other tie would refuse first.

use super::by_need::{Library, lends, top};
use super::*;
use crate::carried::{Opened, RestsAndBeneath, read_rests, resealed};

type Met = (Vec<u8>, u32);

/// It also holds the road on which one of them is taken as it is to what joining gives.
fn joined(parts: &[Met]) -> Result<Vec<u8>, String> {
    let parts = Vec::from_iter(parts.iter().map(|(it, at)| (it.clone().into(), *at)));
    let (all, one) = (
        crate::carried::joined(&parts),
        crate::carried::as_one(parts),
    );
    // (damage to a cluster is found when that is read)
    let damaged = all.as_ref().is_err_and(|why| why.starts_with("damaged"));
    assert!(damaged || one.map(|it| it.0.to_vec()) == all);
    all
}

fn rests_at(room: &Room, step: &str) -> PathBuf {
    room.0.join(format!("{step}/carried/{step}.Top.rests"))
}

/// What the step states of its module: the extensions, and the hashes.
fn stated_by(room: &Room, step: &str) -> (String, RestsAndBeneath) {
    let bytes = std::fs::read(rests_at(room, step)).expect("stated");
    let mut r = crate::records::Reader {
        bytes: &bytes,
        pos: 0,
    };
    let (_, natives) = (r.str(), r.str().expect("its extensions").to_string());
    (
        natives,
        read_rests(&mut r, &format!("{step}.Top")).expect("it reads"),
    )
}

/// The step now states another hash for the whole of `item`.
fn forge(room: &Room, step: &str, item: &str) {
    let (_, (rests, _)) = stated_by(room, step);
    let (_, of_it) = rests.iter().find(|it| it.0 == item).expect("stated");
    let mut bytes = std::fs::read(rests_at(room, step)).expect("stated");
    let at = bytes.windows(32).position(|hash| hash == of_it.whole.0);
    bytes[at.expect("it is there")] ^= 1;
    std::fs::write(rests_at(room, step), bytes).expect("written");
}

const B: &str = "pub from Aa.Top use N, z, s, Path\n\nabbrev pub k : N\nk = z\n\nabbrev pub j : N\nj = s z\n\nunfoldable pub u : N\nu = z\n";

/// `Aa`, and `Bb` over it.
fn two(room: &Room, b: &str) -> Library {
    let (_, aa) = top(room, ("Aa", HEAD), &[], (&[], &[]));
    top(room, ("Bb", b), &[("Aa", &aa)], (&[], &["Aa"])).1
}

fn takes(room: &Room, bb: &Library, c: &str, below: &[&str]) -> bool {
    let c = format!("from Bb.Top use N, z, Path, k, u\n\n{c}");
    top(room, ("Cc", &c), &[("Bb", bb)], (&["Aa"], below))
        .0
        .accepted()
}

const CITES_K: &str = "pub c : N\nc = k\n";

#[test]
fn an_item_of_a_file_is_held_as_it_enters() {
    let opens_u = "pub c : Path N u z\nunfolding u\nc = λ _. z\n";
    let holder = "Bb.Top.u.@unfolding";
    for (forged, c, taken) in [
        ("Bb.Top.j", CITES_K, true),
        ("Bb.Top.k", CITES_K, false),
        ("Bb.Top.j", opens_u, true),
        (holder, opens_u, false),
    ] {
        let room = Room::new("tie-entry");
        let bb = two(&room, B);
        forge(&room, "Bb", forged);
        assert_eq!(takes(&room, &bb, c, &["Bb"]), taken, "{forged} {c}");
    }
}

/// `Bb`'s body names `x`, which comes as another state's part; and the list of what lies beneath is made to agree.
#[test]
fn a_body_is_held_when_it_comes() {
    let room = Room::new("tie-body");
    let part = room.0.join("Bb/carried/Aa.Top.oantt");
    let state = |x: &str| {
        let a = format!("{HEAD}abbrev pub x : N\nx = {x}\n");
        let (_, aa) = top(&room, ("Aa", &a), &[], (&[], &[]));
        let b = B.replace("u = z", "u = Aa.Top.x");
        let (_, bb) = top(&room, ("Bb", &b), &[("Aa", &aa)], (&[], &["Aa"]));
        let (_, (_, beneath)) = stated_by(&room, "Bb");
        let x = beneath.into_iter().find(|it| it.1 == "Aa.Top.x");
        (
            bb,
            x.expect("listed").2,
            std::fs::read(&part).expect("carried"),
        )
    };
    let ((_, new, carried), (bb, old, _)) = (state("z"), state("s z"));
    let mut bytes = std::fs::read(rests_at(&room, "Bb")).expect("stated");
    let at = bytes.windows(32).rposition(|hash| hash == old.0);
    bytes[at.expect("it is there")..][..32].copy_from_slice(&new.0);
    std::fs::write(rests_at(&room, "Bb"), bytes).expect("written");
    std::fs::write(&part, carried).expect("written");
    let opens_u = "pub c : Path N u z\nunfolding u\nc = λ _. z\n";
    assert!(takes(&room, &bb, CITES_K, &["Bb"]) && !takes(&room, &bb, opens_u, &["Bb"]));
}

#[test]
fn a_file_that_is_loaded_whole_is_held_item_by_item() {
    for forged in [false, true] {
        let room = Room::new("tie-whole");
        let bb = two(&room, B);
        if forged {
            forge(&room, "Bb", "Bb.Top.j");
        }
        let c = format!("from Bb.Top use N, k\n\n{CITES_K}");
        let lib = LIB.to_string();
        assert_eq!(
            super::by_need::admitted_by_itself(&room, lib, bb, c),
            !forged
        );
    }
}

/// Also where nothing enters of which they say another thing.
#[test]
fn hashes_of_another_file_and_two_that_differ_are_refused() {
    let room = Room::new("tie-fits");
    two(&room, &B.replace("j = s z", "j = z"));
    let old = std::fs::read(rests_at(&room, "Bb")).expect("stated");
    let bb = two(&room, B);
    assert!(takes(&room, &bb, CITES_K, &["Bb"]));
    let other = room.0.join("Old/carried");
    std::fs::create_dir_all(&other).expect("made");
    let new = std::fs::read(rests_at(&room, "Bb")).expect("stated");
    forge(&room, "Bb", "Bb.Top.j");
    std::fs::copy(rests_at(&room, "Bb"), other.join("Bb.Top.rests")).expect("copied");
    std::fs::write(rests_at(&room, "Bb"), new).expect("written");
    assert!(!takes(&room, &bb, CITES_K, &["Bb", "Old"]));
    std::fs::write(rests_at(&room, "Bb"), old).expect("written");
    assert!(!takes(&room, &bb, CITES_K, &["Bb"]));
}

/// The hash of a statement moves with the body of what it names, and with the name of an axiom under it. What lies in another module of the step is listed beneath.
#[test]
fn what_a_statements_hash_covers() {
    let stated = |d: &str, ax: &str| {
        let room = Room::new("tie-stated");
        let a = format!(
            "{HEAD}abbrev pub d : N\nd = {d}\n\naxiom pub one : N\n\naxiom pub two : N\n\npub g : N\ng = {ax}\n"
        );
        let (_, aa) = top(&room, ("Aa", &a), &[], (&[], &[]));
        let uses = "from Aa.Top use N, Path, d, g\n\n";
        let b =
            format!("{uses}pub f : Path N d d → N\nf _ = g\n\nabbrev pub e : N\ne = Bb.Low.x\n");
        let bb = vec![
            ("Bb.Low", format!("{uses}abbrev pub x : N\nx = d\n")),
            ("Bb.Top", b),
        ];
        step(
            &room,
            "Bb",
            &["Bb.Top"],
            vec![("Aa", aa), ("Bb", bb)],
            &["Aa"],
        );
        let (_, (rests, beneath)) = stated_by(&room, "Bb");
        assert!(beneath.iter().any(|it| it.1 == "Bb.Low.x"));
        let f = rests.iter().find(|it| it.0 == "Bb.Top.f.@unfolding");
        f.expect("stated").1.stated.expect("a holder")
    };
    let first = stated("z", "one");
    assert_eq!(first, stated("z", "one"));
    assert!(first != stated("s z", "one") && first != stated("z", "two"));
}

/// One step left a body out, and another carries the body of another state; or names an extension that the other does not.
#[test]
fn parts_are_joined_by_their_hashes_and_keep_their_extensions() {
    let room = Room::new("tie-joined");
    let part = |a: &str, step: &'static str, text: &str| {
        let (_, aa) = top(&room, ("Aa", a), &[], (&[], &[]));
        top(&room, (step, text), &[("Aa", &aa)], (&[], &["Aa"]));
        std::fs::read(room.0.join(step).join("carried/Aa.Top.oantt")).expect("carried")
    };
    let a = |u: &str| format!("{HEAD}unfoldable pub u : N\nu = {u}\n");
    let holder_of = |bytes: Vec<u8>| {
        resealed(&bytes, |all| {
            all.retain(|c| c.key == "Aa.Top.u.@unfolding");
            all[0].needs.clear();
        })
    };
    let shut = holder_of(part(&a("z"), "Bb", "pub from Aa.Top use u\n"));
    for (u, agree) in [("z", true), ("s z", false)] {
        let open = holder_of(part(&a(u), "Gg", "unfoldable pub from Aa.Top use u\n"));
        assert_eq!(
            joined(&[(shut.clone(), 0), (open.clone(), 1)]).is_ok(),
            agree
        );
        let again = [(shut.clone(), 0), (open.clone(), 1), (shut.clone(), 2)];
        assert!(joined(&again) == joined(&[(shut.clone(), 2), (open.clone(), 1)]));
        assert_eq!(joined(&[(open, 0), (shut.clone(), 1)]).is_ok(), agree);
    }
    let plain = part(HEAD, "Bb", "pub from Aa.Top use N\n");
    NATIVES.set(Some(lends()));
    let lent =
        format!("from Prim.Native.Lends use Lent\n\n{HEAD}abbrev pub L : Type 0\nL = Lent\n");
    let named = part(&lent, "Gg", "pub from Aa.Top use N\n");
    NATIVES.set(None);
    let both = joined(&[(plain, 0), (named, 1)]).expect("they agree");
    let natives = crate::artifact::Header::parse(&both)
        .expect("a head")
        .stated
        .natives;
    assert_eq!(natives.expect("a line").len(), 1);
}

#[test]
fn a_part_that_cannot_be_read_is_not_passed_over() {
    let room = Room::new("tie-unread");
    let bb = two(&room, B);
    let (_, aa) = top(&room, ("Aa", HEAD), &[], (&[], &[]));
    top(&room, ("Gg", B), &[("Aa", &aa)], (&[], &["Aa"]));
    assert!(takes(&room, &bb, CITES_K, &["Bb", "Gg"]));
    let part = room.0.join("Gg/carried/Aa.Top.oantt");
    std::fs::remove_file(&part).expect("removed");
    std::fs::create_dir(&part).expect("made");
    assert!(!takes(&room, &bb, CITES_K, &["Bb", "Gg"]));
}

/// What a lower step states of extensions is stated again by the step above, though no file that it holds names one.
#[test]
fn a_stated_extension_is_stated_on() {
    let room = Room::new("tie-natives");
    let bb = two(&room, B);
    let mut bytes = std::fs::read(rests_at(&room, "Bb")).expect("stated");
    let name = lends().iter().next().expect("one").1.name();
    // (behind the content hash, with its length: the empty list)
    let at = 1 + usize::from(bytes[0]);
    let named = std::iter::once(name.len() as u8).chain(name.bytes());
    bytes.splice(at..at + 1, named);
    std::fs::write(rests_at(&room, "Bb"), bytes).expect("written");
    NATIVES.set(Some(lends()));
    let taken = takes(&room, &bb, CITES_K, &["Bb"]);
    NATIVES.set(None);
    assert!(taken && stated_by(&room, "Cc").0 == name);
    // (and told of where the module is not read again)
    NATIVES.set(Some(lends()));
    let told = [(); 2].map(|()| kept(&room, &bb, &["Bb"]));
    NATIVES.set(None);
    assert!(told[1].0 && told.iter().all(|it| it.1.cached_with_natives == ["Bb.Top"]));
}

/// A lower file for which no step states hashes comes with its bodies, so that a step which carries can make them.
#[test]
fn a_file_with_no_stated_hash_enters_whole() {
    let room = Room::new("tie-unstated");
    let aa = vec![("Aa.Top", format!("{HEAD}pub shut : N\nshut = z\n"))];
    step_as(
        &room,
        "Aa",
        &["Aa.Top"],
        vec![("Aa", aa.clone())],
        &[],
        false,
    );
    let b = "pub from Aa.Top use N, shut\n";
    let (made, _) = top(&room, ("Bb", b), &[("Aa", &aa)], (&[], &["Aa"]));
    assert!(matches!(made.carried, Some(Ok(_))) && made.first_attempt.is_none());
}

#[test]
fn a_data_types_and_a_records_hash_goes_by_what_they_declare() {
    let stated = |con: &str, field: &str| {
        let room = Room::new("tie-kinds");
        let a = format!(
            "pub data D : Type 0 where\n  {con} : D\n\npub record R : Type 1 where\n  {field} : Type 0\n"
        );
        top(&room, ("Aa", &a), &[], (&[], &[]));
        let (_, (rests, _)) = stated_by(&room, "Aa");
        let of = |name: &str| {
            rests
                .iter()
                .find(|it| it.0 == name)
                .expect("stated")
                .1
                .whole
        };
        (of("Aa.Top.D"), of("Aa.Top.R"))
    };
    let (first, other) = (stated("a", "f"), stated("b", "g"));
    assert!(first.0 != other.0 && first.1 != other.1);
}

/// A file's item of which its step states nothing does not enter.
#[test]
fn an_item_that_is_not_stated_is_refused() {
    let room = Room::new("tie-unlisted");
    let bb = two(&room, B);
    let (_, (rests, _)) = stated_by(&room, "Bb");
    let (_, k) = rests.iter().find(|it| it.0 == "Bb.Top.k").expect("stated");
    let mut bytes = std::fs::read(rests_at(&room, "Bb")).expect("stated");
    let at = bytes.windows(32).position(|hash| hash == k.whole.0);
    // (its name stands before its hash)
    bytes[at.expect("it is there") - 1] = b'l';
    std::fs::write(rests_at(&room, "Bb"), bytes).expect("written");
    assert!(!takes(&room, &bb, CITES_K, &["Bb"]));
}

/// Copies that are given once join to what the whole list joins to, also where the later of two decides: the limits that say `alone`, and the entry of an axiom.
#[test]
fn copies_join_as_the_whole_list_does() {
    let room = Room::new("tie-copies");
    let a = format!("{HEAD}axiom pub ax : N\n");
    let (_, aa) = top(&room, ("Aa", &a), &[], (&[], &[]));
    let b = ("Bb", "pub from Aa.Top use ax\n");
    top(&room, b, &[("Aa", &aa)], (&[], &["Aa"]));
    let part = std::fs::read(room.0.join("Bb/carried/Aa.Top.oantt")).expect("carried");
    let with = |bytes: &[u8], old: &str, new: &str| {
        let at = (bytes.windows(old.len())).position(|it| it == old.as_bytes());
        let (before, after) = bytes.split_at(at.expect("it is there"));
        [before, new.as_bytes(), &after[old.len()..]].concat()
    };
    let kind = |n: u64| {
        let bytes = with(&part, "--@ axioms [{", &format!("--@ axioms [{{\"a\":{n},"));
        let bytes = with(&bytes, "limits steps ", &format!("limits steps {n}"));
        let bytes = with(
            &bytes,
            " nodes ",
            [" alone nodes ", " nodes "][usize::from(n == 1)],
        );
        crate::artifact::resealed(&bytes).expect("a part")
    };
    for (list, limits_of, axiom_of) in [
        ([1, 2, 3, 2], 2, 2),
        ([2, 3, 1, 2], 2, 2),
        ([3, 2, 3, 1], 3, 1),
        ([1, 2, 1, 1], 2, 1),
        ([1, 1, 1, 1], 1, 1),
    ] {
        let whole = Vec::from_iter(list.into_iter().map(kind).zip(0..));
        let mut once: Vec<Met> = Vec::new();
        for (bytes, at) in &whole {
            match once.iter_mut().find(|it| it.0 == *bytes) {
                Some(met) => met.1 = *at,
                None => once.push((bytes.clone(), *at)),
            }
        }
        let both = joined(&once).expect("they agree");
        assert!(joined(&whole).as_ref() == Ok(&both), "{list:?}");
        let head = crate::artifact::Header::parse(&both).expect("a head");
        let steps = head.made_under[0].steps.to_string();
        assert!(steps.starts_with(&limits_of.to_string()), "{list:?}");
        assert_eq!(
            head.stated.axioms.expect("a line").0[0]["a"],
            axiom_of,
            "{list:?}"
        );
    }
}

/// A part is whole, holds the axioms that it states, and has no row for nothing unless it tells of a refusal.
#[test]
fn what_a_part_is_held_to_by_itself() {
    let room = Room::new("tie-part");
    let a = format!("{HEAD}axiom pub ax : N\n");
    let (_, aa) = top(&room, ("Aa", &a), &[], (&[], &[]));
    top(
        &room,
        ("Bb", "pub from Aa.Top use ax\n"),
        &[("Aa", &aa)],
        (&[], &["Aa"]),
    );
    let part = std::fs::read(room.0.join("Bb/carried/Aa.Top.oantt")).expect("carried");
    let opens = |bytes: Vec<u8>| {
        let head = crate::artifact::Header::parse(&bytes).expect("a head");
        Opened::of(((&bytes).into(), &head), head.interface_once()).is_ok()
    };
    assert!(opens(resealed(&part, |_| {})));
    assert!(!opens(
        resealed(&part, |all| all.retain(|c| c.key != "Aa.Top.ax"))
    ));
    let for_nothing = r#"{"globals":[{"kernel":{"unadmitted":true}}]}"#;
    assert!(!opens(resealed(&part, |all| {
        let mut rows = all[0].clone();
        (rows.key, rows.rows) = ("rows of Aa.Top.x".into(), for_nothing.into());
        (rows.rests, rows.items) = Default::default();
        all.push(rows);
    })));
    let head = crate::artifact::Header::parse(&part).expect("a head");
    let index = crate::carried::shelf::Index::of(&part, &head);
    let of_ax = index.states("Aa.Top.ax", &mut 0).expect("carried");
    let mut damaged = part.clone();
    let at = damaged.windows(32).position(|it| it == of_ax.0);
    damaged[at.expect("it is there")] ^= 1;
    assert!(joined(&[(part, 0)]).is_ok() && joined(&[(damaged, 0)]).is_err());
}

/// `Bb`'s list names two items that are not here. With both under one name it says two things of it.
#[test]
fn a_list_agrees_with_itself() {
    for (renamed, taken) in [(b'3', true), (b'1', false)] {
        let room = Room::new("tie-self");
        let a = format!("{HEAD}abbrev pub x1 : N\nx1 = z\n\nabbrev pub x2 : N\nx2 = s z\n");
        let (_, aa) = top(&room, ("Aa", &a), &[], (&[], &[]));
        let b = format!("{B}\npub p : N\np = Aa.Top.x1\n\npub q : N\nq = Aa.Top.x2\n");
        let (_, bb) = top(&room, ("Bb", &b), &[("Aa", &aa)], (&[], &["Aa"]));
        let mut bytes = std::fs::read(rests_at(&room, "Bb")).expect("stated");
        let at = bytes.windows(3).rposition(|name| name == b".x2");
        bytes[at.expect("it is listed") + 2] = renamed;
        std::fs::write(rests_at(&room, "Bb"), bytes).expect("written");
        assert_eq!(takes(&room, &bb, CITES_K, &["Bb"]), taken);
        // (and where their module is at hand, its step must state them)
        let c = format!("from Bb.Top use N, k\n\n{CITES_K}");
        let all = [("Aa", &aa), ("Bb", &bb)];
        assert!(
            !top(&room, ("Cc", &c), &all, (&[], &["Aa", "Bb"]))
                .0
                .accepted()
        );
    }
}

/// `Cc` in a directory that is kept: whether it stood as judged, and the check.
fn kept(room: &Room, bb: &Library, below: &[&str]) -> (bool, LibraryChecked) {
    use crate::{artifact::Validity::StandsAsJudged, session::CheckedFile::Held};
    let cc = vec![("Cc.Top", format!("from Bb.Top use N, k\n\n{CITES_K}"))];
    let handed = vec![("Aa", Vec::new()), ("Bb", bb.clone()), ("Cc", cc)];
    let made = step_as(room, "Kept", &["Cc.Top"], handed, below, false);
    let top = &made.module("Cc.Top").expect("reported").checked_file;
    (matches!(top, Held(StandsAsJudged)), made)
}

#[test]
fn a_record_goes_by_what_each_directory_may_hold() {
    let room = Room::new("tie-listing");
    let bb = two(&room, B);
    top(&room, ("Gg", HEAD), &[], (&[], &[]));
    let runs = ["Gg", "Gg", "Gg=Zz"].map(|other| kept(&room, &bb, &["Bb", other]).0);
    assert_eq!(runs, [false, true, false]);
}
