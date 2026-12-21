// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A host's steps hand on interfaces, and the last check links them ([`crate::interface`], A HOST).

use super::by_need::Library;
use super::*;
use crate::interface::Taken;

type Files = Vec<(PathBuf, Vec<u8>)>;

/// `step` writes an interface.
fn showing(shows: Option<&'static str>, step: impl FnOnce() -> LibraryChecked) -> LibraryChecked {
    INTERFACE.set(true);
    TAKEN.set(Taken::Unlinked);
    SHOWS.set(shows);
    let made = step();
    INTERFACE.set(false);
    TAKEN.set(Taken::No);
    SHOWS.set(None);
    made
}

/// A step that writes an interface over the outputs `below`. It shows its library, unless that is `Core`, which it calls its own. It gives the library, the step's record and its folder of parts.
fn interface_of(
    room: &Room,
    (own, text): (&'static str, &str),
    (at_hand, absent): (&[(&'static str, &Library)], &[&'static str]),
    below: &[&str],
) -> (Library, Vec<u8>, Files) {
    let name: &'static str = format!("{own}.Top").leak();
    let of_it = vec![(name, text.to_string())];
    let handed = (absent.iter().map(|it| (*it, Vec::new())))
        .chain(at_hand.iter().map(|(name, it)| (*name, (*it).clone())))
        .chain([(own, of_it.clone())]);
    let _ = std::fs::remove_dir_all(room.0.join(own));
    let shown = own != "Core";
    STATEMENTS_ALONE.set(shown);
    let made = showing(shown.then_some(own), || {
        step(room, own, &[name], handed.collect(), below)
    });
    STATEMENTS_ALONE.set(false);
    assert!(matches!(made.carried, Some(Ok(_))), "{}", brief(&made));
    let folder = room.0.join(own).join("carried");
    let sum = std::fs::read(folder.join("sum")).expect("written");
    let met = made.table.interfaces().expect("it wrote one");
    (
        of_it,
        crate::interface::record(own, &sum, met),
        files(&folder),
    )
}

/// The last check, over `Core`, `Aa` and `Bb`.
fn last(room: &Room, core: &Library, text: &str, how: Taken) -> Result<LibraryChecked, String> {
    let own = vec![("Cc.Top", text.to_string())];
    let absent = ["Aa", "Bb"].map(|it| (it, Vec::new()));
    let handed = [("Core", core.clone()), ("Cc", own)];
    TAKEN.set(how);
    let handed = absent.into_iter().chain(handed).collect();
    let all = ["Core", "Aa", "Bb"];
    let made = step_if_it_opens(room, ("Cc", &["Cc.Top"]), handed, &all, false);
    TAKEN.set(Taken::No);
    made
}

const USE: &str = "from Core.Top use N, z, s, Path\n";

fn aa(k: &str, law: &str) -> String {
    format!(
        "{USE}\npub k : N\nk = {k}\n\npub law : Path N k ({law})\nunfolding k\nlaw = λ _. {law}\n\npub shut : N\nshut = z\n"
    )
}

#[test]
fn an_edit_of_an_abstract_body_moves_nothing_above_and_the_link_holds_the_steps_together() {
    let room = Room::new("linked");
    let (core, of_core, _) = interface_of(&room, ("Core", HEAD), (&[], &[]), &[]);
    let over_core = |text: &str| {
        let hand = (&[("Core", &core)][..], &[][..]);
        interface_of(&room, ("Aa", text), hand, &["Core"])
    };
    let shut = |body: &str| aa("z", "z").replace("shut = z", &format!("shut = {body}"));
    let (with_an_axiom, other) = (
        over_core(&shut("ax").replace("pub shut", "axiom ax : N\n\npub shut")).2,
        over_core(&shut("s z")).2,
    );
    let (_, of_a, parts) = over_core(&shut("z"));
    assert!(parts == other && parts != with_an_axiom);
    let b = format!("{USE}from Aa.Top use k, law\n\npub was : Path N k z\nwas = law\n");
    let hand = (&[("Core", &core)][..], &["Aa"][..]);
    let (_, of_b, _) = interface_of(&room, ("Bb", &b), hand, &["Core", "Aa"]);
    let c = format!("{USE}from Aa.Top use k\nfrom Bb.Top use was\n\npub c : Path N k z\nc = was\n");
    let linked = |all: &[&Vec<u8>]| Taken::LinkedBy(all.iter().copied().cloned().collect());
    let made = last(&room, &core, &c, linked(&[&of_core, &of_a, &of_b])).expect("linked");
    assert!(made.accepted(), "{}", brief(&made));
    assert!(made.table.interfaces().is_some_and(|it| it.linked));
    // (over what that check has left in the cache)
    let untold = last(&room, &core, &c, Taken::No).expect("it opens");
    assert!(!untold.accepted());
    let refused = |how, words| {
        let why = last(&room, &core, &c, how).err().unwrap_or_default();
        assert!(why.contains(words), "{words}: {why}");
    };
    refused(Taken::Unlinked, "is the output of a build step");
