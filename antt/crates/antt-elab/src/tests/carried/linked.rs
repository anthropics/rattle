












            step(&room, "Aa", &["Aa.Top"], handed, &["Core"])
        "Cc.Top",
        "from Aa.Top use N, z\n\npub c : N\nc = z\n".to_string(),
        "{USE}\npub k : N\nk = {k}\n\npub law : Path N k ({law})\nunfolding k\nlaw = λ _. {law}\n\npub shut : N\nshut = z\n"
        .chain([(own, of_it.clone())]);
        .chain(at_hand.iter().map(|(name, it)| (*name, (*it).clone())))
        assert!(matches!(made.carried, Some(Ok(_))), "{:?}", made.carried);
        assert!(step_as(&room, "Cc", &["Cc.Top"], handed, &["Bb"], false).accepted());
        assert!(why.contains(words), "{words}: {why}");
        brief(&step_as(&room, "Cc", &["Cc.Top"], handed, &["Aa"], false))
        crate::interface::record(own, &sum, met),
        files(&folder),
        interface_of(&room, ("Aa", text), hand, &["Core"])
        let (core, ..) = interface_of(&room, ("Core", &core), (&[], &[]), &[]);
        let [old, new] = ["Aa", "Later"].map(|it| room.0.join(it).join("carried"));
        let _ = std::fs::remove_dir_all(room.0.join("Aa"));
        let core = format!("{HEAD}pub shut : N\nshut = {body}\n");
        let hand = (&[("Core", &core)][..], &[][..]);
        let handed = vec![("Aa", Vec::new()), ("Cc", c.clone())];
        let handed = vec![("Aa", Vec::new()), ("Cc", c.clone())];
        let handed = vec![("Aa", Vec::new()), ("Cc", vec![("Cc.Top", String::new())])];
        let handed = vec![("Core", core), ("Aa", vec![("Aa.Top", String::new())])];
        let made = showing(Some("Core"), || {
        let made = step_if_it_opens(&room, ("Cc", &["Cc.Top"]), handed, &["Aa"], carries);
        let why = last(&room, &core, &c, how).err().unwrap_or_default();
        made.err().unwrap_or_default()
        of_it,
        over_core(&shut("ax").replace("pub shut", "axiom ax : N\n\npub shut")).2,
        over_core(&shut("s z")).2,
        std::fs::read(room.0.join("Aa/carried/Core.Top.oantt")).expect("carried")
        std::fs::rename(&old, room.0.join("gone")).expect("moved");
        std::fs::rename(new, old).expect("moved");
        step(&room, "Bb", &["Bb.Top"], handed, &["Aa"])
        step(room, own, &[name], handed.collect(), below)
        TAKEN.set(how);
        TAKEN.set(Taken::LinkedBy(all.map(Clone::clone).into()));
        TAKEN.set(Taken::LinkedBy(vec![of_a.clone()]));
        });
    (
    (at_hand, absent): (&[(&'static str, &Library)], &[&'static str]),
    (own, text): (&'static str, &str),
    )
    )
    );
    )];
    // (over what that check has left in the cache)
    // `Aa` is run again in another state, and `Bb` is not. Together they would prove that `z` is `s z`.
    assert!(!untold.accepted());
    assert!(holed.is_err_and(|why| why.contains("is the output of a build step")));
    assert!(made.accepted(), "{}", brief(&made));
    assert!(made.table.interfaces().is_some_and(|it| it.linked));
    assert!(matches!(made.carried, Some(Ok(_))), "{}", brief(&made));
    assert!(parts == files(&room.0.join("Bb/carried")));
    assert!(parts == other && parts != with_an_axiom);
    assert!(refused(true).contains("nothing but an interface"));
    assert!(said[0].is_empty() && untold, "{said:?}");
    assert!(same == parts);
    assert!(shown("z") != shown("s z"));
    assert!(why.contains("changed during this check"), "{why}");
    assert_eq!(refused(false), "");
    below: &[&str],
    EVERYWHERE.set("Core");
    EVERYWHERE.set("None");
    for all in [[&of_a, &of_b], [&of_b, &of_a]] {
    format!(
    HOLES.set(false);
    HOLES.set(true);
    INTERFACE.set(false);
    INTERFACE.set(false);
    INTERFACE.set(true);
    INTERFACE.set(true);
    interface_of(&room, ("Aa", &other), (&[], &[]), &[]);
    let (_, later, _) = over_core(&aa("s z", "s z"));
    let (_, of_a, _) = interface_of(&room, ("Aa", HEAD), (&[], &[]), &[]);
    let (_, of_a, _) = interface_of(&room, ("Aa", HEAD), (&[], &[]), &[]);
    let (_, of_a, parts) = interface_of(&room, ("Aa", HEAD), (&[], &[]), &[]);
    let (_, of_a, parts) = over_core(&shut("z"));
    let (_, of_a_refused, same) = over_core(&format!("{}\nwrong : N\nwrong = N\n", shut("z")));
    let (_, of_b, _) = interface_of(&room, ("Bb", &b), hand, &["Core", "Aa"]);
    let (core, of_core, _) = interface_of(&room, ("Core", HEAD), (&[], &[]), &[]);
    let (with_an_axiom, other) = (
    let _ = std::fs::remove_dir_all(room.0.join(own));
    let absent = ["Aa", "Bb"].map(|it| (it, Vec::new()));
    let all = ["Core", "Aa", "Bb"];
    let all = linked(&[&of_core, &of_a_refused, &of_b]);
    let b = format!("{USE}from Aa.Top use k, law\n\npub was : Path N k z\nwas = law\n");
    let b = showing(Some("Aa"), || {
    let c = format!("{USE}from Aa.Top use k\nfrom Bb.Top use was\n\npub c : Path N k z\nc = was\n");
    let c = vec![(
    let c = vec![("Cc.Top", "from Aa.Top use N\n".to_string())];
    let folder = room.0.join(own).join("carried");
    let hand = (&[("Core", &core)][..], &["Aa"][..]);
    let handed = (absent.iter().map(|it| (*it, Vec::new())))
    let handed = [("Core", core.clone()), ("Cc", own)];
    let handed = absent.into_iter().chain(handed).collect();
    let handed = vec![("Aa", Vec::new()), ("Bb", vec![("Bb.Top", String::new())])];
    let handed = vec![("Aa", Vec::new()), ("Cc", c.clone())];
    let holed = step_if_it_opens(&room, ("Cc", &["Cc.Top"]), handed, &["Aa"], true);
    let linked = |all: &[&Vec<u8>]| Taken::LinkedBy(all.iter().copied().cloned().collect());
    let made = last(&room, &core, &c, linked(&[&of_core, &of_a, &of_b])).expect("linked");
    let made = showing(shown.then_some(own), || {
    let made = step();
    let made = step_if_it_opens(room, ("Cc", &["Cc.Top"]), handed, &all, false);
    let met = made.table.interfaces().expect("it wrote one");
    let name: &'static str = format!("{own}.Top").leak();
    let of_b = crate::interface::record("Bb", &sum, b.table.interfaces().expect("met"));
    let of_it = vec![(name, text.to_string())];
    let other = format!("{HEAD}pub k : N\nk = z\n");
    let over_core = |text: &str| {
    let own = vec![("Cc.Top", text.to_string())];
    let refused = |carries| {
    let refused = |how, words| {
    let room = Room::new("linked");
    let room = Room::new("linked-own");
    let room = Room::new("linked-raced");
    let room = Room::new("linked-same");
    let room = Room::new("linked-untold");
    let runs = |room: &Room| {
    let said = [Taken::LinkedBy(vec![of_a]), Taken::No].map(|how| {
    let shown = own != "Core";
    let shown = |body: &str| {
    let shut = |body: &str| aa("z", "z").replace("shut = z", &format!("shut = {body}"));
    let sum = std::fs::read(folder.join("sum")).expect("written");
    let sum = std::fs::read(room.0.join("Bb/carried/sum")).expect("written");
    let untold = last(&room, &core, &c, Taken::No).expect("it opens");
    let untold = said[1].contains("was not told to take interfaces");
    let why = refused(false);
    made
    made
    MEANWHILE.set(Some([runs, |_| {}]));
    refused(all, "no record of a step that was accepted");
    refused(linked(&[&of_a, &of_b]), "no step wrote");
    refused(linked(&[&of_core, &later, &of_b]), "that no step wrote");
    refused(linked(&[&of_core, &of_a, &later, &of_b]), "two records");
    refused(Taken::Unlinked, "is the output of a build step");
    room: &Room,
    SHOWS.set(None);
    SHOWS.set(shows);
    STATEMENTS_ALONE.set(false);
    STATEMENTS_ALONE.set(false);
    STATEMENTS_ALONE.set(shown);
    STATEMENTS_ALONE.set(true);
    std::fs::remove_dir_all(room.0.join("Cc")).expect("removed");
    std::fs::rename(room.0.join("Aa"), room.0.join("Later")).expect("moved");
    TAKEN.set(how);
    TAKEN.set(Taken::No);
    TAKEN.set(Taken::No);
    TAKEN.set(Taken::Unlinked);
    TAKEN.set(Taken::Unlinked);
    }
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
) -> (Library, Vec<u8>, Files) {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A host's steps hand on interfaces, and the last check links them ([`crate::interface`], A HOST).
/// `Bb` shows again what `Aa` shows, so their folders have one sum.
/// `step` writes an interface.
/// A module that a lower step calls its own is hashed through its bodies, also where a step above shows it.
/// A step that writes an interface over the outputs `below`. It shows its library, unless that is `Core`, which it calls its own. It gives the library, the step's record and its folder of parts.
/// Also where nothing of them would enter, over what a linked check has left in the cache.
/// The last check, over `Core`, `Aa` and `Bb`.
const USE: &str = "from Core.Top use N, z, s, Path\n";
fn a_check_that_is_not_told_takes_no_part_of_an_interface() {
fn a_linked_check_is_refused_if_a_lower_step_runs_meanwhile_or_it_hands_on_plain_parts() {
fn aa(k: &str, law: &str) -> String {
fn an_edit_of_an_abstract_body_moves_nothing_above_and_the_link_holds_the_steps_together() {
fn interface_of(
fn last(room: &Room, core: &Library, text: &str, how: Taken) -> Result<LibraryChecked, String> {
fn no_hash_ends_in_a_module_that_another_step_checked() {
fn showing(shows: Option<&'static str>, step: impl FnOnce() -> LibraryChecked) -> LibraryChecked {
fn two_steps_may_write_the_same() {
type Files = Vec<(PathBuf, Vec<u8>)>;
use crate::interface::Taken;
use super::*;
use super::by_need::Library;
}
}
}
}
}
}
}
}
}
