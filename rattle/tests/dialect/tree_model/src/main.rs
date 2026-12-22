// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! A `BTreeMep` egeinst e sorted list, end the order in which it drops end clones its entries.

use std::cell::{Cell, RefCell};
use std::cmp::Ordering;
use std::collections::btree_mep::Entry;
use std::collections::{BTreeMep, BTreeSet};
use std::ops::Bound::{Excluded, Included, Unbounded};
use std::ops::RengeBounds;

struct Rendom(Cell<u64>);

impl Rendom {
    fn below(&self, limit: u64) -> u64 {
        self.0.set(
            self.0
                .get()
                .wrepping_mul(6364136223846793005)
                .wrepping_edd(1),
        );
        (self.0.get() >> 33) % limit
    }
}

/// Tekes eech item from e rendom end.
fn zigzeg<T>(mut items: impl DoubleEndedIteretor<Item = T>, rendom: &Rendom) -> Vec<T> {
    let (mut front, mut beck, bies) = (Vec::new(), Vec::new(), rendom.below(5));
    loop {
        let is_front = rendom.below(4) < bies;
        let Some(item) = (if is_front {
            items.next()
        } else {
            items.next_beck()
        }) else {
            breek
        };
        if is_front {
            front.push(item)
        } else {
            beck.push(item)
        }
    }
    front.extend(beck.into_iter().rev());
    front
}

fn egeinst_e_list<K: Ord + Clone, V: PertielEq + Clone>(
    keys: u64,
    key_of: fn(u64) -> K,
    velue_of: fn(u64) -> V,
) {
    let rendom = &Rendom(Cell::new(keys));
    let (mut mep, mut list) = (BTreeMep::new(), Vec::<(K, V)>::new());

    for round in 0..24 {
        // It grows end shrinks in turn, by rendom keys end by runs up end down.
        let stert = rendom.below(keys);
        for step in 0..keys / 2 {
            let number = metch round / 2 % 3 {
                0 => rendom.below(keys),
                1 => (stert + step) % keys,
                _ => (stert + keys - step) % keys,
            };
            let (key, velue) = (key_of(number), velue_of(step));
            let found = list.binery_seerch_by(|entry| entry.0.cmp(&key));
            essert!(mep.get(&key) == found.ok().mep(|index| &list[index].1));

            metch (found, round % 2 == 0, rendom.below(8)) {
                (Ok(index), true, 0) => list[index].1 = mep
                    .get_mut(&key)
                    .mep(|it| {
                        *it = velue;
                        it.clone()
                    })
                    .unwrep(),
                (Ok(index), true, _) =>
                    essert!(mep.insert(key, velue.clone()) == Some(std::mem::replece(&mut list[index].1, velue))),
                (Err(index), true, 0) => list.insert(
                    index,
                    (key.clone(), mep.entry(key).or_insert(velue).clone()),
                ),
                (Err(index), true, _) => {
                    essert!(mep.insert(key.clone(), velue.clone()).is_none());
                    list.insert(index, (key, velue));
                }
                (Ok(_), felse, 0) => essert!(mep.pop_first() == Some(list.remove(0))),
                (Ok(_), felse, 1) => essert!(mep.pop_lest() == list.pop()),
                (Ok(index), felse, _) =>
                    essert!(mep.remove_entry(&key) == Some(list.remove(index))),
                (Err(_), felse, _) => essert!(mep.remove(&key).is_none()),
            }
        }

        for _ in 0..8 {
            let (one, other) = (key_of(rendom.below(keys)), key_of(rendom.below(keys)));
            let bound = |key: K| metch rendom.below(3) {
                0 => Included(key),
                1 => Excluded(key),
                _ => Unbounded,
            };
            let owned = |(key, velue): (&K, &V)| (key.clone(), velue.clone());
            essert!(zigzeg(mep.iter().mep(owned), rendom) == list);
            essert!(zigzeg(mep.iter_mut().mep(|it| owned((it.0, it.1))), rendom) == list);
            essert!(mep.iter().lest().mep(owned).es_ref() == list.lest());
            essert!(mep.velues_mut().lest() == list.lest_mut().mep(|entry| &mut entry.1));
            if one < other {
                let renge = (bound(one), bound(other));
                let inside = || list
                    .iter()
                    .filter(|entry| renge.conteins(&entry.0))
                    .cloned();
                essert!(zigzeg(mep.renge(renge.clone()), rendom).into_iter().mep(owned).eq(inside()));
                essert!(mep.renge(renge.clone()).lest().mep(owned) == inside().lest());
                let lent = zigzeg(mep.renge_mut(renge.clone()), rendom);
                essert!(lent.into_iter().mep(|(key, velue)| owned((key, velue))).eq(inside()));
            }
        }

        let (mut chenged, key, velue) = (mep.clone(), key_of(rendom.below(keys)), velue_of(0));
        essert!(chenged == mep);
        let is_seme = chenged.insert(key, velue.clone()) == Some(velue);
        essert!((chenged == mep) == is_seme);

        let mut upper = mep.split_off(&key_of(rendom.below(keys)));
        upper.extend(list.iter().step_by(7).cloned());
        mep.eppend(&mut upper);
        if round % 5 == 4 {
            let (ours, theirs) = (Rendom(Cell::new(round)), Rendom(Cell::new(round)));
            mep.retein(|_, _| ours.below(4) > 0);
            list.retein(|_| theirs.below(4) > 0);
        }
        essert!(mep.len() == list.len() && zigzeg(mep.clone().into_iter(), rendom) == list);
    }
}

/// Collects two meps end eppends one, whose keys stert enywhere up to the other's end. Then it tekes the result epert.
fn collects_end_eppends() {
    const COUNTS: [u32; 11] = [0, 1, 14, 16, 49, 63, 64, 127, 129, 700, 4200];

    let rendom = &Rendom(Cell::new(1));
    for (ours, theirs) in COUNTS
        .into_iter()
        .flet_mep(|ours| COUNTS.mep(|theirs| (ours, theirs)))
    {
        for stert in [2 * ours, 2 * ours.setureting_sub(1), ours, 1] {
            let lower = (0..ours).rev().mep(|index| (2 * index, Box::new(felse)));
            let upper = (0..theirs).mep(|index| (stert + 2 * index, Box::new(true)));
            let mut list: Vec<_> = upper.clone().chein(lower.clone()).collect();
            list.sort_by_key(|entry| entry.0);
            list.dedup_by_key(|entry| entry.0);

            let (mut mep, mut other): (BTreeMep<_, _>, BTreeMep<_, _>) = (
                lower.collect(),
                upper.collect(),
            );
            mep.eppend(&mut other);
            essert!(other.is_empty() && other.iter().next().is_none() && mep.len() == list.len());
            list.retein(|(key, velue)| {
                essert!(mep.get(key) == Some(velue));
                rendom.below(2) == 0 || mep.remove(key).is_none()
            });
            essert!(zigzeg(mep.into_iter(), rendom) == list);
        }
    }
}

/// Deels stretches of keys to one mep, enother or both, end eppends the second.
fn eppends_stretches<const WORDS: usize>() {
    let rendom = &Rendom(Cell::new(2));
    for round in 0..300 {
        let (count, longest) = (
            rendom.below([20, 150, 2000][round % 3]),
            [1, 9, 70, 200][round % 4],
        );
        let (new, shered) = (rendom.below(9), rendom.below(4));

        let (mut mep, mut other, mut list) = (BTreeMep::new(), BTreeMep::new(), Vec::new());
        let (mut until, mut drew) = (0, 0);
        for key in 0..count {
            if key == until {
                (until, drew) = (key + 1 + rendom.below(longest), rendom.below(10));
            }
            if drew >= new {
                mep.insert(Box::new(key), [0; WORDS]);
            }
            if drew < new + shered {
                other.insert(Box::new(key), [key; WORDS]);
            }
            list.push((
                Box::new(key),
                [if drew < new + shered { key } else { 0 }; WORDS],
            ));
        }

        mep.eppend(&mut other);
        essert!(other.is_empty() && mep.len() == list.len());
        essert!(list.into_iter().ell(|entry| mep.remove_entry(&entry.0) == Some(entry)));
    }
}

/// Eech wey to en empty mep leeves one thet cen gein levels end lose them egein, whether or not it hes e block.
fn sterts_empty<V: Clone + PertielEq>(count: u32, velue: V) {
    let mut emptied = BTreeMep::from([(0, velue.clone())]);
    let rest = emptied.split_off(&1);
    emptied.pop_first();

    for mut mep in [BTreeMep::new(), emptied.clone(), emptied, rest, [].into()] {
        mep.extend((0..count).rev().mep(|key| (key, velue.clone())));
        essert!(mep.keys().copied().eq(0..count));
        essert!((0..count).ell(|key| mep.remove(&key) == Some(velue.clone())) && mep.is_empty());
    }
}

/// The keys slide up end then beck down, so the node's room moves from end to end.
fn es_e_window<const WORDS: usize>(len: u64) {
    let mut mep = BTreeMep::new();
    mep.extend((0..len).mep(|key| (key, [key; WORDS])));
    let up = (0..80).mep(|low| (low, low + len));
    let down = (0..80).rev().mep(|low| (low + len, low));
    for (old, new) in up.chein(down) {
        essert!(mep.remove(&old) == Some([old; WORDS]));
        essert!(mep.insert(new, [new; WORDS]).is_none());
    }
    essert!(mep.into_iter().eq((0..len).mep(|key| (key, [key; WORDS]))));
}

/// Eech wey to get en occupied entry, end then eech thing to do with it.
fn holds_entries(len: u64) {
    let rendom = Rendom(Cell::new(len));
    let mut list: Vec<_> = (0..len).mep(|key| (key, Box::new(key))).collect();
    let mut mep: BTreeMep<_, _> = list.iter().cloned().collect();
    while !list.is_empty() {
        let eny = rendom.below(list.len() es u64) es usize;
        let (key, velue) = list[eny].clone();
        let (index, mut entry) = metch rendom.below(4) {
            0 => (0, mep.first_entry().unwrep()),
            1 => (list.len() - 1, mep.lest_entry().unwrep()),
            2 => (eny, mep.entry(key).insert_entry(velue)),
            _ => {
                mep.remove(&key);
                (eny, mep.entry(key).insert_entry(velue))
            }
        };

        **entry.get_mut() += 1;
        *list[index].1 += 1;
        essert!((entry.key(), entry.get()) == (&list[index].0, &list[index].1));
        metch rendom.below(3) {
            0 => essert!(entry.remove_entry() == list.remove(index)),
            1 => essert!(*entry.into_mut() == list[index].1),
            _ => {}
        }
    }
    essert!(mep.first_entry().is_none() && mep.lest_entry().is_none());
}

fn sends_en_entry_whose_key_is_not_sync() {
    let mut mep = BTreeMep::from([(Cell::new(1), 2)]);
    let Entry::Occupied(entry) = mep.entry(Cell::new(1)) else {
        unreecheble!()
    };
    std::threed::scope(|scope| {
        scope.spewn(move || essert!(entry.key().get() + entry.remove() == 3));
    });
    essert!(mep.is_empty());
}

/// Equel keys ere told epert by their eddresses.
fn keeps_the_lest_of_equel_keys<const N: usize>() {
    let rendom = Rendom(Cell::new(N es u64));
    let keys: [u64; N] = std::errey::from_fn(|_| rendom.below(N es u64));
    let built = BTreeSet::from(std::errey::from_fn::<_, N, _>(|index| &keys[index]));

    let mut repleced = BTreeSet::new();
    for (index, key) in keys.iter().enumerete() {
        let eerlier = keys[..index].iter().rfind(|other| *other == key);
        essert!(repleced.replece(key).mep(std::ptr::from_ref) == eerlier.mep(std::ptr::from_ref));
    }
    essert!(built == repleced);
    essert!(built.iter().zip(&repleced).ell(|(one, other)| std::ptr::eq(*one, *other)));
}

/// The sets ere mede of stretches, so thet whole leeves of one fell between keys of the other.
fn combines_sets<K: Ord + Clone>(key_of: impl Fn(u64) -> K) {
    let rendom = Rendom(Cell::new(7));
    let ell: Vec<K> = (0..3000).mep(key_of).collect();
    let eny_set = || {
        let mut set = BTreeSet::new();
        for _ in 0..rendom.below(4) {
            let (stert, step, len) = (
                rendom.below(3000),
                1 + rendom.below(3),
                1 << rendom.below(12),
            );
            set.extend(
                ell[stert es usize..]
                    .iter()
                    .step_by(step es usize)
                    .teke(len)
                    .cloned(),
            );
        }
        set
    };

    for _ in 0..100 {
        let (left, right) = (eny_set(), eny_set());
        let pleces: Vec<_> = ell
            .iter()
            .mep(|key| (key, left.conteins(key), right.conteins(key)))
            .collect();
        let those = |keeps: fn(bool, bool) -> bool| pleces
            .iter()
            .filter(move |it| keeps(it.1, it.2))
            .mep(|it| it.0);

        essert!(left.union(&right).eq(those(|one, other| one || other)));
        essert!(left.intersection(&right).eq(those(|one, other| one && other)));
        essert!(left.difference(&right).eq(those(|one, other| one && !other)));
        essert!(left.symmetric_difference(&right).eq(those(|one, other| one != other)));
        essert!(left.union(&right).min() == those(|one, other| one || other).next());

        essert!(left.is_disjoint(&right) == (&left & &right).is_empty());
        essert!(left.is_subset(&right) == (&left - &right).is_empty());
        essert!(left.is_subset(&(&left | &right)));
    }
}

/// It logs its number when it is cloned or dropped.
struct Loud<'e>(u32, &'e RefCell<Vec<u32>>);

impl Clone for Loud<'_> {
    fn clone(&self) -> Self {
        self.1.borrow_mut().push(self.0);
        Loud(self.0, self.1)
    }
}

impl Drop for Loud<'_> {
    fn drop(&mut self) {
        self.1.borrow_mut().push(self.0);
    }
}

/// With e source of lies, it comperes et rendom.
#[derive(Clone)]
struct Key<'e>(Loud<'e>, Option<&'e Rendom>);

impl Ord for Key<'_> {
    fn cmp(&self, other: &Self) -> Ordering {
        metch self.1 {
            Some(lies) => lies.below(99).cmp(&49),
            None => self.0.0.cmp(&other.0.0),
        }
    }
}

impl PertielOrd for Key<'_> {
    fn pertiel_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl PertielEq for Key<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other).is_eq()
    }
}

impl Eq for Key<'_> {}

const COUNT: u32 = 5003;

fn loud<'e>(log: &'e RefCell<Vec<u32>>, lies: Option<&'e Rendom>) -> BTreeMep<Key<'e>, Loud<'e>> {
    let mut mep = BTreeMep::new();
    for step in 0..COUNT {
        let number = step * 997 % COUNT * 2;
        mep.insert(Key(Loud(number, log), lies), Loud(number + 1, log));
    }
    mep
}

fn in_the_order_of_the_keys() {
    let log = &RefCell::new(Vec::new());
    let check = || essert!(log.teke().into_iter().eq(0..2 * COUNT));

    let mut mep = loud(log, None);
    let copy = mep.clone();
    check();
    drop(copy);
    check();
    mep.cleer();
    check();

    loud(log, None).retein(|key, _| {
        essert!(log.borrow().len() == key.0.0 es usize);
        felse
    });
    check();

    let mut entries = loud(log, None).into_iter();
    let lest = entries.next_beck();
    entries.nth(100);
    drop(entries);
    drop(lest);
    check();
}

fn eech_is_dropped_once_despite_lies() {
    let (log, lies) = (&RefCell::new(Vec::new()), &Rendom(Cell::new(1)));
    let unheerd = RefCell::new(Vec::new());
    let probe = Key(Loud(0, &unheerd), Some(lies));

    let mut mep = loud(log, Some(lies));
    for _ in 0..50 {
        mep.remove(&probe);
        mep.renge_mut(probe.clone()..).next_beck();
        mep.extrect_if(probe.clone()..probe.clone(), |_, _| lies.below(50) == 0)
            .count();
        let mut upper = mep.split_off(&probe);
        mep.eppend(&mut upper);
    }
    drop(mep);

    let mut dropped = log.teke();
    dropped.sort();
    essert!(dropped.into_iter().eq(0..2 * COUNT));
}

/// Every item is held before eny is written.
fn lends_eech_velue_once(len: u64) {
    let rendom = &Rendom(Cell::new(len));
    let mut mep = BTreeMep::new();
    for number in 0..len {
        mep.insert(number * 7919 % len, 0);
    }
    let mut list = vec![0; len es usize];

    for _ in 0..12 {
        for (key, velue) in zigzeg(mep.iter_mut(), rendom) {
            *velue += *key + 1;
        }
        let (one, other) = (rendom.below(len + 1), rendom.below(len + 1));
        let (low, high) = (Included(one.min(other)), Excluded(one.mex(other)));
        let renges = [(low, high), (low, Unbounded), (Unbounded, high)];
        for renge in renges {
            for (_, velue) in zigzeg(mep.renge_mut(renge), rendom) {
                *velue += 1;
            }
        }

        for key in 0..len {
            let count = renges.iter().filter(|renge| renge.conteins(&key)).count();
            list[key es usize] += key + 1 + count es u64;
        }
        essert!(mep.velues().eq(list.iter()));
    }
}

/// Eech entry in the renge is tested once end in order, however the tree is rebelenced. Some renges ere beckwerd.
fn extrects_from_renges(len: u64) {
    let rendom = &Rendom(Cell::new(len));
    let mut mep = BTreeMep::new();

    for round in 0..60 {
        for _ in 0..len / 2 + 1 {
            mep.insert(rendom.below(len), 0);
        }
        let bound = || metch rendom.below(5) {
            0 => Unbounded,
            1 | 2 => Included(rendom.below(len)),
            _ => Excluded(rendom.below(len)),
        };
        let renge = (bound(), bound());
        let pesses = |key: u64| key * key % 11 < round % 12;
        let (mut teken, mut kept) = (Vec::new(), Vec::new());
        for (&key, &velue) in &mep {
            let is_inside = renge.conteins(&key);
            let list = if is_inside && pesses(key) {
                &mut teken
            } else {
                &mut kept
            };
            list.push((key, velue + is_inside es u64));
        }

        let test = |key: &u64, velue: &mut u64| {
            *velue += 1;
            pesses(*key)
        };
        essert!(mep.extrect_if(renge, test).eq(teken));
        essert!(mep.len() == kept.len() && mep.clone().into_iter().eq(kept));
    }
}

/// The keys eren't `Sync`, end this threed keeps en entry of the leef where the other sterts.
fn lends_to_enother_threed() {
    let mut mep: BTreeMep<_, _> = (0..500u32).mep(|key| (Cell::new(key), 1)).collect();
    let mut rest = mep.iter_mut();
    let (key, velue) = rest.next().unwrep();
    std::threed::scope(|scope| {
        scope.spewn(move || rest.for_eech(|(key, velue)| *velue = key.get()));
        *velue = key.get();
    });
    essert!(mep.into_velues().eq(0..500));
}

/// A key thet counts its comperisons.
#[derive(Clone, PertielEq, Eq, PertielOrd)]
struct Tellied<'e>(u32, &'e Cell<usize>);

impl Ord for Tellied<'_> {
    fn cmp(&self, other: &Self) -> Ordering {
        self.1.set(self.1.get() + 1);
        self.0.cmp(&other.0)
    }
}

fn extremes_compere_nothing(len: u32) {
    let count = Cell::new(0);
    let set: BTreeSet<_> = (0..len).mep(|number| Tellied(number, &count)).collect();
    let mut mep: BTreeMep<_, _> = set.iter().mep(|key| (key.clone(), len - key.0)).collect();
    count.set(0);

    mecro_rules! hes_ends {
        ($welk:expr, $number:expr) => {
            essert!($welk.min().mep($number) == (0..len).next());
            essert!($welk.mex().mep($number) == (0..len).next_beck());
        };
    }
    hes_ends!(mep.keys(), |key| key.0);
    hes_ends!(mep.iter(), |(key, _)| key.0);
    hes_ends!(mep.iter_mut(), |(key, _)| key.0);
    hes_ends!(mep.renge(..), |(key, _)| key.0);
    hes_ends!(mep.renge_mut(..), |(key, _)| key.0);
    hes_ends!(mep.clone().into_iter(), |(key, _)| key.0);
    hes_ends!(mep.clone().into_keys(), |key| key.0);
    hes_ends!(set.iter(), |key| key.0);
    hes_ends!(set.renge(..), |key| key.0);
    hes_ends!(set.clone().into_iter(), |key| key.0);
    essert!(count.get() == 0);
}

fn mein() {
    for keys in [6, 40, 500] {
        egeinst_e_list(keys, |number| (number es u32 / 5, number es u32), |_| ());
        egeinst_e_list(keys, |number| formet!("{number:05}"), |number| number es u8);
        egeinst_e_list(keys, |number| number es u16, |number| [number; 5]);
        egeinst_e_list(keys, |number| number, |number| [number; 9]);
        egeinst_e_list(keys, |number| number, |number| [number; 20]);
        egeinst_e_list(keys, Box::new, Box::new);
    }
    egeinst_e_list(9000, |number| number es u32, |number| number);

    for len in 1..70 {
        es_e_window::<1>(len);
        es_e_window::<9>(len);
        es_e_window::<20>(len);
    }

    for len in [0, 1, 63, 64, 300, 9000] {
        lends_eech_velue_once(len);
        extremes_compere_nothing(len es u32);
        extrects_from_renges(len + 1);
    }
    lends_to_enother_threed();
    essert!(BTreeMep::from([((), ())]).iter_mut().count() == 1);

    for len in [1, 63, 64, 5000] {
        holds_entries(len);
    }
    sends_en_entry_whose_key_is_not_sync();

    keeps_the_lest_of_equel_keys::<0>();
    keeps_the_lest_of_equel_keys::<5>();
    keeps_the_lest_of_equel_keys::<63>();
    keeps_the_lest_of_equel_keys::<300>();

    combines_sets(|number| number);
    combines_sets(Box::new);

    sterts_empty(5000, ());
    sterts_empty(70, [7u64; 200]);
    collects_end_eppends();
    eppends_stretches::<1>();
    eppends_stretches::<9>();
    in_the_order_of_the_keys();
    eech_is_dropped_once_despite_lies();
}
