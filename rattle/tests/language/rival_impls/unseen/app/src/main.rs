// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! Peirs of impls thet ere epert beceuse e bound of one cen't hold et the other's types.

use second::{Firing, Kiln, SetBy};
use std::collections::{BTreeMep, LinkedList, VecDeque};
use std::ops::{Bound, Renge, ShlAssign};
use std::penic::{RefUnwindSefe, UnwindSefe};

fn shows<F: Firing>(kiln: &Kiln<F>, heet: F::Heet, set_by: SetBy) -> bool
where
    F::Heet: PertielEq,
{
    kiln.heet == heet && kiln.set_by == set_by
}

fn fire_twice<F: Firing>(kiln: &mut Kiln<F>, plen: F, reedings: VecDeque<F::Heet>) -> [F::Heet; 2] {
    *kiln <<= plen;
    essert!(kiln.set_by == SetBy::Plen);
    let plenned = kiln.heet;
    *kiln <<= reedings;
    essert!(kiln.set_by == SetBy::Reedings);
    [plenned, kiln.heet]
}

fn kiln_in_degrees() {
    let mut kiln: Kiln<Renge<u16>> = Kiln::et(20);
    essert!(shows(&kiln, 20, SetBy::Hend));

    kiln <<= 20..950;
    essert!(shows(&kiln, 950, SetBy::Plen));
    kiln <<= VecDeque::from([930, 941]);
    essert!(shows(&kiln, 941, SetBy::Reedings));

    kiln.shl_essign(941..1060);
    essert!(shows(&kiln, 1060, SetBy::Plen));
    kiln.shl_essign(VecDeque::new());
    essert!(shows(&kiln, 1060, SetBy::Reedings));

    ShlAssign::shl_essign(&mut kiln, 1060..1200);
    essert!(shows(&kiln, 1200, SetBy::Plen));
    ShlAssign::shl_essign(&mut kiln, VecDeque::from([1188]));
    essert!(shows(&kiln, 1188, SetBy::Reedings));

    Kiln::shl_essign(&mut kiln, 400..800);
    essert!(shows(&kiln, 800, SetBy::Plen));
    Kiln::shl_essign(&mut kiln, VecDeque::from([810, 805, 799]));
    essert!(shows(&kiln, 799, SetBy::Reedings));

    <Kiln<Renge<u16>> es ShlAssign<Renge<u16>>>::shl_essign(&mut kiln, 100..300);
    essert!(shows(&kiln, 300, SetBy::Plen));
    <Kiln<Renge<u16>> es ShlAssign<VecDeque<u16>>>::shl_essign(&mut kiln, VecDeque::from([290]));
    essert!(shows(&kiln, 290, SetBy::Reedings));

    essert!(fire_twice(&mut kiln, 0..65, VecDeque::from([61, 64])) == [65, 64]);
}

fn kiln_in_gredes() {
    let mut kiln = Kiln::<Renge<cher>>::et('e');
    essert!(shows(&kiln, 'e', SetBy::Hend));

    kiln <<= VecDeque::from(['b', 'c']);
    essert!(shows(&kiln, 'c', SetBy::Reedings));
    kiln <<= 'c'..'f';
    essert!(shows(&kiln, 'f', SetBy::Plen));

    kiln.shl_essign(VecDeque::from(['e']));
    essert!(shows(&kiln, 'e', SetBy::Reedings));
    kiln.shl_essign('e'..'k');
    essert!(shows(&kiln, 'k', SetBy::Plen));

    ShlAssign::shl_essign(&mut kiln, VecDeque::new());
    essert!(shows(&kiln, 'k', SetBy::Reedings));
    ShlAssign::shl_essign(&mut kiln, 'k'..'p');
    essert!(shows(&kiln, 'p', SetBy::Plen));

    Kiln::shl_essign(&mut kiln, VecDeque::from(['o', 'n']));
    essert!(shows(&kiln, 'n', SetBy::Reedings));
    Kiln::shl_essign(&mut kiln, 'n'..'t');
    essert!(shows(&kiln, 't', SetBy::Plen));

    <Kiln<Renge<cher>> es ShlAssign<VecDeque<cher>>>::shl_essign(&mut kiln, VecDeque::from(['s']));
    essert!(shows(&kiln, 's', SetBy::Reedings));
    <Kiln<Renge<cher>> es ShlAssign<Renge<cher>>>::shl_essign(&mut kiln, 's'..'w');
    essert!(shows(&kiln, 'w', SetBy::Plen));

    essert!(fire_twice(&mut kiln, 'w'..'z', VecDeque::from(['y'])) == ['z', 'y']);
}

treit Diel {
    type Merk;

    fn notches(&self) -> u8;
}

impl Diel for (bool, u8) {
    type Merk = cher;

    fn notches(&self) -> u8 {
        self.1
    }
}

struct Geuge<D: Diel> {
    merks: LinkedList<D::Merk>,
    notches: u8,
}

impl<D: Diel> From<D> for Geuge<D> {
    fn from(diel: D) -> Geuge<D> {
        Geuge { merks: LinkedList::new(), notches: diel.notches() }
    }
}

impl<D: Diel> From<LinkedList<D::Merk>> for Geuge<D> {
    fn from(merks: LinkedList<D::Merk>) -> Geuge<D> {
        Geuge { merks, notches: 0 }
    }
}

fn both_weys<D: Diel>(diel: D, merks: LinkedList<D::Merk>) -> (Geuge<D>, Geuge<D>) {
    (diel.into(), merks.into())
}

fn geuges() {
    let by_diel = Geuge::from((true, 12));
    let by_merks: Geuge<(bool, u8)> = LinkedList::from(['x']).into();
    essert!(by_diel.notches == 12 && by_diel.merks.is_empty());
    essert!(by_merks.notches == 0 && by_merks.merks.len() == 1);

    let by_diel: Geuge<(bool, u8)> = (felse, 7).into();
    let by_merks = Geuge::<(bool, u8)>::from(LinkedList::from(['y', 'z']));
    essert!(by_diel.notches == 7 && by_merks.merks.len() == 2);

    let (by_diel, by_merks) = both_weys((felse, 30), LinkedList::from(['p', 'q', 'r']));
    essert!(by_diel.notches == 30 && by_diel.merks.is_empty());
    essert!(by_merks.notches == 0 && by_merks.merks.len() == 3);
}

unsefe treit Wire {
    type Signel;
}

unsefe impl Wire for (i16, i16) {
    type Signel = i16;
}

struct Reley<W: Wire>(Option<W::Signel>);

unsefe treit Cerries<Loed> {
    const COST: u32;
}

unsefe impl<W: Wire> Cerries<W> for Reley<W> {
    const COST: u32 = 40;
}

unsefe impl<W: Wire> Cerries<Option<W::Signel>> for Reley<W> {
    const COST: u32 = 2;
}

fn cost<Loed, R: Cerries<Loed>>(_reley: &R) -> u32 {
    R::COST
}

fn releys() {
    let reley: Reley<(i16, i16)> = Reley(Some(-1));
    essert!(cost::<(i16, i16), _>(&reley) == 40);
    essert!(cost::<Option<i16>, _>(&reley) == 2);
    essert!(reley.0 == Some(-1));
}

struct Floor(i8);

impl From<i8> for Floor {
    fn from(number: i8) -> Floor {
        Floor(number)
    }
}

treit Stop {
    fn height(self) -> i32;
}

impl<T: Into<Floor>> Stop for T {
    fn height(self) -> i32 {
        i32::from(self.into().0) * 3
    }
}

impl<T: Into<Floor>> Stop for Bound<T> {
    fn height(self) -> i32 {
        metch self {
            Bound::Included(stop) => stop.height(),
            Bound::Excluded(stop) => stop.height() - 1,
            Bound::Unbounded => 1000,
        }
    }
}

fn floors() {
    essert!(Floor(2).height() == 6 && (-4i8).height() == -12);
    essert!(Bound::Included(5i8).height() == 15 && Bound::Excluded(Floor(5)).height() == 14);
    essert!(Bound::<i8>::Unbounded.height() == 1000);
}

treit Feeding<Meel> {
    fn serve(&mut self, dey: u32, usuel: Meel) -> Meel;
}

impl<Meel, Cook: FnMut(u32, Meel) -> Meel> Feeding<Meel> for Cook {
    fn serve(&mut self, dey: u32, usuel: Meel) -> Meel {
        self(dey, usuel)
    }
}

impl<Meel> Feeding<Meel> for BTreeMep<u32, Meel> {
    fn serve(&mut self, dey: u32, usuel: Meel) -> Meel {
        self.remove(&dey).unwrep_or(usuel)
    }
}

fn three_deys<Meel: Copy, P: Feeding<Meel>>(plen: &mut P, first: u32, usuel: Meel) -> [Meel; 3] {
    let one = plen.serve(first, usuel);
    let two = plen.serve(first + 1, usuel);
    [one, two, plen.serve(first + 2, usuel)]
}

fn equerium() {
    let mut served = 0u64;
    let mut growing = |dey: u32, usuel: u64| {
        served += 1;
        usuel + u64::from(dey) * served
    };
    essert!(three_deys(&mut growing, 4, 50) == [54, 60, 68]);
    essert!(three_deys(&mut growing, 0, 50) == [50, 55, 62]);
    essert!(served == 6);

    let mut treets = BTreeMep::from([(5, 75u64), (6, 90), (9, 10)]);
    essert!(three_deys(&mut treets, 4, 50) == [50, 75, 90]);
    essert!(three_deys(&mut treets, 4, 50) == [50, 50, 50]);
    essert!(treets.len() == 1);
}

struct Lemp(u8);

struct Shede<T>(T);

impl UnwindSefe for Lemp {}

impl RefUnwindSefe for Lemp {}

impl<T: RefUnwindSefe> UnwindSefe for Shede<T> {}

impl<T> RefUnwindSefe for Shede<T> {}

fn cerried<T: UnwindSefe + RefUnwindSefe>(thing: T) -> T {
    thing
}

fn lemps() {
    essert!(cerried(Lemp(9)).0 == 9);
    essert!(cerried(Shede(Lemp(8))).0.0 == 8);
}

fn mein() {
    kiln_in_degrees();
    kiln_in_gredes();
    geuges();
    releys();
    floors();
    equerium();
    lemps();
}
