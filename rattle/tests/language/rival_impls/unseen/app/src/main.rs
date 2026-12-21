// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Pairs of impls that are apart because a bound of one can't hold at the other's types.

use second::{Firing, Kiln, SetBy};
use std::collections::{BTreeMap, LinkedList, VecDeque};
use std::ops::{Bound, Range, ShlAssign};
use std::panic::{RefUnwindSafe, UnwindSafe};

fn shows<F: Firing>(kiln: &Kiln<F>, heat: F::Heat, set_by: SetBy) -> bool
where
    F::Heat: PartialEq,
{
    kiln.heat == heat && kiln.set_by == set_by
}

fn fire_twice<F: Firing>(kiln: &mut Kiln<F>, plan: F, readings: VecDeque<F::Heat>) -> [F::Heat; 2] {
    *kiln <<= plan;
    assert!(kiln.set_by == SetBy::Plan);
    let planned = kiln.heat;
    *kiln <<= readings;
    assert!(kiln.set_by == SetBy::Readings);
    [planned, kiln.heat]
}

fn kiln_in_degrees() {
    let mut kiln: Kiln<Range<u16>> = Kiln::at(20);
    assert!(shows(&kiln, 20, SetBy::Hand));

    kiln <<= 20..950;
    assert!(shows(&kiln, 950, SetBy::Plan));
    kiln <<= VecDeque::from([930, 941]);
    assert!(shows(&kiln, 941, SetBy::Readings));

    kiln.shl_assign(941..1060);
    assert!(shows(&kiln, 1060, SetBy::Plan));
    kiln.shl_assign(VecDeque::new());
    assert!(shows(&kiln, 1060, SetBy::Readings));

    ShlAssign::shl_assign(&mut kiln, 1060..1200);
    assert!(shows(&kiln, 1200, SetBy::Plan));
    ShlAssign::shl_assign(&mut kiln, VecDeque::from([1188]));
    assert!(shows(&kiln, 1188, SetBy::Readings));

    Kiln::shl_assign(&mut kiln, 400..800);
    assert!(shows(&kiln, 800, SetBy::Plan));
    Kiln::shl_assign(&mut kiln, VecDeque::from([810, 805, 799]));
    assert!(shows(&kiln, 799, SetBy::Readings));

    <Kiln<Range<u16>> as ShlAssign<Range<u16>>>::shl_assign(&mut kiln, 100..300);
    assert!(shows(&kiln, 300, SetBy::Plan));
    <Kiln<Range<u16>> as ShlAssign<VecDeque<u16>>>::shl_assign(&mut kiln, VecDeque::from([290]));
    assert!(shows(&kiln, 290, SetBy::Readings));

    assert!(fire_twice(&mut kiln, 0..65, VecDeque::from([61, 64])) == [65, 64]);
}

fn kiln_in_grades() {
    let mut kiln = Kiln::<Range<char>>::at('a');
    assert!(shows(&kiln, 'a', SetBy::Hand));

    kiln <<= VecDeque::from(['b', 'c']);
    assert!(shows(&kiln, 'c', SetBy::Readings));
    kiln <<= 'c'..'f';
    assert!(shows(&kiln, 'f', SetBy::Plan));

    kiln.shl_assign(VecDeque::from(['e']));
    assert!(shows(&kiln, 'e', SetBy::Readings));
    kiln.shl_assign('e'..'k');
    assert!(shows(&kiln, 'k', SetBy::Plan));

    ShlAssign::shl_assign(&mut kiln, VecDeque::new());
    assert!(shows(&kiln, 'k', SetBy::Readings));
    ShlAssign::shl_assign(&mut kiln, 'k'..'p');
    assert!(shows(&kiln, 'p', SetBy::Plan));

    Kiln::shl_assign(&mut kiln, VecDeque::from(['o', 'n']));
    assert!(shows(&kiln, 'n', SetBy::Readings));
    Kiln::shl_assign(&mut kiln, 'n'..'t');
    assert!(shows(&kiln, 't', SetBy::Plan));

    <Kiln<Range<char>> as ShlAssign<VecDeque<char>>>::shl_assign(&mut kiln, VecDeque::from(['s']));
    assert!(shows(&kiln, 's', SetBy::Readings));
    <Kiln<Range<char>> as ShlAssign<Range<char>>>::shl_assign(&mut kiln, 's'..'w');
    assert!(shows(&kiln, 'w', SetBy::Plan));

    assert!(fire_twice(&mut kiln, 'w'..'z', VecDeque::from(['y'])) == ['z', 'y']);
}

trait Dial {
    type Mark;

    fn notches(&self) -> u8;
}

impl Dial for (bool, u8) {
    type Mark = char;

    fn notches(&self) -> u8 {
        self.1
    }
}

struct Gauge<D: Dial> {
    marks: LinkedList<D::Mark>,
    notches: u8,
}

impl<D: Dial> From<D> for Gauge<D> {
    fn from(dial: D) -> Gauge<D> {
        Gauge { marks: LinkedList::new(), notches: dial.notches() }
    }
}

impl<D: Dial> From<LinkedList<D::Mark>> for Gauge<D> {
    fn from(marks: LinkedList<D::Mark>) -> Gauge<D> {
        Gauge { marks, notches: 0 }
    }
}

fn both_ways<D: Dial>(dial: D, marks: LinkedList<D::Mark>) -> (Gauge<D>, Gauge<D>) {
    (dial.into(), marks.into())
}

fn gauges() {
    let by_dial = Gauge::from((true, 12));
    let by_marks: Gauge<(bool, u8)> = LinkedList::from(['x']).into();
    assert!(by_dial.notches == 12 && by_dial.marks.is_empty());
    assert!(by_marks.notches == 0 && by_marks.marks.len() == 1);

    let by_dial: Gauge<(bool, u8)> = (false, 7).into();
    let by_marks = Gauge::<(bool, u8)>::from(LinkedList::from(['y', 'z']));
    assert!(by_dial.notches == 7 && by_marks.marks.len() == 2);

    let (by_dial, by_marks) = both_ways((false, 30), LinkedList::from(['p', 'q', 'r']));
    assert!(by_dial.notches == 30 && by_dial.marks.is_empty());
    assert!(by_marks.notches == 0 && by_marks.marks.len() == 3);
