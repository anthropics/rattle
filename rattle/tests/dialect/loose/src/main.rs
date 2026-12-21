
























        *self == job.cost as u64
        false
        self.0 == other.0
        self.cost.cmp(&other.cost)
        self.id == *id
        Some(Ordering::Greater)
        Some(self.cmp(other))
    #[derive(PartialEq, Eq, PartialOrd, Ord)]
    &'a T: PartialOrd<&'a U>,
    &first == &second
    *hashed.entry(Tree::Leaf(Tight(3))).or_insert(0) += 1;
    assert!(&'a' < &Box::new('b') && &Level(1u8) > &Box::new(Level(2u8)));
    assert!([&Level(1u8)].as_slice() < &vec![&Level(2)]);
    assert!(are_equal(one, one) && !are_equal(one, two) && is_before(&one, &two));
    assert!(Cell::new(1) < Cell::new(2));
    assert!(hashed.get(&Tree::Leaf(Tight(3))) == Some(&1));
    assert!(heap.pop() == Some(Reverse(one)));
    assert!(jobs == [one, two] && jobs.contains(&one) && jobs.iter().max() == Some(&two));
    assert!(one == 7 && 2u64 == two && one != two && across(two, 8u32));
    assert!(ordered.values().next() == Some(&1));
    assert!(Padded::<u8, 1>(3) == Padded::<u8, 2>(3));
    assert!(Some(one) < Some(two) && (one, 0) < (two, 0) && cmp::max(one, two) == two);
    assert!(tight::is_less(&tightened::Rank(1), &tightened::Rank(2)));
    Branch(Vec<Tree>),
    cost: u32,
    first < second
    fn cmp(&self, other: &Self) -> Ordering {
    fn eq(&self, _: &&Box<Level<T>>) -> bool {
    fn eq(&self, id: &u32) -> bool {
    fn eq(&self, job: &Job) -> bool {
    fn eq(&self, other: &Padded<T, M>) -> bool {
    fn partial_cmp(&self, _: &&Box<Level<T>>) -> Option<Ordering> {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
    for<'a> &'a T: PartialEq,
    heap.push(Reverse(one));
    heap.push(Reverse(two));
    id: u32,
    jobs.sort();
    Leaf(Tight),
    let (one, two) = (Job { cost: 1, id: 7 }, Job { cost: 2, id: 8 });
    let mut hashed = HashMap::new();
    let mut heap = BinaryHeap::new();
    let mut jobs = vec![two, one];
    let mut ordered = BTreeMap::new();
    one == other
    ordered.insert(Tree::Branch(vec![Tree::Leaf(Tight(1))]), 2);
    ordered.insert(Tree::Leaf(Tight(2)), 1);
    pub struct Rank(pub u8);
    use std::lang::rust::native::{Eq, Ord, PartialEq, PartialOrd};
    }
    }
    }
    }
    }
    }
    }
#[derive(Clone, Copy, PartialEq, Eq)]
#[derive(PartialEq, Eq, PartialOrd, Ord, Hash)]
#[derive(PartialEq, PartialOrd)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The dialect's comparisons owe no laws, so each of these is proved safe with no ghost line.
/// Any box comes first, so this disagrees with the order of what the box dereferences to.
/// Its order disagrees with its equality.
/// Neither has a bound on `T` itself.
enum Tree {
fn across<A: PartialEq<B>, B>(one: A, other: B) -> bool {
fn are_equal<T>(first: T, second: T) -> bool
fn is_before<'a, T, U>(first: &'a T, second: &'a U) -> bool
fn main() {
impl Ord for Job {
impl PartialEq<Job> for u64 {
impl PartialEq<u32> for Job {
impl PartialOrd for Job {
impl<T: PartialEq, const N: usize, const M: usize> PartialEq<Padded<T, M>> for Padded<T, N> {
impl<T> PartialEq<&Box<Level<T>>> for &Level<T> {
impl<T> PartialOrd<&Box<Level<T>>> for &Level<T> {
mod tight;
mod tightened {
struct Job {
struct Level<T>(T);
struct Padded<T, const N: usize>(T);
use std::cell::Cell;
use std::cmp::{self, Ordering, Reverse};
use std::collections::{BTreeMap, BinaryHeap, HashMap};
use tight::Tight;
where
where
{
{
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
