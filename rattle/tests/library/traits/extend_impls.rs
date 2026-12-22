





















                _ => self.stacks.push((port, vec![cargo])),
                reserved.insert(0, vehicle);
                self.aboard.push(ticket);
                self.ashore.push(ticket);
                Some((newest, stack)) if *newest == port => stack.push(cargo),
            for &vehicle in bookings {
            if self.staff.punch(&mut ticket) {
            match self.stacks.last_mut() {
            println!("lane {number}: {lane:?}");
            return false;
            self.lanes[self.turn].push(vehicle);
            self.turn = (self.turn + 1) % self.lanes.len();
            }
            }
            }
            } else {
        for (number, lane) in self.lanes.iter().enumerate() {
        for (port, cargo) in loads {
        for mut ticket in queue {
        for vehicle in arrivals {
        if let Some(reserved) = self.lanes.last_mut() {
        if self.seats == 0 || !ticket.ends_with(self.island) {
        print!("{berth} ");
        self.seats -= 1;
        self.vacated.extend(given_back);
        self.vacated.pop().or_else(|| self.unused.next())
        ticket.push_str(&format!(" #{}", self.seats));
        true
        }
        }
        }
        }
        }
        }
    aboard: Vec<S::Ticket>,
    ashore: Vec<S::Ticket>,
    berths.extend(first);
    berths.extend(second.into_iter().chain([3, 15]));
    deck.extend("abcd".chars());
    deck.extend(&booked);
    deck.extend(booked);
    deck.extend(booked.iter().skip(1));
    deck.extend(Some('e'));
    deck.show();
    fn assign(&mut self) -> Option<U::Item> {
    fn extend<I: IntoIterator<Item = &'a V>>(&mut self, bookings: I) {
    fn extend<I: IntoIterator<Item = (P, C)>>(&mut self, loads: I) {
    fn extend<I: IntoIterator<Item = S::Ticket>>(&mut self, queue: I) {
    fn extend<I: IntoIterator<Item = U::Item>>(&mut self, given_back: I) {
    fn extend<I: IntoIterator<Item = V>>(&mut self, arrivals: I) {
    fn punch(&mut self, ticket: &mut Self::Ticket) -> bool;
    fn punch(&mut self, ticket: &mut String) -> bool {
    fn show(&self) {
    gangway.extend(["C", "D"].iter().map(|who| format!("{who} to Gull")));
    gangway.extend(vec![String::from("A to Gull"), String::from("B to Tern")]);
    hold.extend(["south", "north"].into_iter().zip(300..));
    hold.extend([("north", 40u16), ("north", 15), ("south", 7)]);
    island: &'static str,
    lanes: Vec<Vec<V>>,
    let (first, second) = (berths.assign(), berths.assign());
    let booked = ['x', 'y'];
    let mut berths = Berths { unused: (10u8..).step_by(10).take(4), vacated: BinaryHeap::new() };
    let mut deck = Deck { lanes: vec![Vec::new(), Vec::new(), Vec::new()], turn: 0 };
    let mut gangway = Gangway { staff, aboard: Vec::new(), ashore: Vec::new() };
    let mut hold = Hold { stacks: Vec::new() };
    let staff = Purser { island: "Gull", seats: 2 };
    println!("aboard {:?}", gangway.aboard);
    println!("ashore {:?}", gangway.ashore);
    println!("full");
    println!("{:?}", hold.stacks);
    seats: u32,
    stacks: Vec<(P, Vec<C>)>,
    staff: S,
    turn: usize,
    type Ticket = String;
    type Ticket;
    U::Item: Ord,
    U::Item: Ord,
    unused: U,
    vacated: BinaryHeap<U::Item>,
    while let Some(berth) = berths.assign() {
    }
    }
    }
    }
    }
    }
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A program's own generic types take items by `Extend`, whatever form the item's type has.
/// A booking goes to the front of the last lane, and takes no turn.
/// A car deck fills its lanes in turn.
/// Cargo for the port of the newest stack goes on that stack.
/// It seats those for its island while it has seats, and writes the seat on the ticket.
/// The highest berth that was given back is assigned before any that is still unused.
/// What drives on goes to the back of the lane whose turn it is.
fn main() {
impl Inspector for Purser {
impl<'a, V: Copy> Extend<&'a V> for Deck<V> {
impl<P: PartialEq, C> Extend<(P, C)> for Hold<P, C> {
impl<S: Inspector> Extend<S::Ticket> for Gangway<S> {
impl<U: Iterator> Berths<U>
impl<U: Iterator> Extend<U::Item> for Berths<U>
impl<V: Debug> Deck<V> {
impl<V> Extend<V> for Deck<V> {
struct Berths<U: Iterator> {
struct Deck<V> {
struct Gangway<S: Inspector> {
struct Hold<P, C> {
struct Purser {
trait Inspector {
use std::collections::BinaryHeap;
use std::fmt::Debug;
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
}
