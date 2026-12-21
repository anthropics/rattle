// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A program's own generic types take items by `Extend`, whatever form the item's type has.

use std::collections::BinaryHeap;
use std::fmt::Debug;

/// A car deck fills its lanes in turn.
struct Deck<V> {
    lanes: Vec<Vec<V>>,
    turn: usize,
}

impl<V: Debug> Deck<V> {
    fn show(&self) {
        for (number, lane) in self.lanes.iter().enumerate() {
            println!("lane {number}: {lane:?}");
        }
    }
}

/// What drives on goes to the back of the lane whose turn it is.
impl<V> Extend<V> for Deck<V> {
    fn extend<I: IntoIterator<Item = V>>(&mut self, arrivals: I) {
        for vehicle in arrivals {
            self.lanes[self.turn].push(vehicle);
            self.turn = (self.turn + 1) % self.lanes.len();
        }
    }
}

/// A booking goes to the front of the last lane, and takes no turn.
impl<'a, V: Copy> Extend<&'a V> for Deck<V> {
    fn extend<I: IntoIterator<Item = &'a V>>(&mut self, bookings: I) {
        if let Some(reserved) = self.lanes.last_mut() {
            for &vehicle in bookings {
                reserved.insert(0, vehicle);
            }
        }
    }
}

/// Cargo for the port of the newest stack goes on that stack.
struct Hold<P, C> {
    stacks: Vec<(P, Vec<C>)>,
}

impl<P: PartialEq, C> Extend<(P, C)> for Hold<P, C> {
    fn extend<I: IntoIterator<Item = (P, C)>>(&mut self, loads: I) {
        for (port, cargo) in loads {
            match self.stacks.last_mut() {
                Some((newest, stack)) if *newest == port => stack.push(cargo),
                _ => self.stacks.push((port, vec![cargo])),
            }
        }
    }
}

trait Inspector {
    type Ticket;

    fn punch(&mut self, ticket: &mut Self::Ticket) -> bool;
}

struct Gangway<S: Inspector> {
    staff: S,
    aboard: Vec<S::Ticket>,
    ashore: Vec<S::Ticket>,
}

impl<S: Inspector> Extend<S::Ticket> for Gangway<S> {
    fn extend<I: IntoIterator<Item = S::Ticket>>(&mut self, queue: I) {
        for mut ticket in queue {
            if self.staff.punch(&mut ticket) {
                self.aboard.push(ticket);
            } else {
                self.ashore.push(ticket);
            }
