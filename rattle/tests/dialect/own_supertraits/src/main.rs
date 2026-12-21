
















            waited: self.waited * 2,
            waited: self.waited + 25,
        Harbor {
        Island {
        self.waited
        self.waited
        }
        }
    fn next(&self) -> Harbor {
    fn next(&self) -> Island {
    fn next(&self) -> Self::Next;
    fn waited(&self) -> Self::Minutes;
    fn waited(&self) -> u32 {
    fn waited(&self) -> u32 {
    println!("{}", round_trip(&Harbor { waited: 6 }));
    start.next().next().waited()
    type Minutes = u32;
    type Minutes = u32;
    type Minutes;
    type Next = Harbor;
    type Next = Island;
    type Next: Stop<Minutes = Self::Minutes>;
    waited: u32,
    waited: u32,
    }
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! An associated type is bounded by its own trait, which fixes a type of the supertrait.
fn main() {
fn round_trip<S: Stop>(start: &S) -> S::Minutes {
impl Stop for Harbor {
impl Stop for Island {
impl Timed for Harbor {
impl Timed for Island {
struct Harbor {
struct Island {
trait Stop: Timed {
trait Timed {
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
