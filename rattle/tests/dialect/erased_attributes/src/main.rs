















        #[allow(unused_variables)] soil: &Soil,
        #[almanac::cleaned(every(week))]
        #[almanac::drawn(at(noon))]
        #[cfg(feature = "greenhouse")]
        #[cfg(feature = "greenhouse")]
        #[cfg(feature = "greenhouse")]
        #[derive(Debug)]
        #[derive(Debug)]
        #[misted]
        #[oiled]
        #[shaded]
        #[slatted]
        &self,
        // An item in a body keeps its derive too.
        fn blind(#[slats] count: u8) {}
        format!("{:?}", Label(self.crop))
        per_row: u8,
        pub trays: u8,
        struct $indoor(#[brass] u8);
        struct $outdoor(u8);
        struct Label(&'static str);
        trays: u8,
        u32::from(self.rows) * u32::from(per_row)
    #![almanac::closed(on(frost))]
    #![cfg(feature = "greenhouse")]
    #![glazed]
    #[almanac::daily]
    #[heated(to = 18, by(stove, pipes(copper)))]
    #[potted]
    ($indoor:ident, $outdoor:ident) => {
    ) -> u32 {
    Clay,
    crop: &'static str,
    fn label(&self) -> String {
    fn liters(
    heaps: u8,
    let bed = Bed { crop: "leeks", rows: 3 };
    Loam,
    println!("{:?} {:?}", Rake(14), Compost::default());
    println!("{:?} {}", Soil::Clay, Soil::Clay == Soil::Loam);
    println!("{bed:?} takes {} liters", bed.liters(&Soil::Loam, 12));
    println!("{SIGN}");
    println!("{}", bed.label());
    pub fn air(#[degrees] warmth: u8, #[almanac::hours(from(6), to(20))] is_open: bool) {}
    pub struct Bench {
    pub struct Lemon;
    rows: u8,
    }
    }
    }
    };
#[almanac::tender(below(5))]
#[cfg(feature = "greenhouse")]
#[cfg(feature = "greenhouse")]
#[derive(Debug)]
#[derive(Debug, Default)]
#[derive(Debug, PartialEq)]
#[walled]
/* a block comment, */
/* A block comment, with a ] and a } in it. */
// A line comment, with #[staked] in it,
// and a line comment again.
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What a false `cfg` leaves out may carry attributes that nothing defines, and its neighbors keep theirs.
const SIGN: &str = "#[cfg(false)] #[staked] #![glazed] struct Vine;";
enum Soil {
fn fleece(#[rolls] count: u8) {}
fn main() {
impl Bed {
macro_rules! tools {
mod greenhouse {
mod orangery {
struct Bed {
struct Compost {
tools!(Mister, Rake);
}
}
}
}
}
}
}
}
