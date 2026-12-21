// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a false `cfg` leaves out may carry attributes that nothing defines, and its neighbors keep theirs.

const SIGN: &str = "#[cfg(false)] #[staked] #![glazed] struct Vine;";

fn main() {
    let bed = Bed { crop: "leeks", rows: 3 };
    println!("{SIGN}");
    println!("{}", bed.label());
    println!("{bed:?} takes {} liters", bed.liters(&Soil::Loam, 12));
    println!("{:?} {:?}", Rake(14), Compost::default());
    println!("{:?} {}", Soil::Clay, Soil::Clay == Soil::Loam);
}

macro_rules! tools {
    ($indoor:ident, $outdoor:ident) => {
        #[oiled]
        #[cfg(feature = "greenhouse")]
        #[almanac::cleaned(every(week))]
        struct $indoor(#[brass] u8);

        #[derive(Debug)]
        struct $outdoor(u8);
    };
}

tools!(Mister, Rake);

#[cfg(feature = "greenhouse")]
#[almanac::tender(below(5))]
fn fleece(#[rolls] count: u8) {}
/* A block comment, with a ] and a } in it. */
#[derive(Debug)]
struct Bed {
    crop: &'static str,
    rows: u8,
}

impl Bed {
    fn label(&self) -> String {
        #[shaded]
        #[cfg(feature = "greenhouse")]
        #[almanac::drawn(at(noon))]
        fn blind(#[slats] count: u8) {}
        // An item in a body keeps its derive too.
        #[derive(Debug)]
        struct Label(&'static str);

