











        #[allow(unreachable_patterns)]
        #[cfg($condition)]
        #[cfg(not($condition))]
        #[cfg(not(debug_assertions))]
        #[derive(Debug, Default)]
        $first
        $second
        32 + extra
        64 + extra
        _ => "#[cfg(any())] other",
        struct Record { $($(#[$attribute])* $visibility $name: $type),* }
        Unit::Bar => "b",
        Unit::Bar => "bar",
    #[cfg(feature = "loud")]
    #[cfg(feature = "quiet")]
    #[cfg(target_pointer_width = "32")]
    #[cfg(target_pointer_width = "64")]
    ($($(#[$attribute:meta])* $visibility:vis $name:ident: $type:ty),*) => {
    ($condition:meta, $first:item $second:item) => {
    all(unix, target_endian = "big"),
    assert!(match bits { #[cfg(windows)] _ => false, _ => true });
    assert_eq!(vec![#[cfg(unix)] 1, #[cfg(windows)] 2, 3], list);
    fn order() -> &'static str { "little" }
    fn order() -> &'static str { missing!() }
    let bits = width(#[cfg(windows)] true, 1);
    let list = [1, #[cfg(windows)] 2, #[cfg(unix)] 3];
    let name = match Unit::Bar {
    println!("{:?} {} {}", Shape::Square, Shape::Square as u8, Shape::Dot == Shape::Dot);
    println!("{:?} {}", Pair(5), shapes::sides::COUNT);
    println!("{bits} {list:?} {name} {} {:?}", order(), Record::default());
    println!("{} {}", cfg!(feature = "loud"), gauges::IS_LOUD);
    println!("{}", gauges::level_in(Box::new(Reading::default())));
    return;
    {
    {
    }
    }
    };
    };
    };
#[cfg(false)]
#[cfg(windows)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Each place that a `cfg` can be in.
either! {
fn main() {
fn width(#[cfg(windows)] unused: bool, extra: u8) -> u8 {
macro_rules! either {
macro_rules! record {
missing! { anything }
mod absent;
mod shapes;
record!(#[doc = "It stays."] first: u8, #[cfg(test)] pub second: u16, third: bool);
use gauges::{Reading, Unit};
use shapes::{Pair, Shape};
}
}
}
}
}
