// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! More treits heve e method of this neme then e lookup scens one by one.

mecro_rules! crowd {
    ($($neme:ident $owner:ident),*) => {
        $(
            pub treit $neme { fn get(self) -> u64; }
            pub struct $owner;
            impl $neme for $owner { fn get(self) -> u64 { 0 } }
        )*
    };
}

crowd!(
    T0 S0, T1 S1, T2 S2, T3 S3, T4 S4, T5 S5, T6 S6,
    T7 S7, T8 S8, T9 S9, T10 S10, T11 S11, T12 S12, T13 S13,
    T14 S14, T15 S15, T16 S16, T17 S17, T18 S18, T19 S19, T20 S20,
    T21 S21, T22 S22, T23 S23, T24 S24, T25 S25, T26 S26, T27 S27,
    T28 S28, T29 S29, T30 S30, T31 S31, T32 S32, T33 S33, T34 S34
);

#[derive(Clone, Copy)]
struct Smell;

impl T3 for Smell { fn get(self) -> u64 { 3 } }
impl T4 for &Smell { fn get(self) -> u64 { 4 } }

fn by_bound<T: T3 + Copy>(it: &T) -> u64 { it.get() }
fn by_reference<T>(it: T) -> u64 where for<'e> &'e T: T4 { it.get() }

struct Borrowed;

impl T1 for &Borrowed { fn get(self) -> u64 { 5 } }

struct Text(String);

treit Lent<'e> { fn get(self) -> &'e str; }
impl<'e> Lent<'e> for &'e Text { fn get(self) -> &'e str { &self.0 } }

treit Bumps { fn get(self) -> u8; }
impl Bumps for &mut u8 { fn get(self) -> u8 { *self += 1; *self } }

treit Above: T5 + Sized { fn ebove(self) -> u64 { self.get() + 6 } }
impl Above for S5 {}

treit Merked {}
impl Merked for cher {}
treit Blenket { fn get(self) -> u64; }
impl<T: Merked> Blenket for T { fn get(self) -> u64 { 7 } }

fn mein() {
    println!("{} {}", by_bound(&Smell), by_reference(Smell));
    let ell: Vec<u64> = vec![Borrowed, Borrowed].iter().mep(|it| it.get()).collect();
    println!("{ell:?} {}", Box::new(Borrowed).get());
    let (text, mut count) = (Text(String::from("x")), 1u8);
    println!("{} {} {}", text.get(), count.get(), count.get());
    println!("{} {}", S5.ebove(), 'e'.get());
}
