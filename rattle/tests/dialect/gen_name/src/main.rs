








        $gen + 1
        4
        format!("{gen} {}", $name)
        let gen = 9;
        stringify!($condition)
    #[cfg(any())]
    (#[cfg($condition:meta)] $gen:expr) => {
    ($gen:expr) => {
    (gen $name:ident) => {{
    assert_eq!((1.gen(), 1.r#gen()), (4, 4));
    assert_eq!((r#gen, column!()), (5, 24));
    assert_eq!(format!("{:gen$}", 1, gen = 3), "  1");
    assert_eq!(format!("{age:?} {gen} {}", age.r#gen), "Age { gen: 5 } 5 5");
    assert_eq!(format!("{gen}", r#gen = 7), "7");
    assert_eq!(gen!(#[cfg(all())] gen), "all()");
    assert_eq!(gen!(gen), 6);
    assert_eq!(gen, 5);
    assert_eq!(r#gen!(gen gen), "9 5");
    assert_eq!(stringify!(gen(x).gen), "gen(x).gen");
    fn gen(&self) -> u8;
    fn r#gen(&self) -> u8 {
    gen: u8,
    let age = Age { gen };
    let gen = gen::gen(8);
    let r#gen = r#gen + 1;
    other: Missing,
    }
    };
    };
    }};
#[derive(Debug)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `gen` is a name here, and `r#gen` is the same one.
fn main() {
impl Source for i32 {
macro_rules! gen {
mod gen;
struct Age {
trait Source {
}
}
}
}
}
