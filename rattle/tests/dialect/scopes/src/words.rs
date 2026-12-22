






        4
        let scale = |ghost: u8| requires * { ghost };
        scale(3)
    #[cfg(any())]
    assert!(nested.0.clone() != Package::default());
    assert_eq!(1.requires(), 4);
    assert_eq!(format!("{:?}", nested.0), "Package { requires: 2, ghost: true }");
    assert_eq!(format!("{ghost} {ensures}", ensures = 1), "true 1");
    assert_eq!(ghost::ensures(requires), 6);
    assert_eq!(nested.0.requires, 2);
    assert_eq!(shelf::needing!(requires ghost as u8), 8);
    ensures: Missing,
    fn requires(&self) -> u8 {
    fn requires(&self) -> u8;
    ghost: bool,
    let (requires, ghost) = (2, true);
    let nested = (Package { requires, ghost },);
    pub fn ensures(requires: u8) -> u8 {
    requires: u8,
    }
    }
#[derive(Clone, Debug, Default, PartialEq)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The words that start a contract in a `.rt` file are names here.
impl Needy for i32 {
mod ghost {
pub fn check() {
struct Package {
trait Needy {
}
}
}
}
}
