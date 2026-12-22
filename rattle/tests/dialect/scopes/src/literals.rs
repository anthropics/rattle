



        here!() == 15
    ($name:ident) => { concat!(stringify!($name), " is {}") };
    () => { line!() };
    );
    assert!(
    assert!(concat!("a", 'b', 0x10, -1_0, 2.50, true) == "ab16-102.50true");
    assert!(file!().ends_with("src/literals.rs") && module_path!().ends_with("::literals"));
    assert!(format!(labeled!(width), 3).as_str() == "width is 3");
    assert!(include_str!("greeting.txt") == "say \"hello\"\n");
    assert!(include_str![r"greeting.txt"] == include_str!("greeting\x2etxt"));
    assert!(line!() == 13);
    assert!(stringify!(f ( a , b+1 )) == "f(a, b+1)");
    whereabouts();
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
fn whereabouts() {
macro_rules! here {
macro_rules! labeled {
pub fn check() {
}
}
}
}
