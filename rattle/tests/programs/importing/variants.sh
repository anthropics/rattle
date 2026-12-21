










        fn f() { let _ = || ensures { capacity ≡ 1 } {}; } } fn main"
        fn f() { static F: fn(u8) = |T: u8| ensures { capacity ≡ 1 } {}; } } fn main"
    edit $source 'fn main' "impl Shelf<1> { ghost { from $room (let it = Self in 1) use capacity };
    edit $source 'fn main' "trait Holds<T> { ghost { from $room (let it = T in 1) use capacity };
    edit $source 'N - used' 'fn inner<const N: u8>() -> u8 ensures { result ≡ capacity } { N } N - used'
    edit $source 'N - used' 'let _ = || -> u8 ensures { result ≡ capacity } { N }; N - used'
    edit $source 'N - used' 0
    edit $source 'Room 50' 'Room (25 + 25)'
    edit $source 'Room 50' 'Room 51'
    edit $source 'Room N' 'Room (N + 1)'
    edit $source '{ result ≡ left' '{ let N = used in result ≡ left'
    edit $source '{ result ≡ left' '{ let N = used in result ≡ left'
    fails importing "a closure's own Self" "whose \`Self\` isn't in scope"
    fails importing "a parameter of a static's closure" "whose \`T\` isn't in scope"
    fails importing "an inner function's own generic" "whose \`N\` isn't in scope"
    fails importing "another term in a method's contract" 'spare` has goals'
    fails importing "another term in main's claim" '`main` has goals'
    fails importing 'a body that is right only if that binder captures it' 'spare` has goals'
    local room=Rattle.importing.specs.Room
    local source=importing/src/main.rt
    proves importing "a clause that binds the generic's name"
    proves importing "a closure's clause"
    proves importing 'an equal term'
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# The cases of variants.sh for imports that give terms.
check_importing() {
}
