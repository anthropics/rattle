# What is known of a crate

The passes after elaboration read items and bodies that an earlier pass may have got wrong. This crate tests them once, and then its readers can't fail.

- `Known` is a crate's items and one function's own, with the marks of those that `types::Tested` has passed. `Scope` is a table that has been tested against them.
- `admit` tests the bodies that one function becomes, and gives an `Admitted`, which the borrow checker and lowering share.
