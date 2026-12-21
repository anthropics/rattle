// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `...`, `<-` and `~` are each one token to a macro.

macro_rules! sign {
    [...] => { "ellipsis" };
    [<-] => { "arrow" };
    [~] => { "tilde" };
    [..] => { "range" };
    [<] => { "less" };
    [.. .] => { "range, dot" };
    [< -] => { "less, minus" };
    [<< -] => { "shift, minus" };
}

macro_rules! count {
    () => { 0 };
    ($first:tt $($rest:tt)*) => { 1 + count!($($rest)*) };
}

macro_rules! passed_on {
    ($($all:tt)*) => { sign![$($all)*] };
}

macro_rules! from_rules {
    () => { (sign![<-], sign![...], sign![< -], count!(<- ... ~)) };
}

// Tokens that meet only here stay apart.
macro_rules! put_together {
    ($less:tt $_name:ident $minus:tt) => { (sign![$less$minus], sign![$less-], sign![<$minus]) };
}

macro_rules! in_group {
    ($less:tt $_name:ident $minus:tt) => { through!(($less$minus)) };
}

macro_rules! through {
    ($group:tt) => { sign! $group };
}

macro_rules! shown {
    ($less:tt $_name:ident $minus:tt) => { stringify!($less$minus) };
}

