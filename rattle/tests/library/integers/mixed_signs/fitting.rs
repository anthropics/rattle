// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

const UNSIGNED: (u8, u8) = (9u8.strict_add_signed(-4), 9u8.strict_sub_signed(-4));
const SIGNED: (i8, i8) = ((-9i8).strict_add_unsigned(4), (-9i8).strict_sub_unsigned(4));

macro_rules! show_each {
    ($($U:ident $I:ident,)*) => {$(
        println!("{} {}", $U::strict_add_signed($U::MAX - 1, 1), $U::strict_add_signed($U::MAX / 2 + 1, $I::MIN));
