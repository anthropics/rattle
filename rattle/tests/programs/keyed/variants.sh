# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Sourced by ../variants.sh.

check_keyed() {
    local pairs=keyed/pairs/src/lib.rt app=keyed/app/src/main.rt bank=keyed/bank/src/main.rt

    edit $pairs 'Pair { low: b, high: a, note }' 'Pair { low: a, high: b, note }'
    fails keyed/app 'building a value that lacks its invariant' Pair-K-V-new

    edit $pairs 'if self.high.key() <= high.key() {' 'if high.key() <= self.high.key() {'
    fails keyed/app 'a write that breaks it' Pair-K-V-raise

    edit $app 'it.pair.raise(it.cached.key());' 'it.pair.high = it.cached.key();'
    fails keyed/app "a client's write that breaks it" invariant_of

    edit $app 'sorted::<pairs::Descending>' 'sorted::<u8>'
    fails keyed/app "relying on another impl's order" descending

    edit $pairs 'use core::hash::Hash;' 'use core::hash::Hash; pub mod other { pub trait Key {} } #[keyed_by(Key)] pub struct Both<K: other::Key + Key> { it: K, ghost small: { K-Key.key_of it < 10 } }'
    fails keyed/app 'two bounds with one name' 'pub struct Both'

    edit $pairs 'let seed = builder.build().key();' 'let seed = 5;'
    fails keyed/app 'guessing the member of a bound with an associated type' Seeded-B-new
