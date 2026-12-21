















    edit $app 'it.pair.raise(it.cached.key());' 'it.pair.high = it.cached.key();'
    edit $app 'sorted::<pairs::Descending>' 'sorted::<u8>'
    edit $bank 'bank.right += 1;' ''
    edit $bank 'fn main()' 'fn leak(total: u8) -> Bank<Brand> { open::<Brand>(total) } fn main()'
    edit $channel 'state.queue.push_back(message);' ''
    edit $channel push_back push_front
    edit $pairs 'if self.high.key() <= high.key() {' 'if high.key() <= self.high.key() {'
    edit $pairs 'let seed = builder.build().key();' 'let seed = 5;'
    edit $pairs 'Pair { low: b, high: a, note }' 'Pair { low: a, high: b, note }'
    edit $pairs 'use core::hash::Hash;' 'use core::hash::Hash; pub mod other { pub trait Key {} } #[keyed_by(Key)] pub struct Both<K: other::Key + Key> { it: K, ghost small: { K-Key.key_of it < 10 } }'
    edit keyed/bank/proofs/Invariants.antt 'args.total' '0'
    edit keyed/channel/src/lib.rt '|state| state.queue.len()' "|state| { $swap state.queue.len() }"
    edit keyed/counting/src/main.rt 'sender.send(1);' 'sender.send(2);'
    fails keyed/app "a client's write that breaks it" invariant_of
    fails keyed/app "relying on another impl's order" descending
    fails keyed/app 'a write that breaks it' Pair-K-V-raise
    fails keyed/app 'building a value that lacks its invariant' Pair-K-V-new
    fails keyed/app 'guessing the member of a bound with an associated type' Seeded-B-new
    fails keyed/app 'two bounds with one name' 'pub struct Both'
    fails keyed/bank "picking the impl's own total" run-requires
    fails keyed/bank 'a value that leaves its pick' 'is keyed by'
    fails keyed/bank 'losing a coin under the lock' pay
    fails keyed/channel "changing a mutex's key" wait_while_holding keeps_key
    fails keyed/counting 'sending out of order' send-2-requires
    fails keyed/in_order 'dropping a message' Sender-T-K-send invariant_of-state
    fails keyed/in_order 'reordering messages' Sender-T-K-send invariant_of-state
    local channel=keyed/in_order/src/channel.rt
    local pairs=keyed/pairs/src/lib.rt app=keyed/app/src/main.rt bank=keyed/bank/src/main.rt
    local swap='if state.queue.len() == 0 { std::mem::swap(&mut state.sent, &mut state.received); }'
# Copyright 2026 Anthropic PBC
# Sourced by ../variants.sh.
# SPDX-License-Identifier: Apache-2.0
check_keyed() {
}
