




    'count: u8,' 'spare: u64, count: u8,' \
    'Pair { left, right }' 'Pair { spare: 0, left, right }'
    'pub struct Pair<T> {' 'pub struct Pair<T> { spare: u64,' \
    'Tally { count }' 'Tally { spare: 0, count }'
    'λ count.' 'λ _ count.' \
    'λ left right.' 'λ _ left right.' \
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# The edits that study.sh makes, one at a time.
a=a/src/lib.rt
edit "A bigger frame in ready" $a 'pause().await;' 'let _wide: u64 = 0; pause().await;'
edit "A comment in a" $a 'pub trait Score' $'// A comment.\npub trait Score'
edit "A new private field in Pair" b/src/lib.rt \
edit "A new private field in Tally" $a \
edit "A new public function in a" $a 'pub trait Score' 'pub fn unused() {} pub trait Score'
edit "A stronger contract on best" $a $'{\n    max(' $'    ensures { T-Score.value x.now ≤ result }\n{\n    max('
edit "The contract in Score" $a 'result ≡ value self.now' 'let score = value self.now in result ≡ score'
edit "The generic body of best" $a 'max(x.score(), y.score())' 'let _spare: u64 = 0; max(x.score(), y.score())'
edit "The inline body of max" $a 'if x < y' 'if x <= y'
edit "The proof of best" a/proofs/Lib.antt 'both. both.0' '(first, _). first'
