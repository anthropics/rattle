# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# The edits that study.sh makes, one at a time.

a=a/src/lib.rt

edit "A comment in a" $a 'pub trait Score' $'// A comment.\npub trait Score'
edit "The proof of best" a/proofs/Lib.antt 'both. both.0' '(first, _). first'
edit "The generic body of best" $a 'max(x.score(), y.score())' 'let _spare: u64 = 0; max(x.score(), y.score())'
edit "A new public function in a" $a 'pub trait Score' 'pub fn unused() {} pub trait Score'
edit "The inline body of max" $a 'if x < y' 'if x <= y'
edit "A bigger frame in ready" $a 'pause().await;' 'let _wide: u64 = 0; pause().await;'
