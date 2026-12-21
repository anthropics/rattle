# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# The cases of variants.sh for `Cell`.

# refuses_impl CRATE TITLE FILE. A type in that file fails its goal about threads.
# `fails` won't do, since it doesn't rebuild the library.
refuses_impl() {
    if build_crate $1 2> "$work/errors"; then
        echo "$1 proves, and shouldn't: $2"
        return 1
    fi

    [[ $(grep -A1 'reads it alike' "$work/errors") == *"$3"* ]] || { cat "$work/errors"; return 1; }
    echo "$1 fails:  $2"
    restore
}

check_cells() {
    local source=cells/src/main.rt moved='let (cell, ()) = thread::join(work, || ());'

    edit $source "$moved" 'let cell = work(); thread::join(|| (), || add(&cell, 0));'
    proves cells 'using a cell from the closure that stays on its thread'

    edit $source "$moved" 'let cell = work(); thread::join(|| add(&cell, 0), || ());'
    fails cells 'using a cell from another thread' Sync

    edit $source 'fn main()' 'pub struct Shared(Cell<u8>); unsafe impl Sync for Shared {} fn main()'
    fails cells 'a false impl of Sync around a cell' 'another thread have a field' Shared

    edit cells/src/token.rt 'Token<T>(Cell<T>)' 'Token<T>(T)'
    fails cells 'a cell that its field makes Sync' Token-threads

    local token=cells/src/token.rt declared='pub struct Token<T>(Cell<T>);'

    edit $token "$declared" 'pub trait Has { type Of; } pub struct Token<T: Has>(T, std::marker::PhantomData<T::Of>);'
    edit $token 'impl<T>' 'impl<T: Has>'
    fails cells 'a cell that an associated type makes Sync' Token-threads

    edit $token "$declared" 'pub trait Any {} impl<T> Any for T {} pub struct Raw<T>(*const T); unsafe impl<T: Any> Send for Raw<T> {} pub struct Token<T>(Raw<T>);'
    fails cells 'a cell that is Send by a trait that every type has' Token-threads

    edit $token "$declared" 'pub struct Token<T>(Cell<T>); unsafe impl<T> Send for Token<Option<T>> {} unsafe impl<T> Send for Token<(T,)> where (T,): Send {}'
    fails cells 'a cell with two impls of Send, the first of them false' Token-threads

    edit $source 'fn main()' 'pub trait Job: Send {} pub struct Inner<T>(T); unsafe impl<T: Job> Send for Inner<T> {} pub struct Middle<T>(Inner<T>); pub struct Outer(Middle<std::rc::Rc<u8>>); unsafe impl Send for Outer {} fn main()'
    fails cells 'a Send whose field asks for a subtrait of Send' 'another thread have a field'

    edit $source 'fn main()' 'pub struct Shared(std::cell::UnsafeCell<std::rc::Rc<u8>>); unsafe impl Sync for Shared {} fn main()'
    fails cells 'a Sync around an UnsafeCell of an Rc' 'another thread have a field'

    edit $source 'fn main()' 'pub struct Inner<T>(*mut T, T); unsafe impl Send for Inner<u8> {} pub struct Outer<T>(Inner<T>); unsafe impl<T> Send for Outer<T> {} fn main()'
    fails cells 'a Send that its field has at only one instance' 'another thread have a field'

