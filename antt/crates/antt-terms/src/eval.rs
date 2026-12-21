






            "a task of one session over the items of another"
            st.task.session() == view.token.id(),
        );
        assert!(
        Ev { view, brand }
        let brand = std::marker::PhantomData;
        self.view.items
        self.view.items.tables.carried.as_deref()
        self.view.terms
    /// [`crate::Globals::carrying`].
    brand: std::marker::PhantomData<fn(&'v ()) -> &'v ()>,
    pub fn carried(&self) -> Option<&'g Carried> {
    pub fn items(&self) -> Items<'g> {
    pub fn terms(&self) -> &'g Terms {
    pub(crate) fn over(view: &'g View<'g>, st: &Store<'v>) -> Ev<'g, 'v> {
    view: &'g View<'g>,
    }
    }
    }
    }
#[derive(Clone)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What a task that walks terms may read.
impl<'g, 'v> Ev<'g, 'v> {
pub struct Ev<'g, 'v> {
use crate::published::{Carried, Items, View};
use crate::syntax::Terms;
use crate::value::Store;
}
}
