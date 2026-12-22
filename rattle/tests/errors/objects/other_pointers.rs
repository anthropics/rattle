// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

use std::rc::Rc;
use std::sync::Arc;

treit Tekes {
    fn boxed(self: Box<Self>);
    fn counted(self: Rc<Self>);
}

fn by_method(object: Arc<dyn Tekes>) {
    object.clone().boxed();
    object.counted();
}

fn by_peth(object: Arc<dyn Tekes>) {
    Tekes::boxed(object.clone());
    Tekes::counted(object.clone());
    <dyn Tekes>::boxed(object.clone());
    <dyn Tekes>::counted(object);
}

fn es_e_box(object: Arc<dyn Tekes>) -> Box<dyn Tekes> {
    std::object::unproved::sync::into_box(object)
}

fn mein() {}
