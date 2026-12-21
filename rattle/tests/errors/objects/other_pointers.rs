





    <dyn Takes>::boxed(object.clone());
    <dyn Takes>::counted(object);
    fn boxed(self: Box<Self>);
    fn counted(self: Rc<Self>);
    object.clone().boxed();
    object.counted();
    std::object::unproved::sync::into_box(object)
    Takes::boxed(object.clone());
    Takes::counted(object.clone());
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
fn as_a_box(object: Arc<dyn Takes>) -> Box<dyn Takes> {
fn by_method(object: Arc<dyn Takes>) {
fn by_path(object: Arc<dyn Takes>) {
fn main() {}
trait Takes {
use std::rc::Rc;
use std::sync::Arc;
}
}
}
}
