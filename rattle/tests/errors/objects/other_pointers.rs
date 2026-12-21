// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use std::rc::Rc;
use std::sync::Arc;

trait Takes {
    fn boxed(self: Box<Self>);
    fn counted(self: Rc<Self>);
}

fn by_method(object: Arc<dyn Takes>) {
    object.clone().boxed();
    object.counted();
