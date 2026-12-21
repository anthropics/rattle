// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An item that the session keeps as another than the core has put is a fault of antt's, though the kernel accepts it.

use crate::session::check_file;
use crate::session::hooks::{LIES, Lies};

const TEXT: &str = "data B : Type 0 where\n  t f : B\ndata P (b : B) : Type 0 where\n  p : P b\n\
    honest : B\nhonest = t\nliar : B\nliar = f\n\
    stated : P honest → B\nstated x = t\n\
    abbrev readable : B\nreadable = honest\n\
    sealed : B\nsealed = honest\n\
    long : B → B × B × B × B × B × B × B × B × B × B × B × B × B × B × B × B × B × B × B × B × B × B × B × B × B × B × B\n\
    long x = (x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, sealed, honest)\n\
    helped : B\nhelped = h\n  where\n    h : B\n    h = honest\n\
    data Field : Type 0 where\n  c : P honest → Field\n\
    data Index : B → Type 0 where\n  i : Index honest\n\
    data Parameter (x : P honest) : Type 0 where\n\
    record Record : Type 0 where\n  r : P honest\n";
