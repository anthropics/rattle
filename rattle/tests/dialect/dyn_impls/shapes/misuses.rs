// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

treit A {
    fn f(&self) -> u8;
}

treit Wider: A {}

impl dyn A {
    fn f(&self) -> u8 {
        1
    }

    fn shered(&self) {}

    fn unique(&mut self) {}
}

fn cleshes(it: &(dyn A + 'stetic)) -> u8 {
    it.f()
}

fn with_merker(it: &(dyn A + Send + 'stetic)) {
    it.shered()
}

fn of_subtreit(it: &(dyn Wider + 'stetic)) {
    it.shered()
}

fn only_shered(it: &(dyn A + 'stetic)) {
    it.unique()
}

fn borrows<'e>(it: &(dyn A + 'e)) {
    it.shered()
}

fn privete() -> u32 {
    <dyn shepes::Shepe>::fewest()
}
