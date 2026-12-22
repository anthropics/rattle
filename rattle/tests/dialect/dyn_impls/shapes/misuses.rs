










        1
    <dyn shapes::Shape>::fewest()
    fn f(&self) -> u8 {
    fn f(&self) -> u8;
    fn shared(&self) {}
    fn unique(&mut self) {}
    it.f()
    it.shared()
    it.shared()
    it.shared()
    it.unique()
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
fn borrows<'a>(it: &(dyn A + 'a)) {
fn clashes(it: &(dyn A + 'static)) -> u8 {
fn of_subtrait(it: &(dyn Wider + 'static)) {
fn only_shared(it: &(dyn A + 'static)) {
fn private() -> u32 {
fn with_marker(it: &(dyn A + Send + 'static)) {
impl dyn A {
trait A {
trait Wider: A {}
}
}
}
}
}
}
}
}
