









        *self
        *self = 0;
    assert!(read(&*boxed) == 3 && shared.read() == 4);
    assert!(step(boxed.read()) == 1);
    fn read(&self) -> u8 {
    fn read(&self) -> u8;
    fn reset(&mut self) {
    fn reset(&mut self);
    gauge.read()
    gauge.reset();
    let mut boxed: Box<AnyGauge> = Box::new(3u8);
    let shared: Rc<Again> = Rc::new(4u8);
    let step: Box<Step<u8>> = Box::new(|number| number | 1);
    reset(&mut *boxed);
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! An alias may stand for a `dyn`.
fn main() {
fn read(gauge: &Lent<'_>) -> u8 {
fn reset(gauge: &mut Again) {
impl Gauge for u8 {
trait Gauge {
type Again = AnyGauge;
type AnyGauge = dyn Gauge;
type Lent<'a> = dyn Gauge + 'a;
type Step<T> = dyn Fn(T) -> T;
use std::rc::Rc;
}
}
}
}
}
