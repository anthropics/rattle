
















    assert!(count([1, 2].iter(), &|it| *it > 1) == 1);
    assert!(hidden(Box::new(|it| it + 2))(&1) == 3);
    assert!(kept(vec![1, 2, 3], &|it| *it > 1).count() == 2);
    assert!(length_by(cut) == 1);
    assert!(run(&probe(&cell, &0)) == 1);
    assert!(run(probe(&cell, &cell.borrow())) == 0);
    assert!(run_all(&steps) == 3);
    assert!(written_twice(&mut *write) == "ab" && written_twice(write) == "ab");
    Box::new(move |it| if cell.try_borrow_mut().is_ok() { *it } else { 0 })
    cut(&String::from(" a ")).len()
    items.copied().filter(test).count()
    items.into_iter().filter(test)
    let cell = RefCell::new(0);
    let cut: Box<dyn FnOnce(&str) -> &str> = Box::new(|text| text.trim());
    let double: Step = Box::new(|it| it * 2);
    let mut text = String::new();
    let mut write: Box<dyn FnMut(&mut String, &str)> = Box::new(|text, more| text.push_str(more));
    let steps: Vec<Step> = vec![same(double), Box::new(|it| it + 1)];
    step
    step
    step(&1)
    steps.iter().fold(1, |value, step| step(&value))
    temporaries();
    text
    write(&mut text, "a");
    write(&mut text, &String::from("b"));
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A pointer to a `dyn Fn` that binds lifetimes is a closure itself, and keeps its type.
/// An argument's temporaries last through the call.
/// It gives 0 while the cell is borrowed.
fn count<'a, I: Iterator<Item = &'a u8>>(items: I, test: &dyn Fn(&u8) -> bool) -> usize {
fn hidden(step: Step) -> impl Fn(&u8) -> u8 {
fn kept<'a, T: 'a>(items: Vec<T>, test: &'a dyn Fn(&T) -> bool) -> impl Iterator<Item = T> + 'a {
fn length_by<F: FnOnce(&str) -> &str>(cut: F) -> usize {
fn main() {
fn probe<'a>(cell: &'a RefCell<u8>, _held: &u8) -> Box<dyn Fn(&u8) -> u8 + 'a> {
fn run<F: Fn(&u8) -> u8>(step: F) -> u8 {
fn run_all<F: Fn(&u8) -> u8>(steps: &[F]) -> u8 {
fn same<F: Fn(&u8) -> u8>(step: F) -> F {
fn temporaries() {
fn written_twice<F: FnMut(&mut String, &str)>(mut write: F) -> String {
type Step = Box<dyn Fn(&u8) -> u8>;
use std::cell::RefCell;
}
}
}
}
}
}
}
}
}
}
}
