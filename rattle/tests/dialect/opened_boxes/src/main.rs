









        *log = *self;
        Box::new(*self / 2)
        names.push(count.to_string());
        names.push(self.to_string());
        step = step.next(&mut names);
        text
    *first = 1;
    *pair
    count(Box::new(0u8), &mut names);
    fn count(self: Box<Self>, names: &mut Vec<String>, count: usize) {
    fn count(self: Box<Self>, names: &mut Vec<String>, count: usize);
    fn next(self: Box<Self>, names: &mut Vec<String>) -> Box<dyn Step> {
    fn next(self: Box<Self>, names: &mut Vec<String>) -> Box<dyn Step>;
    fn pick<'a>(self: Box<Self>, log: &mut u8, text: &'a str) -> &'a str {
    fn pick<'a>(self: Box<Self>, log: &mut u8, text: &'a str) -> &'a str;
    for _ in 0..2 {
    let (mut step, mut names, mut log): (Box<dyn Step>, _, _) = (Box::new(8u8), Vec::new(), 0);
    let first = &mut pair.0;
    let mut pair = Box::new((0, 0));
    let picked = step.pick(&mut log, &text);
    let text = String::from("a");
    pair.1 = 2;
    println!("{:?}", beside_a_lent_field(Box::new(1u8), &mut names));
    println!("{picked} {log} {names:?}");
    step.count(names, names.len())
    step.next(names);
    }
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Calls that take a `dyn`'s box, with borrowed arguments and results.
/// One field of a box stays lent while another is written.
/// The second argument reads what the first one lends.
fn beside_a_lent_field(step: Box<dyn Step>, names: &mut Vec<String>) -> (u8, u8) {
fn count(step: Box<dyn Step>, names: &mut Vec<String>) {
fn main() {
impl Step for u8 {
trait Step {
}
}
}
}
}
