










        *light = Light::Off;
        println!("a count of {count}");
        println!("a light at {level}");
        println!("a point at {}", point.x);
        println!("something else, and a u64: {}", value.is::<u64>());
        println!("the text {text}");
        println!("{} names", names.0.len());
    describe(&*boxed);
    describe(&4u64);
    describe(&4usize);
    describe(&light);
    describe(&light);
    describe(&Names(Vec::new()));
    describe(&Point { x: 3 });
    describe(&String::from("hello"));
    if let Some(light) = value.downcast_mut::<Light>() {
    if let Some(point) = value.downcast_ref::<Point>() {
    let boxed: Box<dyn Any> = Box::new(Point { x: 5 });
    let mut light = Light::On(7);
    Off,
    On(u8),
    println!("{} {}", is_point(&Point { x: 0 }), is_point(&light));
    pub x: i32,
    turn_off(&mut light);
    TypeId::of::<T>() == TypeId::of::<Point>()
    }
    }
    } else if let Some(count) = value.downcast_ref::<usize>() {
    } else if let Some(Light::On(level)) = value.downcast_ref::<Light>() {
    } else if let Some(names) = value.downcast_ref::<Names>() {
    } else if let Some(text) = value.downcast_ref::<String>() {
    } else {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Downcasts that get a verdict.
enum Light {
fn describe(value: &dyn Any) {
fn is_point<T: Any>(_value: &T) -> bool {
fn main() {
fn turn_off(value: &mut dyn Any) {
struct Names(Vec<String>);
struct Point {
use std::any::Any;
use std::any::TypeId;
}
}
}
}
}
}
