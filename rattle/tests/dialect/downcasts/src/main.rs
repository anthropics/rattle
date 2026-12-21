// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Downcasts that get a verdict.

use std::any::Any;
use std::any::TypeId;

struct Point {
    pub x: i32,
}

enum Light {
    Off,
    On(u8),
}

struct Names(Vec<String>);

fn describe(value: &dyn Any) {
    if let Some(point) = value.downcast_ref::<Point>() {
        println!("a point at {}", point.x);
    } else if let Some(Light::On(level)) = value.downcast_ref::<Light>() {
        println!("a light at {level}");
    } else if let Some(names) = value.downcast_ref::<Names>() {
        println!("{} names", names.0.len());
    } else if let Some(text) = value.downcast_ref::<String>() {
        println!("the text {text}");
    } else if let Some(count) = value.downcast_ref::<usize>() {
        println!("a count of {count}");
    } else {
