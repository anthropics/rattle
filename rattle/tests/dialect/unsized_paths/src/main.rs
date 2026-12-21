




















        "reference"
        "text"
        <dyn Display as Display>::fmt(self.2, f)?;
        <str as Debug>::fmt(self.0, f)?;
        Debug::fmt(self.1, f)?;
        Debug::fmt(self.3, f)
        Display::fmt(self.0, f)?;
        self.0
        self.0 = 5;
    <dyn Source as Gives<u8>>::reset(source);
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    fn give(&self) -> T;
    fn give(&self) -> u8 {
    fn reset(&mut self) {
    fn reset(&mut self);
    fn which(&self) -> &'static str {
    fn which(&self) -> &'static str {
    fn which(&self) -> &'static str;
    hasher.finish()
    let (mut bytes, number): (Vec<u8>, &dyn Display) = (vec![1, 2], &7);
    let error: Box<dyn Error> = "bad".into();
    let mut hasher = DefaultHasher::new();
    let owned: (String, Vec<u8>) = (<str as ToOwned>::to_owned("a"), <[u8] as ToOwned>::to_owned(&bytes));
    let source: &mut dyn Source = &mut Five(0);
    let text = String::from("t");
    let texts: Vec<String> = ["x", "y"].into_iter().map(<str as ToString>::to_string).collect();
    println!("{:>4}", Shown("a", &bytes, number, Path::new("p")));
    println!("{:?} {:?} {}", <Path>::to_str(Path::new("a")), <CStr>::to_str(c"b"), <OsStr>::len(OsStr::new("c")));
    println!("{:?} {}", Ord::cmp(&bytes[..], &bytes[..1]), <[u8] as PartialEq>::ne(&mut bytes[..], &[1]));
    println!("{owned:?} {:?}", <Path as ToOwned>::to_owned(Path::new("a")));
    println!("{texts:?}");
    println!("{} {:?} {:?}", PartialEq::eq("a", "b"), Ord::cmp("a", "b"), <str as Ord>::cmp("b", "a"));
    println!("{} {:?} {}", str::eq("a", "a"), str::partial_cmp("a", "b"), <[u8]>::lt(&bytes, &[1]));
    println!("{} {:?}", <str as ToString>::to_string(&text), <str as Ord>::cmp(&text, &&"t"));
    println!("{} {} {}", str::to_string("a"), ToString::to_string("b"), <str as ToString>::to_string("c"));
    println!("{} {}", <dyn Error>::to_string(&*error), <dyn Error as Error>::source(&*error).is_none());
    println!("{} {}", <dyn Source as Gives<u8>>::give(source), <dyn Source>::give(source));
    println!("{} {}", <str as Which>::which("a"), <&str as Which>::which(&"a"));
    println!("{} {}", PartialEq::eq(&String::from("a"), "a"), PartialOrd::lt("a", "b"));
    println!("{} {}", ToString::to_string(number), <dyn Display>::to_string(number));
    println!("{}", hashed(|it| Hash::hash("a", it)) == hashed(|it| "a".hash(it)));
    println!("{}", hashed(|it| Hash::hash(&bytes[..], it)) == hashed(|it| bytes[..].hash(it)));
    write(&mut hasher);
    }
    }
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A trait's method that a path names, for something with no size.
fn hashed(write: impl Fn(&mut DefaultHasher)) -> u64 {
fn main() {
impl Display for Shown<'_> {
impl Gives<u8> for Five {
impl Source for Five {}
impl Which for &str {
impl Which for str {
struct Five(u8);
struct Shown<'a>(&'a str, &'a [u8], &'a dyn Display, &'a Path);
trait Gives<T> {
trait Source: Gives<u8> {}
trait Which {
use std::error::Error;
use std::ffi::{CStr, OsStr};
use std::fmt::{self, Debug, Display};
use std::hash::{DefaultHasher, Hash, Hasher};
use std::path::Path;
}
}
}
}
}
}
}
}
