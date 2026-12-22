












            Failure::Caused(cause) => Some(cause.as_ref()),
            Failure::Named(_) => None,
        *failure = Failure::Named("new");
        match self {
        write!(f, "failure")
        write!(f, "wrap")
        }
    // What holds an error isn't that error.
    [error.is::<Failure>(), error.is::<ParseIntError>(), error.is::<ParseFloatError>(), error.is::<fmt::Error>()]
    Caused(Box<dyn Error>),
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
    if let Some(failure) = error.downcast_mut::<Failure>() {
    let error = error.downcast::<io::Error>().unwrap_err();
    let error = parse("x").unwrap_err();
    let inner: &'static dyn Error = &fmt::Error;
    let mut error: Box<dyn Error> = Box::new(Failure::Caused(error));
    let outer: Box<dyn Error> = Box::new(inner);
    let shared: Box<dyn Error + Send + Sync> = io::Error::from(io::ErrorKind::NotFound).into();
    Named(&'static str),
    Ok(text.parse()?)
    println!("{:?} {:?} {:?}", kinds(&fmt::Error), kinds(&Wrap(fmt::Error)), kinds(&Box::new(fmt::Error)));
    println!("{:?} {:?}", error.downcast_ref::<ParseIntError>(), error.downcast_ref::<Failure>());
    println!("{:?} {:?}", kinds(&*error), error.source().map(kinds));
    println!("{:?}", error.downcast::<Failure>());
    println!("{:?}", kinds(&*outer));
    println!("{:?}", shared.downcast_ref::<io::Error>().map(|it| it.kind()));
    println!("{}", Box::<dyn Error>::from("text").is::<Failure>());
    }
    }
    }
    }
#[derive(Debug)]
#[derive(Debug)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
enum Failure {
fn kinds(error: &(dyn Error + 'static)) -> [bool; 4] {
fn main() {
fn parse(text: &str) -> Result<u8, Box<dyn Error>> {
impl Error for Failure {
impl fmt::Display for Failure {
impl<T: fmt::Debug> Error for Wrap<T> {}
impl<T> fmt::Display for Wrap<T> {
struct Wrap<T>(T);
use std::error::Error;
use std::num::{ParseFloatError, ParseIntError};
use std::{fmt, io};
}
}
}
}
}
}
}
