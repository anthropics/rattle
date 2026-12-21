





    format!("{error} {:?}", error.source())
    let (borrowed, owned): (Cow<u8>, Cow<u8>) = (Cow::Borrowed(&1), Cow::Owned(1));
    let (text, bytes): (Cow<str>, Cow<[u8]>) = ("text".into(), b"ab".into());
    let shared: Arc<dyn Error + Send + Sync> = Arc::new(fmt::Error);
    println!("{:?} {:?}", Box::<[u8]>::from(bytes), (1..3).collect::<Cow<[u8]>>());
    println!("{:?} {:?}", Rc::<[u8]>::from(bytes.clone()), Arc::<[u8]>::from(bytes.clone()));
    println!("{} {}", borrowed == owned, borrowed < owned);
    println!("{} {}", Box::pin(1) == Box::pin(2), Box::pin(1) < Box::pin(2));
    println!("{} {}", described(shared), Box::<dyn Error>::from(text));
    println!("{} {}", Rc::<str>::from(text.clone()), Arc::<str>::from(text.clone()));
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Conversions and comparisons of a `Cow`, a pinned box and a shared error.
fn described(error: impl Error) -> String {
fn main() {
use std::borrow::Cow;
use std::error::Error;
use std::fmt;
use std::rc::Rc;
use std::sync::Arc;
}
}
