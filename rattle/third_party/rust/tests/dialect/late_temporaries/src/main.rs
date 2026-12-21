// Modified by Anthropic, 2026-12-14
// See NOTICE for its origin and license.

//! Code for the editions before 2024, in which some temporaries end later.

use std::cell::RefCell;
use std::sync::Mutex;

struct Loud(&'static str);

impl Loud {
    fn get(&self) -> u8 {
        1
    }

    fn some(&self) -> Option<u8> {
        Some(1)
    }

    fn none(&self) -> Option<u8> {
        None
    }
}

impl Drop for Loud {
    fn drop(&mut self) {
        print!("{} ", self.0);
    }
}

fn tail(_parameter: Loud) -> u8 {
    let _variable = Loud("variable");
    Loud("temporary").get()
}

fn nested_tails() -> u8 {
    let _outer = Loud("outer");
    {
        let _inner = Loud("inner");
        {
            Loud("temporary").get()
        }
    }
}

fn in_a_let() -> u8 {
    let value = {
        let _variable = Loud("variable");
        Loud("temporary").get()
    };
    print!("after ");
    value
}

fn in_an_argument() -> u8 {
    let add = |a: u8, b: u8| {
        print!("call ");
        a + b
    };
    let sum = add({ Loud("first").get() }, { Loud("second").get() });
    sum
}

fn in_a_statement() {
    {
        let _variable = Loud("variable");
        Loud("temporary").get()
    };
    print!("after ");
}

fn in_branches(take: bool) -> u8 {
    let _variable = Loud("variable");
    if take {
        let _inner = Loud("inner");
        Loud("taken").get()
    } else {
        Loud("left").get()
    }
}

fn in_arms(number: u8) -> u8 {
    let _variable = Loud("variable");
    match Loud("subject").get() + number {
        1 => {
            let _inner = Loud("inner");
            Loud("one").get()
        }
        other => Loud("other").get() + other,
    }
}

fn in_loops() {
    for _ in 0..2 {
        let _variable = Loud("variable");
        drop(Loud("temporary").get())
    }
    let mut turns = 0;
    while let Some(step) = Loud("test").some() {
        turns += step;
        if turns == 2 {
            break;
        }
        print!("turn ");
    }
    while let Some(_) = Loud("last").none() {}
    print!("after ");
}

fn through_else() {
    if let Some(_) = Loud("subject").none() {
        print!("then ");
    } else {
        print!("else ");
    }
    print!("after ");
}

fn through_else_if() {
    if let Some(_) = Loud("first").none() {
    } else if let Some(_) = Loud("second").none() {
    } else {
