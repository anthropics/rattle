

































            break 'found Loud("early").get();
            break;
            let _inner = Loud("inner");
            Loud("one").get()
            Loud("temporary").get()
            return None;
        1
        1 => {
        a + b
        drop(Loud("temporary").get())
        if leave {
        if Loud("test").get() == 1 {
        if turns == 2 {
        Lent(&index).look()
        Lent(&self).look()
        let _inner = Loud("inner");
        let _inner = Loud("inner");
        let _variable = Loud("variable");
        let _variable = Loud("variable");
        let _variable = Loud("variable");
        let _variable = Loud("variable");
        let _variable = Loud("variable");
        Loud("late").get()
        Loud("left").get()
        Loud("taken").get()
        Loud("temporary").get()
        Loud("temporary").get()
        Loud("temporary").get()
        None
        None
        other => Loud("other").get() + other,
        print!("call ");
        print!("else ");
        print!("else ");
        print!("lent ");
        print!("then ");
        print!("then ");
        print!("turn ");
        print!("{} ", lock.try_lock().is_err());
        print!("{} ", self.0);
        println!("= {:?}", $call);
        Some(1)
        Some(it + Loud("inner").none()?)
        turns += step;
        {
        }
        }
        }
        }
        }
    ($($call:expr),*) => {$(
    )*};
    assert_eq!(Loud("left").get(), name.get());
    assert_ne!(*cell.borrow(), 2, "{}", Loud("unused").get())
    call(Loud("argument"))
    fn drop(&mut self) {
    fn drop(&mut self) {
    fn drop(&mut self) {
    fn get(&self) -> u8 {
    fn look(&self) {}
    fn none(&self) -> Option<u8> {
    fn some(&self) -> Option<u8> {
    for _ in 0..2 {
    for index in 0..2u8 {
    format!("{} {:?}", Loud("argument").get(), list)
    if let Some(_) = *Box::new(Some(Loud("boxed"))) {
    if let Some(_) = *lock.lock().unwrap() {
    if let Some(_) = Loud("first").none() {
    if let Some(_) = Loud("subject").none() {
    if let Some(it) = Loud("subject").none() { it } else { 2 }
    if let Some(it) = Loud("subject").some() {
    if take {
    let _dropped = LendsItself(Loud("field"));
    let _outer = Loud("outer");
    let _variable = Loud("variable");
    let _variable = Loud("variable");
    let _variable = Loud("variable");
    let _variable = Loud("variable");
    let _variable = Loud("variable");
    let _variable = Loud("variable");
    let add = |a: u8, b: u8| {
    let call = |_parameter: Loud| {
    let cell = RefCell::new(1);
    let cell = RefCell::new(vec![1]);
    let is_lent = { cell.borrow().len() } == 1 && cell.try_borrow_mut().is_err();
    let list = vec![Loud("item").get(); 2];
    let lock = Mutex::new(None::<u8>);
    let mut pair = Box::new((Loud("left"), 1));
    let mut turns = 0;
    let name = Loud("name");
    let still = ({ cell.borrow().len() }, cell.try_borrow_mut().is_err());
    let sum = add({ Loud("first").get() }, { Loud("second").get() });
    let value = 'found: {
    let value = if let Some(it) = Loud("subject").some() { it } else { 0 } + Loud("right").get();
    let value = {
    Loud("temporary").get()
    match Loud("subject").get() + number {
    pair.1 + Box::new(Loud("last")).get()
    pair.1 += Box::new(Loud("temporary")).get();
    print!("after ");
    print!("after ");
    print!("after ");
    print!("after ");
    print!("after ");
    print!("after ");
    print!("{is_lent} {still:?} ");
    show!(early_exits(true), early_exits(false), labeled(), boxes(), closures(), guards(), macros());
    show!(in_branches(true), in_branches(false), in_arms(0), in_arms(1), in_loops());
    show!(last_assertion(), bound_outside());
    show!(tail(Loud("parameter")), nested_tails(), in_a_let(), in_an_argument(), in_a_statement());
    show!(through_else(), through_else_if(), through_a_statement(), last_if_let());
    sum
    value
    value
    value
    while let Some(_) = Loud("last").none() {}
    while let Some(step) = Loud("test").some() {
    {
    {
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
    }
    }
    }
    }
    }
    }
    } else if let Some(_) = Loud("second").none() {
    } else {
    } else {
    } else {
    } else {
    } else {
    };
    };
    };
    };
    };
// Modified by Anthropic, 2026-12-14
// See NOTICE for its origin and license.
//! Code for the editions before 2024, in which some temporaries end later.
/// A loop's variable and `self` aren't the block's own, so they outlast its temporaries.
fn bound_outside() {
fn boxes() -> u8 {
fn closures() -> u8 {
fn early_exits(leave: bool) -> Option<u8> {
fn guards() {
fn in_a_let() -> u8 {
fn in_a_statement() {
fn in_an_argument() -> u8 {
fn in_arms(number: u8) -> u8 {
fn in_branches(take: bool) -> u8 {
fn in_loops() {
fn labeled() -> u8 {
fn last_assertion() {
fn last_if_let() -> u8 {
fn macros() -> String {
fn main() {
fn nested_tails() -> u8 {
fn tail(_parameter: Loud) -> u8 {
fn through_a_statement() -> u8 {
fn through_else() {
fn through_else_if() {
impl Drop for LendsItself {
impl Drop for Loud {
impl Loud {
impl<T> Drop for Lent<'_, T> {
impl<T> Lent<'_, T> {
macro_rules! show {
struct LendsItself(Loud);
struct Lent<'a, T>(&'a T);
struct Loud(&'static str);
use std::cell::RefCell;
use std::sync::Mutex;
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
}
}
}
}
}
