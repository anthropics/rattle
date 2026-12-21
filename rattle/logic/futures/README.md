# Futures

An `async fn` is proved as straight-line code. Start with `../descriptions/src/Futures.antt`, which is the only file that a function's statement mentions.

```rattle
async fn set_later(target: &mut u8, value: u8)
    ensures { target.new ≡ value }
    canceled { target.new ≡ target.old }
{
    let mut copy = 0;
    other::set_later(&mut copy, value).await;
    *target = copy;
}
```

## Big ideas

1. **Its result is an ordinary opaque type.** A caller is proved for any type whose `Future` and `Drop` keep the clauses.
2. **An `await` is a call that may also be canceled.** Every variable, loan and fact is still there afterwards. The `canceled` clause is a goal at each `await`, and before the first poll. A linear future has no drop, and so none of those goals.
3. **Nobody writes an invariant for a state.** A suspended future owns what the checker's state means at its `await`, so its type is worked out from the derivation.
4. **The proof is of the state machine's own MIR.** That is four ordinary functions, which create, poll, finish and drop it. The derivation from a label on also serves a poll that starts there.
