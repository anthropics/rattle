# Contracts in macros

**This is provisional.** A macro's rules may write clauses, ghost members, ghost fields and marks such as `#[total]`.

```
macro_rules! counters {
    ($($name:ident: $integer:ty, $limit:literal;)*) => {$(
        pub fn $name(count: $integer) -> $integer
            requires { count < $limit }
            ensures { result ≡ count + 1 }
        {
            count + 1
        }
    )*};
}

counters! { next_small: u8, 255; next_large: u16, 65535; }
```

## What a `$name` means

AnTT parses the text as it is written, and each `$name` in it is a variable that a `let` binds around the term. So it has to be a whole name, with spaces around it, and can't be in a case's pattern. A binder of that name hides it. Its argument is one of these:

| Argument | Value |
|---|---|
| `255`, `0xff` | That `ℕ`. It can't have a sign or a suffix. |
| `true`, `false` | That `Bool` |
