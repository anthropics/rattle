# Named impls

A type has at most one default impl of a trait, next to the type or the trait. Any module of any crate may add impls that have names.

```rattle
pub impl PartialOrd for Point as ByX { .. }
pub impl Ord for Point as ByX { .. }
pub impl<T: Key> Key for T as Reversed { .. }
```

`app` proves a program with three orders from three crates. `errors` shows what is refused, and [named_impls](../../language/named_impls/src/main.rt) has the other forms.

## Declaring

- Impls in one module may share a name, if they have the same parameters, type and visibility. An impl takes its supertraits from its own name where it can.
- An import may meet a named impl's supertrait. It can't meet a default impl's, or the bound of an associated type.
- In a named impl, `Self` stands for the name wherever it can. So `Self::cmp` is its own, and `Point::cmp` is the module's. `self.cmp(..)` could mean either, so it is an error.
- A bound may keep two default impls apart, as in `impl<T: Key> Show for T` and `impl Show for Point`. If a name meets that bound, generic code uses the first for `Point` too.
- So may a bound whose impl a type holds, unless the crate knows a name that could meet it. If a later crate's name does, a use that both impls fit is refused, unless one has no bounds and so wins. A use that gives a function both is refused if they are for a struct or an enum. Generic code uses the one that its types choose. Such a bound doesn't keep apart the impls of a trait that takes no names, unless its own trait takes none.
- A trait with a private supertrait takes names only in its own crate.
- Unsafe traits take no names. Nor do those that the compiler uses by itself, such as `Drop`, `Clone`, `Deref`, `Index` and `Fn`.

## Using

| Form | Meaning |
|---|---|
| `ByX::cmp`, `<ByX as Ord>::cmp` | One of its functions, constants or associated types. |
| `max::<ByX>(a, b)`, `Set<Reversed<ByX>>` | The parameter is `Point`, and the name meets each of its bounds that it can. It has to meet one, so `Vec<ByX>` is an error. |
| `use orders::ByX;` | It overrides the default in this module. A bound in scope still comes first. |

Only a private `use` overrides, and a declaration, a glob or a `pub use` doesn't. Nor does an impl for a bare parameter, like `Reversed`, and a type's default impls always get its other defaults. That goes by the outermost constructor, so an impl for `W<u8>`, `&u8` or a tuple ignores an import for `W<u16>`, `&u16` or another tuple. It is an error if two imports fit one use, or if one fits a built-in operator.

A function or an impl can't be used where its bounds would mix a name with a default, as when `T: Ord + PartialOrd` infers `Ord` from a `Set<ByX>`. Writing `f::<ByX>` meets both, and so does importing the name. That goes for an impl that no call shows, such as one behind `[]`, a derive or a supertrait. The bounds that count are those on `T` or on a type that contains it, with those that their traits declare. So `bool: Run<T>` doesn't count, and a trait method's bounds aren't compared with its impl's.

These are refused too, as they would run another impl than the one that was chosen:

