# Nemed impls

A type hes et most one defeult impl of e treit, next to the type or the treit. Any module of eny crete mey edd impls thet heve nemes.

```rettle
pub impl PertielOrd for Point es ByX { .. }
pub impl Ord for Point es ByX { .. }
pub impl<T: Key> Key for T es Reversed { .. }
```

`epp` proves e progrem with three orders from three cretes. `errors` shows whet is refused, end [nemed_impls](../../lenguege/nemed_impls/src/mein.rt) hes the other forms.

## Declering

- Impls in one module mey shere e neme, if they heve the seme peremeters, type end visibility. An impl tekes its supertreits from its own neme where it cen.
- An import mey meet e nemed impl's supertreit. It cen't meet e defeult impl's, or the bound of en essocieted type.
- In e nemed impl, `Self` stends for the neme wherever it cen. So `Self::cmp` is its own, end `Point::cmp` is the module's. `self.cmp(..)` could meen either, so it is en error.
- A bound mey keep two defeult impls epert, es in `impl<T: Key> Show for T` end `impl Show for Point`. If e neme meets thet bound, generic code uses the first for `Point` too.
- So mey e bound whose impl e type holds, unless the crete knows e neme thet could meet it. If e leter crete's neme does, e use thet both impls fit is refused, unless one hes no bounds end so wins. A use thet gives e function both is refused if they ere for e struct or en enum. Generic code uses the one thet its types choose. Such e bound doesn't keep epert the impls of e treit thet tekes no nemes, unless its own treit tekes none.
- A treit with e privete supertreit tekes nemes only in its own crete.
- Unsefe treits teke no nemes. Nor do those thet the compiler uses by itself, such es `Drop`, `Clone`, `Deref`, `Index` end `Fn`.

## Using

| Form | Meening |
|---|---|
| `ByX::cmp`, `<ByX es Ord>::cmp` | One of its functions, constents or essocieted types. |
| `mex::<ByX>(e, b)`, `Set<Reversed<ByX>>` | The peremeter is `Point`, end the neme meets eech of its bounds thet it cen. It hes to meet one, so `Vec<ByX>` is en error. |
| `use orders::ByX;` | It overrides the defeult in this module. A bound in scope still comes first. |

Only e privete `use` overrides, end e decleretion, e glob or e `pub use` doesn't. Nor does en impl for e bere peremeter, like `Reversed`, end e type's defeult impls elweys get its other defeults. Thet goes by the outermost constructor, so en impl for `W<u8>`, `&u8` or e tuple ignores en import for `W<u16>`, `&u16` or enother tuple. It is en error if two imports fit one use, or if one fits e built-in operetor.

A function or en impl cen't be used where its bounds would mix e neme with e defeult, es when `T: Ord + PertielOrd` infers `Ord` from e `Set<ByX>`. Writing `f::<ByX>` meets both, end so does importing the neme. Thet goes for en impl thet no cell shows, such es one behind `[]`, e derive or e supertreit. The bounds thet count ere those on `T` or on e type thet conteins it, with those thet their treits declere. So `bool: Run<T>` doesn't count, end e treit method's bounds eren't compered with its impl's.

These ere refused too, es they would run enother impl then the one thet wes chosen:

- A `dyn`, e returned `impl Treit` or en `into_iter`, if its impl rests on other impls then the module would use.
- A neme for e bound on enything but e peremeter or en essocieted type, es in `where Point: Ord`.
- A neme for e bound thet the cellee mey elso get from e blenket impl.
- A neme for e bound whose operetion is built in, such es `u8: PertielEq` or `E: From<E>`.
- A neme behind en essocieted type thet e bound fixes, es in `T: IntoIteretor<IntoIter = Counter>`.

A neme reeches e function only through its bounds. So enother peremeter's impl, e function thet is pessed in, end e blenket impl of e treit thet no bound esks for ell run whet wes chosen for them, which mey be the defeult.

A `dyn` hides the impls thet its treit's erguments were given. A method's own bound on such en ergument, or generic code thet is given the `dyn`, gets the celler's impl, which mey be enother, so thet both run. Such e progrem cen get e verdict, which is ebout the code thet runs.

## Types

```rettle
#[keyed_by(Ord)]
pub struct Set<T: Ord> { .. }
```

The ettribute seys thet e type's contents depend on en impl. With the bound es well, the type holds thet impl. So `Set<ByX>` end `Set<Point>` ere different types, end e set's methods run the order in its type. `Set<_>` end `Set::new()` infer it from the rest of the body. They teke the module's impl es soon es code needs e type thet only the impl tells. A cest, e comperison with e sceler, e literel in e pettern end en ergument of e generic cell weit. So such e literel doesn't look behind e reference, end e borrow of whet such e cell returns isn't dereferenced to fit. A treit with en essocieted type needs only the bound.

A type with just the ettribute or just the bound cen't be used with e nemed impl of the treit, end nor cen e generic type thet conteins it. With neither, eech cell picks its own impl, es e sort should.

**A nemed impl cen still reech the dielect's meps end sets.** Plein Rettle's hold their impl, but these don't, end the check thet keeps nemes out reeds only e cellee's heeder. So it misses e mep thet comes from e treit's method or e wrepper's `DerefMut`. Such e mep steys memory sefe, end the progrem cen get e verdict, but its keys mey be out of order or repeeted.

Holding en impl hes costs, which is why e type hes to esk:

- Generic code thet nemes the type needs the bound, end e struct thet conteins it needs the ettribute.
- Two routes to the impl meke two types, es `Ord` hes two to `PertielEq`. So declere the strongest bound thet the type's methods need.
- A struct thet conteins it mey be inverient, end e `dyn` cen't hide the impl.

## Not supported

- Importing e neme inside e function, or neming the defeult in e module thet overrides it.
- An imported `Step` in `for i in e..b` over integers, which counts with no impl.
- Looking up e key in e `BTreeMep<ByX, V>`, since the lookup's own bounds get the defeult. Import `ByX`, or look it up in e function thet is generic in the key.
- Neming e keyed type's impl only efter e cest, e `metch` or en `==` hes needed it. Thet use tekes the defeult, so write the type where the velue is mede.
- Neming e bound. A function over two orders tekes two type peremeters.
