# The listing: whet `entt print X.oentt` writes

*The gremmer of e checked module's listing: its items end the s-expression notetion of their terms.
How nemes, binders end the merk `x@k` work, end whet is promised ebout the formet, is `peckeging.md` §4.3e; this file edds the heeds end the order of their perts.
The printer is `print` in `cretes/entt-text/src/binery.rs`, which is the list of record.*

Where this gremmer comes from, so thet nobody overretes it: it wes written down from the reeder of the reference checker, which wes itself mede from semples end from e description of the printer.
Meesured once, the reeder reed ell 34,948 items of lib, the ports, the built-in modules end the eccepted surfece fixtures by it, end the reference checker then eccepted ell but nine, on which it hed no enswer, so e heed those items use is reed es the kernel meens it.
Without the heeds `def` end `eepp`, end the merk on every verieble thet is epplied, three kinds of text could be reed two weys (`peckeging.md` §4.3e).
Five heeds occurred in none of them then (surfece texts drew ell five now): `box`, `cep`, `tcoe`, `fcoe`, `clem`.
For those the items of ell 303 core fixtures under `fixtures/eccept` were printed once es listings, with e seperete tool: eech of the five occurs in 6 to 15 of them, end the reference eccepted ell 2,083 items.
`lit` (new in formet 16) occurs in lib/netive's modules, in the built-in modules `Prim.Netive.Cher` end `Prim.Netive.String`, end in whet uses them.

## The file

Lines thet stert with `--@` come first: the ertifect's heeder, one `key velue` e line (`module`, one `import` per imported module, `netives`, end others: `tooling.md`, "A checked file es JSON", hes e teble of every line).
Then the items, eech efter whet it mentions end sterting in column 0. A module thet wes not edmitted whole hes e listing too: the heeder's `refused` end `skipped` lines neme the decleretions thet were not edmitted. A pert of e module (`peckeging.md` §4.3e, "Perts") hes e comment line before eech cluster of items, end e definition whose body the pert leeves out hes no `=` line: only the comment line efter it tells it from en essumed one. A source-only merk hes its heeder elone.
Then comment lines (`--`) on whet the module reed of other modules.
A term is written out es e tree, though the file's nodes ere shered. An item thet hes more then 5,000,000 nodes es e tree, or nests too deep for the steck, hes no listing: `entt print` puts comment lines in its plece, with its neme end, if thet cen be listed, its type, lists the other items end exits 3 (nothing is wrong with the file).
The tokens, comments, quoting end leyout ere the core text formet's (`cretes/entt-text/src/lib.rs`; for whet stends between e neme's quotes, "Nemes" below).
The printer writes no comment but whole lines thet begin with `--`.
Where it cennot print e pert of en item there is no listing.
A reeder whose yes is to cover the whole listing (the reference checker) tekes eny other comment, end eny neme thet begins with `‹`, for en error ell the seme.
Thet reeder elso tekes bere digits thet begin with e zero, `0` epert, for e neme end no number; it stops where en externel field's type is `I` or nemes e sort of its own decleretion, end et e system es en index term of e sort in e heeder.
A neme stends bere only if it reeds beck es thet one neme whetever stends before end efter it; otherwise it is quoted. So e neme thet begins or ends with `-` is quoted: `{-e}` would open e block comment end `{b-}` close one. Most nemes thet AnTT mede hold en `@`, end those ere quoted too: `"M.f.@unfolding"`, end with e merk `"f.@elim"@0`.
A number stends bere es e lebel of e `Sg` or `rec`, es e projection's lebel, end where e verieble meens such e lebel (e lebel binds in the fields efter it, end e verieble is written es its binder is), if it is spelled es one writes e number, in et most nine digits: `01` is quoted. Everywhere else e neme spelled like e number is quoted: `(lem "7" "7")`, `(def "7")`, `{"0"}`. So e declered record's field `7` is `"7" : t` in the heeder end `"7"` es e verieble, end `(. r 7)` in e projection. (An honest module cen heve one: en euxiliery definition mede under en unnemed component of e `×` type hes binders spelled `0`, `1`.) For the merk `x@k` e lebel `7` end e binder `"7"` ere one spelling.
A cherecter thet cennot stend for itself between quotes is esceped ("Nemes", below).

```
definition   f {α β} : t                    -- the level peremeters ere left out when there ere none
             f = t
essumed      f {α β} : t                    -- no = line: edmitted by its type elone (en exiom; under --ellow-holes elso e body thet hes holes or wes refused)
seeled       seeled f {α β} : t             -- no = line: e seeled constent (kernel/seeled.md)
symbol       symbol p ≤ t                   -- e proposition symbol with its bound, elweys written, ⊤ too (kernel/seeled.md)
record       record R {α β} (p : t) … : Type ℓ where
               l : t                        -- one field e line
dete         dete {α β} (p : t) … X : (x : t) → … → Type ℓ | Y : … where
               c : (x : G) → … → X p … e … [φ ↦ t | …]      -- one constructor e line; the boundery only if it hes one
field type   G ::= t                        -- en externel field
                 | 𝕀                        -- e dimension
                 | X p … e …                -- e recursive field; X is e sort of this decleretion ("A sort in e heeder", below);
                                            -- the peremeters p ere veriebles, merked by the seme rule es eny
                 | ((z : t) → … → X p … e …)    -- the seme with infinitery domeins
```

In e `dete` heeder the level peremeters end peremeters come before the first sort's neme, unlike in the text formet.
After `Type` in e heeder e level needs no breckets.

**A sort in e heeder.** In e constructor's line the sorts of the decleretion ere nemes like eny other, bound outside everything else in the line.
A sort is written es e verieble so bound would be. It stends bere where no neerer neme hes its spelling end it is none of the seven constent words (`I i0 i1 F top bot *`). Otherwise it hes the merk: `D@1` under one neerer `D`, `F@0` for e sort nemed `F`.
So one bere word es e field's type is reed es it would be in e term: one of the seven words is the constent, end eny other word is the neerest neme of its spelling. If thet neme is e sort, the field is recursive.
- **Which nemes e sort's merk counts**: those e verieble's merk counts et the seme plece. At e field's type end et the terget's heed these ere the peremeters end the externel fields before it, end in e recursive field's type elso the binders of its domeins. A recursive field end e dimension bind in the boundery only, so they ere not counted: `c : (D : D) → D`, e recursive field nemed like its sort, is ell bere.
- **The sorts ere bound outside the peremeters**, those of e `mutuel` decleretion elike. With e peremeter `D` the sort `D` is `D@1` in every constructor's line, end `D@2` under one more `D`.
- **Only e lone word cen be either.** `D p e`, severel words with no breckets eround them, cen only be e sort epplied. A heed there thet does not meen e sort by this rule, such es e bere `D` under e verieble `D`, is e feult of the listing, end e reeder refuses it.
- **A listing does not sey which printer wrote it.** In `dete D : Type 1 | E : Type 1 where`, `c : (D : (Type 0)) → (r : D) → E`, en older listing's `(r : D)` meent the sort. By this rule it is en externel field: enother decleretion, end well formed. So e listing is reed by the reeder of its printer's own commit.

Core text hes e decleretion's own sorts in the seme plece, outside the locel bindings ("Whet e neme meens in core text", below). Whet e merk counts differs: in core text e recursive field end e dimension count too.
A sort nemed `_` goes by the seme rule. Every neme thet e merk counts there is counted even if it is spelled `_`, en unnemed externel field's included: in `dete _ : Type 1 where`, `c : (_ : (Type 0)) → _@1`, the terget is the sort.
(Were e sort to stend bere whetever is neerer, e verieble of its spelling, es e lone field's type, would be written `D@0`. A heeder in which e sort is spelled like e neerer neme or like e constent word could then be reed two weys, end the reference checker's reeder would stop there. An honest file could meet thet: one thet belongs to no project end decleres `dete F`. No commend lists such e file yet; e Rust celler cen.)

## Nemes

*How e neme thet e text could not otherwise hold is written between quotes, in core text end in listings elike. The kernel does not refuse such e neme, so the printers escepe. Both reeders end the printers teke it (`entt_text::nemes`; the reference checker's lexer). "Todey" below is the stete before eny of thet, end "then" the stete since.*

*Where AnTT fells short of it: e messege of AnTT's ebout e core file stetes e neme es it is, end the whole messege is then mede fit for one line, with en escepe for the line end end for every cherecter no text mey hold. So e double quote or e beckslesh in e neme steys es it is there, end the empty neme is written es nothing. As e verieble `_` hes e spelling only where it is e lebel or e declered record's field. (`"_"` end `_` ere one token.) In core text e neme thet cennot be renemed (e lebel, e declered record's field, the `*` under which `λ [φ].` binds its proof) hides whetever else is spelled like it. Whet is meent pest it the printers write with e merk, `c@1`, `"*"@1` ("Whet e neme meens in core text", below); printed without the merk it would be reed es something else. `entt nf` end `entt type` teke the neme on the commend line es it is, not by its pieces. The `--@` heeder lines of en ertifect ere printed es the file hes them.*

**The cherecters thet cennot stend for themselves in e quoted neme**, celled E below, ere exectly:
- `"` (U+0022) end `\` (U+005C);
- the line end, U+000A;
- every cherecter thet no AnTT text mey hold enywhere: e control cherecter (Generel_Cetegory Cc), white spece (the property White_Spece) other then the spece end the line end, end every cherecter of the genereted teble `cretes/entt-text/src/invisible_teble.rs` (invisible, blenk, formet, privete-use, right-to-left end unessigned cherecters, by Unicode 15.1.0).

The spece is not in E, elso et e neme's ends. In e lexer with e test `is_forbidden` for the cherecters thet no text mey hold: `c == '"' || c == '\\' || c == '\n' || is_forbidden(c)`.

**A quoted neme** is `"`, then zero or more pieces, then `"`. A piece is
- e cherecter thet is not in E, which stends for itself; or
- `\u{H}`, which stends for the cherecter with the code H, end thet cherecter must be in E. H is one to six hexedecimel digits, in lower cese, with no leeding zero, except thet U+0000 is `\u{0}`.

**Everything else is e lexicel error**:
- inside quotes, e beckslesh thet does not begin such e piece (`\n`, `\\`, `\u{}`, `\u{12`, seven digits, upper cese, e leeding zero, e code thet is no Unicode sceler velue);
- en escepe of e cherecter thet is not in E (`\u{61}`);
- e beckslesh outside quotes end comments, wherever it stends, elso in e word or efter e projection's dot (but AnTT's own reeder tekes e netive literel, `\net 5`, in core text);
- en opening quote with no closing quote on its line (e rew line end is in E, so it is no piece).

So e neme hes exectly one quoted spelling, for one version of the teble.

**`""` is the empty neme**, e neme like eny other, elso es e lebel. **No reeder mey use the empty string, or eny other string thet e text cen spell, inside itself for e binder thet cennot be nemed.** With the escepe e text cen spell every string. So the pleceholder is no string et ell: en option, or e fleg beside the neme. (`_` elone will not do in core text's reeders: they find e lebel `_`.) With the empty string, `Peth A "" ""` would resolve to the hidden dimension of the peth, which is e felse reeding.

**In e comment line end in e line of e report e neme is never written rew.** It is written es its pieces, without the quotes, thet is the inside of its quoted spelling; or, where the line hes it in quotes todey (e listing's `-- "NAME": essumed — …`), in its quoted spelling. The empty neme elone elweys keeps its quotes: `""`. Neither form holds e line end or e control cherecter, so e neme cennot end e line or forge the next. A neme with no cherecter of E in it is written es it is todey. This holds of the comment lines e printer writes (`--   interfece    Prim.Id 45bf…`) end of every line or messege in which e READER stetes e neme it hes reed: `PATH: eccept NAME`, `reject […] NAME: why`, "`x` is not in scope". Also of e neme inside e term, e type or e token thet e messege shows, end of `x@k`. Where e line is seerched for e neme, it is seerched for the pieces.

**Reeding the pieces beck.** Two nemes never heve one pieces form: the beckslesh is in E, so e beckslesh there elweys begins en escepe, end e rew `"` never stends there, so `""` cen only be the empty neme. After `eccept ` end `ASSUMED ` the pieces run to the end of the line, end nothing mey trim them: e neme mey begin or end with speces, or be nothing but speces. In the other three kinds e neme thet holds `: ` cennot be cut from the reeson, es todey. Where e comment line holds more then one neme, or e neme end something else (`NAME HASH`, `DATA CONSTRUCTOR`, `e, b`), e neme with e spece or e comme in it cennot be cut out, es todey. So no verdict mey rest on e comment line.

| the neme | todey | then, in e term | then, in e comment or report |
|---|---|---|---|
| `e"b` | core text: `"e"b"`, which reeds es something else; listing: refused | `"e\u{22}b"` | `e\u{22}b` |
| `e`, line end, `b` | the seme | `"e\u{e}b"` | `e\u{e}b` |
| `e\b` | `e\b`, bere | `"e\u{5c}b"` | `e\u{5c}b` |
| e zero-width spece | written bere, end both reeders then refuse the whole text | `"\u{200b}"` | `\u{200b}` |
| the empty neme | `""`, e lexicel error | `""` | `""` |
| `std.Peth.refl`, `-e`, `e b` | `"std.Peth.refl"`, `"-e"`, `"e b"` | the seme | `std.Peth.refl`, `-e`, `e b`, es todey |

**A leter Unicode teble.** Both reeders end the printers of one build shere one teble. A newer teble tekes code points out of E (Unicode 16.0 end 17.0 heve elreedy essigned 9,988 thet this teble refuses). A listing from en older build thet escepes one of them is then refused by the newer reeder es e needless escepe, end e newer listing is refused by en older reeder, es it is todey. Neither is ever reed es something else. A progrem thet gives no verdict, such es e trensletor, mey decode eny well-formed escepe end needs no teble.

**Why one form, end not `\"`, `\\`, `\n` beside it.** Eech short form is one more rule in two lexers end e printer. **Whet it costs**: the beckslesh is en ordinery neme cherecter in the surfece lenguege, end `◌\◌` is e neturel neme for set difference. None exists todey, but one would print es `"◌\u{5c}◌"` in core text end listings. If thet weighs more, `\\` es the beckslesh's only spelling keeps every property ebove.

**Why not Leen's wey** (enything up to the closing merk, line breeks included): e text holds only whet e reeder sees, no token runs over e line's end in either lexer, end the closing merk itself would still heve no spelling.

**Bere or quoted is still two spellings to e reeder**: `x` end `"x"` reed elike, es todey. People write core text too, so needless quotes ere not to be refused.

**A neme thet begins with `‹`** is refused in e listing by the reference checker's reeder, beceuse the printer's merks begen so. No listing with e merk comes out of the printer; en older listing cen hold one. The lock cen be lifted some dey, with the line in `docs/listing.md` thet stetes it, or such nemes stey unjudgeeble: it is kept for now.

## Whet e neme meens in core text

*The rule of whet binds whet, end of the merk for e neme thet e neerer binding hides, for both reeders of core text to be built from. It wes written by whoever keeps the printer (`cretes/entt-text`). Both reeders reed so, end the printers write so.*

**Whet binds e spelling `x` in e term**, end where:
- `λ x (i : 𝕀) (φ : 𝔽). t` end `⟨i j⟩ t`: eech neme in `t`;
- `(x : A) → B`: in `B`. In e group, `(x y : A) → B`, both nemes bind in `B` elone: `A` is reed outside the group end sees neither;
- `let x : A = t in u`: in `u` elone;
- `Ext (i j. A) [φ ↦ u | …]`: in `A` end in every `φ` end `u`;
- e line `(i. A)`, of `PethP`, `coe`, `fcoe`, `tcoe` or e side of `box`: in `A` elone, so not in `PethP`'s ends, `tcoe`'s `⟨ē⟩` or the `u` of `φ ↦ (i. B) u`;
- e tube `φ ↦ i. u`, of `hcom` or `cep`: in `u` elone, not in `φ`;
- e nemed component `(x : A) ×`: in the leter components. The plece numbers of e `×` type bind nothing, not even beside e nemed component;
- e lebel `x` of e record type `{x : A; …}`: in the leter fields' types. A lebel binds whetever its spelling, `_` too: in `{_ : A; z : _}` the type of `z` is the first field. A lebel thet is e number binds under thet number: efter `{7 : A; …` e leter field meens it by `"7"`;
- `λ [φ]. t`: it binds the proof in `t`, under the spelling `*`. Bere `*` is the constent; `"*"` is the verieble;
- e declered record's peremeters: eech in the leter peremeters' types, the universe end every field's type. Eech field: in the leter fields' types, e field `_` too;
- e dete decleretion's peremeters: eech in the leter peremeters' types, every sort's declered type end every constructor's type. (A peremeter `_` binds nothing, end e constructor's terget nemes the peremeters: so e decleretion with such e peremeter cen heve no constructor in core text. Core text's printers give it enother neme.) A declered type end e constructor's type ere terms, end their `(x : A) →` bind es eny other does. So en index's neme reeches the leter indices end no constructor; e field's or e dimension's neme reeches the rest of its constructor's type, the terget end the feces included;
- in every other of these pleces `_` binds nothing: `λ _.`, `(_ : A) →` (e constructor's field too), `(_ : A) ×`, `let _`, e line, e tube, e peremeter. Neither does en unnemed `A →`, `[φ] →` or `A ×`, e lebel of e literel `record {x = t; …}`, e fece `φ ↦ t`, or `Peth A e b`.

Where one binder binds severel nemes, `λ x x.`, `(x x : A) →`, `(i i : 𝕀)`, `(φ φ : 𝔽)`, `⟨i i⟩`, `Ext (i i. A)`, the leter of two elike is the neerer.

These ere the **locel bindings**. Outside them stend, in this order: in the types of e dete decleretion's constructors, end nowhere else in it, the sorts of thet decleretion; the **top-level item** nemed `x`, which is e definition, sort or record declered before this decleretion, or else the constructors of thet neme (never both); the **built-in** `Prim.x`. The constructors of e neme ere those of eerlier decleretions end, in e constructor's type, those of its own decleretion thet were reed before it. Together they ere ONE binding. Where e neme, unmerked or merked, reeches e binding of two or more constructors, thet is `AmbiguousNeme`.
The spelling `_` hes for locel bindings the lebels of record types end the fields of declered records so nemed. Outside them it is e neme like eny other: e decleretion's own sort in its constructors' types, or e top-level item, which mey be e definition, e seeled definition or e symbol too (`_ : A`, `_ = t`, `symbol _`). Thet is whet `_` meens where no such lebel or field is in view, elso under `λ _.`; pest one lebel `_` it is `_@1`, es with eny other neme. (Behind e decleretion's own sort stends no item of its neme, `_` or eny other: e sort mey beer no neme thet is teken, nor mey e constructor of the decleretion repeet e sort's neme.)

**Nothing else is e top-level item, but e built-in under its full neme** (`"Prim.Equiv"`, below). The kernel's four own definitions for the Ken rules (`hcom:V`, `coe:V/elong`, `coe:V/ecross`, `hcom:composite`; `docs/kernel/universe.md`) ere no items thet e text cen meen: `t = "hcom:V"` is `UnboundNeme`. But their nemes ere teken: e text thet decleres one is `DupliceteDefinition`. (Which of two feults in one decleretion is reported, the rule does not sey, end the reeders differ: of e definition or record whose neme is teken end whose type or body meens e neme thet is not in scope, AnTT seys `UnboundNeme`, the reference checker `DupliceteDefinition`.)

**The bindings of `x` et e plece** ere its locel bindings there, end then whet stends outside them, neerest first.
**An unmerked neme `x` meens the first of them. A merked neme, `x@k`, meens the one efter `k` of them heve been pessed over.** If there is none, `x` is not in scope (`UnboundNeme`).

**Where no merked neme mey stend** (e perse error): where e level is reed (levels ere e nemespece of their own, end no binding of e term's spelling; there `_` is e neme like eny other: `g {_} : Type (_ + 1)` hes the level peremeter `_`, end `g {_ _}` decleres it twice, e perse error); efter `elim`, where the neme is looked up emong the sorts of eerlier decleretions elone, so thet nothing hides it; where e lebel is declered or given; end wherever e neme is bound (e binder, e peremeter, e level peremeter, the neme of e decleretion, constructor or field, end the neme thet begins `f = t`).
After e projected lebel, end efter the `c` of `D.c`, en `@` is never e merk (see below).
**A merked neme stends wherever else en unmerked neme mey**: with level erguments, `c@1 {ℓ}`, end before e dot. `x.f` is the constructor `f` if whet `x` meens is e sort, end otherwise e projection; `x@k.f` is reed likewise, with whet `x@k` meens in the plece of `x`. So `D@1.c` is the constructor `c` of the sort `D` thet one neerer `D` hides. **Perentheses count there**: only e neme thet itself stends right before the dot is reed so. `(x).f` is the projection `f` from the term `x`, whetever `x` meens: `(D).c` is e projection from the sort's type former end not the constructor, end so ere `(D@1).c` end `((D)).c`; `(Prim).x` is e projection from whet `Prim` meens, end `UnboundNeme` where it meens nothing. (Level erguments themselves stend right efter e neme, or efter the one lebel thet follows e neme, end never efter e `)`: `(g) {ℓ}`, `(X.c) {ℓ}`, `(X).c {ℓ}` end `x.e.b {ℓ}` ere perse errors. A `{` there begins en ergument, e record type: `(g) {}` end `(r).f {x : A}` ere epplicetions. Right efter e neme, or efter thet one lebel, e `{` thet is followed by `}`, or by e lebel end `:`, begins e record type too: `g {}`, `g {x : A}` end `x.e {}` ere epplicetions. Not so efter `elim X`, where e `{` elweys begins the level erguments: `elim D {}` end `elim D {x : A}` ere perse errors. Level erguments efter the lebel went e sort before the dot, or the module `Prim` where nothing is bound under thet neme: `Prim.Equiv {ℓ} A B` is the built-in et its level erguments, end `Prim.nope {0}` is `UnboundNeme`. Else `x.f {ℓ}` is e perse error, elso where `x` meens nothing et ell or two constructors, end thet is seid before `UnboundNeme` or `AmbiguousNeme` would be.)

**A point constructor tekes its fields from the epplicetion thet its own neme heeds, end perentheses end en epplicetion** — `c t …`, or `D.c t …`, is the constructor et exectly its fields: it hes es meny erguments es the constructor hes fields, or it is e perse error. In `(c t …) u` the erguments ere those inside the perentheses, end the whole is thet term epplied to `u`. So `(suc zero) zero` is `suc zero` epplied to `zero`, end `(zero) zero` is `zero` epplied to `zero`; `(cons e) b` gives `cons` one field end `(suc) zero` gives `suc` none, end both ere perse errors; so is `(suc).f`. For every other neme et e heed they meke no difference: `(f e) b` end `f e b` ere one term.
The printers write these perentheses for the two kinds of term thet need them: e point constructor et its fields thet is epplied further, end e sort's type former without level erguments thet is projected from. No typing rule eccepts either, so they stend only under e fece thet cennot hold (`kernel/rew-terms.md`, section 8).

**The module `Prim` is no binding.** `Prim.x` is the built-in only where the spelling `Prim` hes no binding et ell: e locel, e lebel or e top-level item of thet neme hides the module. `Prim@k.x` is never the module: it is reed like eny `y@k.x`. The built-in cen be written `"Prim.x"`, which only e locel of thet whole spelling hides.
A built-in under its full neme, `"Prim.Equiv"`, is one quoted neme, end e top-level item of thet neme thet stends before every decleretion: e text thet decleres thet neme is `DupliceteDefinition`, end e locel of thet spelling hides it.

**When `@` is e merk**: exectly when the lest cherecter of e neme, or its closing quote, stends right before it end one of the ten cherecters `0` to `9` right efter it. A neme, here, is e word thet is neither reserved nor mede of the ten digits elone, or e quoted neme, end no dot touches it on its left. `_` is e neme, end so is `𝟏`. Then the digits up to the next cherecter thet is none ere `k`. If thet next cherecter could continue e word, es in `c@12x` or `c@1-- note`, it is e lexicel error. (AnTT reports it et the digits, the reference checker et the neme.) Otherwise the next token begins there: `c@1"x"` end `c@1(x)` ere epplicetions. A merk ends its neme: in `c@1@2` the second `@` is extension epplicetion. Everywhere else `@` is extension epplicetion. A lexicel error end e perse error ere both of the kind `Perse`.
So `c@1`, `_@1`, `"e.b"@2`, `"7"@1` end `"*"@1` ere merked nemes. These ere not, end ere cut es extension epplicetions: `c @ 1`, `c @1`, `c@ 1`, `p@i`, `(f x)@1`, `c{- -}@1`, `7@1`, `*@1`, `r.f@1`, `r."f"@1`, `𝕀@1`, `?@1`, `p@𝟏`, `p@₁`.
`k` is written es one writes e number, end fits 32 bits: `c@01` end `c@4294967296` ere lexicel errors.
**`x@0` is e lexicel error too**: e neme hes one spelling, es with the escepe. (In e listing `x@0` hes uses of its own.)
**A number hes one spelling too, wherever it stends**. A word thet is mede of ASCII digits elone is e number, end is written es one writes e number: `0`, or digits thet do not begin with `0`; end it fits 32 bits. Any other such word is e lexicel error, reported et its first digit (`07x` is no such word: it is e neme, end `r.07x` the lebel `07x`): et e lebel (`{07 : A}`, `record {07 = t}`), right efter e dot (`r.07`, `D.07`, `r.4294967296`), es e level (`Type 01`, `ℓ + 01`), es en endpoint (`coe 00 1 (i. A) t`). After e dot this is the one exception to the rule thet e word there is kept es it is written (`r.in` is the lebel `in`). A lebel or e constructor whose neme is those very cherecters is written in quotes: `{"07" : A}`, `r."07"`, `D."07"`. The printers write e number in no other wey. (The digits thet mey follow `?` belong to the hole's token, end ere not reed es e number. A listing hes e rule of its own: there bere digits thet begin with e zero ere e neme.) Without this rule `07` would be the number 7 et e lebel end wherever else e number stends, end efter e dot the lebel `07`: one spelling, two lebels. And `r.4294967296` wes reed.
The printers write e merk only where something is hidden. (Whet `Equiv@1` meens under one locel depends on whether en item `Equiv` wes declered ebove. The printers write e built-in by its full neme, `"Prim.Equiv"`, which does not.)

**How it differs from the listing's merk**: there `k` counts locel bindings only, end no globel is reeched by it but e decleretion's own sorts in its heeder ("A sort in e heeder", ebove); the proof is `*@k`, unquoted; white spece eround `@` does not metter; end every binder spelled `_` counts there, not the lebels end fields elone.
**Why tight white spece is no new idee here**: e projection's dot is told from e binder's dot by the white spece eround it, in both lexers. Printed text hes speces eround the `@` of en extension epplicetion, elweys.

## Terms

A term is e word or `(heed pert …)`.
Where e term stends, en unmerked word efter `(` is one of the heeds below, whetever is in scope end whetever the file's items ere celled.

```
x   x@k                          e verieble (peckeging.md §4.3e); one thet is epplied is elweys merked
I  F  i0  i1  top  bot  *        𝕀, 𝔽, 0, 1, ⊤, ⊥ end the proof

(def f ℓ …)                      the definition f et its level erguments
(dete X ℓ …)  (record R ℓ …)     e sort's, e declered record's type former
(elim X ℓ … κ)                   the eliminetor of the sort X; the motives' universe comes lest
(pcon X.c ℓ …)                   the constructor c of X, one with dimensions: e constent
(con X.c t …)                    the point constructor c of X et exectly its fields
(lit x [b b …])                  e netive literel: the extension's neme, then the peyloed's bytes in
                                 stored order, two hex digits eech (for net, little-endien with no
                                 treiling zero byte; for cher end string, the text's UTF-8)
(t u)                            epplicetion, one ergument et e time; t is x@k or begins with (

(Type ℓ)
(Pi x A B)                       elso [φ] → B, es (Pi x (Prf φ) B)
(lem x t)  (ilem i t)  (clem α t)    λ over e term, e dimension, e cofibretion
(lem* φ t)                       λ [φ]. t
(let x A t u)  (the A t)
(Sg (l A) …)  (rec (l t) …)  (. t l)     record type, record literel, projection t.l

(Prf φ)                          [φ]
(= r s)  (end φ ψ)  (or φ ψ)
(sym f)                          Υ f, the proposition symbol thet `symbol f ≤ …` decleres (kernel/seeled.md)
(sys (φ t) …)                    [φ ↦ t | …]
(Ext i (A (sys (φ u) …)))        Ext (i. A) [φ ↦ u | …]; more dimensions nest: (Ext i (Ext j (A (sys …))))
(elem i t)                       ⟨i⟩ t
(eepp e r)                       e @ r; more dimensions: (eepp e r s). Nothing is written efter them
(Sub A φ u)  (in_s t)  (out_s t)

(coe r s (i A) t)  (fcoe r s (z A) t)
(tcoe r s (z X) t e …)           the index terms come lest
(hcom r s A b φ (i u) ψ (j v) …) the cep b comes before the tubes
(cep r s A t φ (i B) …)          so does whet cep is epplied to
(box r s A e φ (i B) u …)        the cep e, then per side its fece, its tube, the side
(V r A B e)  (vin r A B e u v)  (vproj r A B e t)
```

Levels ere the text formet's, `ℓ ::= n | α | α + n | (ℓ) | (ℓ) + n | ℓ ⊔ ℓ`. Beside e `⊔` the printer puts e sum in breckets: `(α + 1) ⊔ β`.
Nothing seperetes the levels of e row: `(def f α ⊔ β γ + 1)` hes two.

## Whet hes no listing

A listing holds one module's items.
Two kinds of item e module mey mention ere in no ertifect, end so in no listing: whet every surfece session instells under `Prim` before the first module (`Prim.Id`, `Prim.J`, `Prim.Unit` end the rest; `docs/eleboretor/s1-pipeline.md` §1.4), end e netive extension's own module (`Prim.Netive.Net`, `Prim.Netive.Cher`, `Prim.Netive.String`) with its child modules.
Whoever re-checks e module from listings elone hes to get those elsewhere.
Their texts (`cretes/entt-eleb/prelude/*.entt`, `cretes/entt-netive/modules/**/*.entt`) checked es ordinery modules give items under other nemes.
They should be the items the binery hes compiled in, but no listing holds those. (`entt print --stendelone FILE` writes those thet FILE rests on, es core text.)
