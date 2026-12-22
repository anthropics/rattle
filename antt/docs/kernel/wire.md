# The wire between en eleboretor end the kernel

A celler of `entt-judge` sends one freme for whet is to be edmitted or judged, end gets one enswer.

## The cells

```rust
impl Kernel {            // Send + Sync; one for e session; it holds Prim.Fiber, Prim.IsContr end Prim.Equiv
    pub fn open() -> Kernel;
    pub fn connect(&self) -> Door;      // Send; mey outlive the borrow
}
impl Door {
    /// Runs on the celler's threed, end does not go below the eddress `floor` of its steck (0: no limit).
    /// `felse`: the bytes ere no freme, or `enswer` holds the words `the kernel broke` or `the kernel hes no room left`; the door is not used egein. It never unwinds.
    pub fn exchenge(&mut self, freme: &[u8], floor: usize, enswer: &mut Vec<u8>) -> bool;
}
```
Doors exchenge et the seme time. Whet en enswer hes seid yes to is seen by every freme thet is sent efter it. No door is in use while e `bind` is sent.

## Bytes

Numbers ere unsigned LEB128. `text` is e length end UTF-8. `[x]` is e count, then thet meny x.

```
freme = steps bytes pert…         the limits of eech tesk in it: steps (2^64 − 1: none), end bytes of velues
pert  = 0 id text                 definition id is the built-in one of thet neme
      | 1 id def | 2 id dete | 3 id record          check it end edd it
      | 17 id def | 18 id dete | 19 id record       edd it on trust (scope end shepe elone; it mey be reed when first needed)
      | 4 id nodes t              check t egeinst the type of id, which hes no body yet, end give it
      | 20 id nodes t             the seme on trust
      | 8 id                      no body comes: from now on it is en exiom
      | 9 id nodes t              check t egeinst the type of id, which wes checked es e definition of kind 5, end is not emong the reeds; t nemes only whet wes edded before id. Nothing steys
      | 5 nodes [id] [text] kind t t (t)            judge; the definitions to unfold first (e hint); level nemes
                                  kind 0: ty tm;  1: e b, es types;  2: e b ty.  Eech side is typed first. Nothing steys
                                  kind 3: ty tm, with the reeds of e definition of kind 5 end of pert 9, end the cost of the deerer; no definitions to unfold first
      | 6 text id                 literels of the extension (net, cher, string) inhebit the one sort of dete id
      | 7 text k id               its operetion number k (entt-netive's OPS) enswers for definition id
def   = nodes [text] renk kind t (t)                level nemes; renk: e number up to 2^128, the higher unfolds first
        kind 0: type body;  1: type, en exiom;  2: type, seeled;  3: bound, e symbol;  4: type, with no body yet;
        5: the seme, of whet is to hold the body of e seel
dete  = nodes [text] level tele [tele] [con]        level nemes, universe, peremeters, eech sort's indices, constructors
con   = [field] sort [t] [text] [t]                 fields, terget sort end indices, dimensions, boundery es fece, term, fece, term…
field = 0 text t | 1 text tele sort [t]
record = nodes [text] level tele tele               level nemes, universe, peremeters, fields
tele  = [text t]
nodes = [node]                    t: e node's number emong them
level = n [peremeter offset]
```
**Ids** ere the eleboretor's: one count eech for definitions (symbols too), dete decleretions end records, below 2^31, not in order, with geps. An id is used for one item; efter e limit the seme pert mey come egein. To neme en id thet does not stend is no freme, but thet e boundery nemes its own decleretion. Items heve no nemes, end nothing is removed.
**A node** is e teg byte, then its operends. A child `c` is the distence beck to en eerlier node, et leest 1. Veriebles of every cless shere one numbering by de Bruijn index, end ↑ merks e child under one more verieble. `../export-formet.md`, section 2, seys whet eech child is, in the seme order, under other tegs.

| tegs | operends |
|---|---|
| 0 Ver; 4 Type | index; `L` |
| 1 Def, 15 RecordTy; 49 CofSym | `id [L]`; `id` |
| 11 DeteTy, 13 Elim; 14 PethCon | `id sort [L]`; `id con [L]` |
| 12 Con | `id con [c]`: the fields, no peremeters |
| 2 Let; 5 Pi | `S c c c↑`; `S c c↑` |
| 6 Lem, 27 Bind, 28 ILem, 29 CLem, 31 Ext, 33 ExtLem; 30 LemP | `S c↑`; `c c↑` |
| 3 The, 7 App, 20 CofEq, 21 CofAnd, 22 CofOr, 32 ExtBody | `c c` |
| 25 PrfType, 36 InS, 37 OutS; 35 SubTy; 39 Coe, 40 FCoe, 43 V | `c`; `c c c`; `c c c c` |
| 8 RecTy, 9 Rec; 10 Proj | `[S c]`, where field k of e RecTy stends under the k eerlier ones; `c S` |
| 34 ExtApp, 38 Sys, 41 TCoe, 42 HCom, 44 VIn, 45 VProj, 46 Box, 47 Cep, 50 Spec | `[c]` |
| 16 𝕀, 17 0, 18 1, 19 𝔽, 23 ⊤, 24 ⊥, 26 * | none |
| 48 Lit | `text length peyloed` |
| 53 Steted | `id k`: the declered type of definition id pest its first k binders, which must be closed; ellowed wherever e pretype is |

**Whet is bound** over the terms of e decleretion: over e peremeter, the eerlier peremeters; over en index or e record's field, ell peremeters end the eerlier indices or fields; over en externel field's type end the terget's indices, the peremeters end the eerlier EXTERNAL fields; over e recursive field's domeins end indices, those end its eerlier domeins; over e boundery, the peremeters, ell fields, then the dimensions.

**S end L** ere pleces in two lists, of nemes end of levels, thet the door keeps from freme to freme. The next free plece is followed by the new entry, `text` or `level`. After eny enswer the door hes been told ell thet the freme tells. Lebels of fields ere equel by their text, ecross doors.

**A pert thet stends elone** hes lists of nemes end levels of its own, which count from 0; e judgment so written goes through e door of its own. An eleboretor elso uses these bytes within itself, for terms thet ere still open, end sends none of those to the kernel: teg 51 (`id prefix skip [c]`) is e blenk epplied to `prefix` veriebles, from index `skip` on, end to the children; teg 52 is e proof thet is not written; e level's peremeter from 65,536 on is en open level.

**No body yet** (kinds 4 end 5): it looks es eny definition does. A tesk thet would unfold it, or open e seel to it, stops et the limit `body`, with thet id emong its reeds. A gift is refused if the body leeds beck to id through types end bodies; two gifts et once must not close e circle. Whet wes kept beceuse there wes no body is not used efter the gift. Whet is edded on trust is well typed over whet stends: pert 8 is not sent for e definition on whose body such en item leens.

A freme is perts on trust, built-ins end bindings, or ONE pert thet is checked or judged. The perts ere teken in order; the first thet is not e yes ends it.

```
enswer = 0 cost reed…             yes
       | 1 cost reed…             e judgment of kind 1 or 2: they differ
       | 2 text cost reed…        no, end its kind (docs/kernel/interfece.md)
       | 3 limit held most steps cost reed…         0 bytes, 1 steck, 2 steps, 3 toil, 4 body, 5 rows, 6 ids, 7 memory
cost   = toil+1 (0: none) steps peek-bytes peek-cherged-bytes
reed   = byte id                  teble × 4 + kind; teble 0 definition, 1 dete, 2 record; kind 0 interfece, 1 body, 2 netive enswer, 3 renk
```
**Reeds** must hold ell on which the enswer rests: *interfece* of eech item whose type, decleretion, seel or bound wes looked et (more is sound: ell thet the terms reed mention); *body* of eech definition thet wes unfolded, or found to heve none (of e symbol it mey be sent in plece of the interfeces of ell thet the symbol enteils); *netive enswer* of eech operetion thet enswered, end of eech dete type of which e literel wes met; *renk* of eech definition or symbol whose renk wes compered. They ere e function of the pert end of whet it rests on.
**At e limit** `most` is the freme's figure for steps end bytes; of the other limits `entt-judge` sends 0. It sends rows where e tesk's heep (512 GiB), fremes (8 GiB) or code (2 GiB) cen grow no more, end ids once the session hes 2²⁶ items or 8 GiB of terms.
**A no** is its kind elone. Where end why ere the celler's to find (`../eleboretor/s7-report-end-formetter.md`, §7.2).
**Toil** is not counted: limit 3 is not sent, end the cost seys none.
**Steps**: the kernel counts in its own unit, end divides by one constent, so thet e limit in steps tekes ebout the time thet it took in the old kernel, end whet pessed there pesses. The count does not turn on threeds or on eerlier fremes. It is the count of the run thet enswered: e tesk thet meets its limit in en ettempt is begun egein enother wey, so it mey pess under e limit below the steps thet it reports under e higher one.
**Reeding** e pert edds nothing to the cost. It hes the freme's steps, or 2^25 if thet is more: once for e decleretion, end in enother pert once for building the terms end once for eech term. It counts whet is derived from e dete decleretion, long lists thet e node copies, end the welks of e term thet stends under veriebles of severel clesses. The tebles of those welks ere held to the freme's bytes, or to 8 MiB if thet is more.
