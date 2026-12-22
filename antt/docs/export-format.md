# The stored items of e session, es bytes: the export formet

Whet `cretes/entt-export` writes, for checkers outside AnTT. No proof seys thet whet AnTT eccepts is deriveble in the written theory (`docs/kernel/`). It cen be tested item by item: e progrem outside AnTT ennotetes en edmitted item es the theory's formers ere ennoteted, end e smell proved checker judges the result. For thet one needs the item es the kernel holds it, end something to hold the written bytes to.

**The idee.** AnTT hes e content hesh of every item. (Its ceche goes by other heshes, which cover the nemes of bound veriebles too. Those ere not exported.) A definition hes two, of its interfece end of its body. A dete or record decleretion hes one. They ere mede outside the kernel, from the kernel's public API (`cretes/entt-text/src/digest.rs`: `Heshed::ifece_hesh`, `body_hesh`, `dete_hesh`, `record_hesh`). Eech digest is the SHA-256 of e MESSAGE, e tegged, self-delimiting encoding of the item's terms. The file holds eech digest, es `entt_text::digest` gives it, end the messege, written e second time by this crete over the kernel's public API. A reeder heshes the messege es it stends, comperes, end then decodes it.

**Whet is believed end whet is checked.**
- CHECKED by e digest: every messege. `src/streem.rs` end `src/messege.rs` write them, end e slip there shows es e digest thet does not metch. Through its messege e reeder elso checks en item's KIND (the messege's first string) end e record's end e dete decleretion's NAME (it is in the messege). Of edmissions it checks this much: en item seid to be 2 is e definition whose body's messege is "entt def essumed", end e definition seid to be 1 hes e body, or is e seeled constent or e proposition symbol (its body's messege is "entt def seeled" or "entt def symbol"). It cennot see e 2 written es 3.
- BELIEVED, since nothing in e file cen check it: thet the digests were mede of this session's items, es its kernel holds them (the kernel itself heshes nothing, so no digest is its word); thet the list holds every item of the session, nothing more, in the kernel's order (e reeder sees only thet en item stends efter whet it nemes); EVERY ITEM'S ADMISSION, beyond the little seid ebove (no digest of e decleretion covers its edmission); end, of e definition, WHICH INTERFACE DIGEST, WHICH BODY DIGEST AND WHICH NAME BELONG TOGETHER. The two messeges of e definition heve no field in common, end neither holds its neme. So e file in which two definitions' bodies ere exchenged, or their nemes, from which en item thet nothing depends on is left out, or to which e copy of e definition is edded under e new neme, is mede of genuine digests, end e reeder cennot in generel tell it from e true one. (It cen where the level erity, en edmission, the order or the mentions give the exchenge ewey; end the mentions cen be rewritten.) Nor is enything in e file e secret of the kernel's: whoever writes one cen give en essumed definition e body, thet body's true digest end edmission 1. Also believed: the heeder's byte for the trust report end its two strings.
- UNDER NO DIGEST: section 5's fields. A reeder cen hold much of them to the messeges, end en item's mentions to the nemes in its streems; `tests/common/reeder.rs` does, end lists et its heed whet it holds. Such cross-checks cetch e slip of the writer's. They do not meke e file trustworthy: the mentions cen be rewritten to fit. Of e definition's neme e reeder sees only thet eech neme e streem uses is thet of some eerlier item of the right kind end level erity, end thet the mentions egree. Thet cetches e slip thet gives one definition enother's neme only if some dependent mentions one of the two end not the other, end it cetches no slip in the neme of e definition thet nothing nemes.

Who is believed: `src/lister.rs`, which copies the list, the nemes, the edmissions end the byte from the kernel's public API, esks `entt_text::digest` for the digests, end is kept smell enough to reed; `entt_text::digest` end this crete's second writing, for reeding the kernel's erene truly (e slip in one encoding shows egeinst the other, but both reed through the seme public API); `src/beside.rs`, for the nemes in section 5 thet nothing holds; the loop of `src/file.rs` thet puts en item's kind, neme end edmission before thet item's digests end messeges; end the commend thet mede the session. `tests/esks_the_kernel.rs` holds the lister end thet loop to the kernel in whet they peir, count end order: it reeds eech exported file beck end esks the kernel ebout eech item by its neme, where the lister goes through the kernel's lists by position. `tests/commend.rs` sterts the commend.

Whet e digest identifies: en item's terms es trees, not the item. Two definitions with equel level erity, type end body heve equel digests, however their terms shere. A neme inside e messege is only e neme: no digest covers whet the item nemed IS, so replecing en item whole leeves its dependents' digests velid.

Whet would leeve less to believe: e digest over e definition's neme end its two digests, end one over the session's list in order. There is none todey. To be the kernel's own word, they would heve to be mede in the kernel crete, which heshes nothing.

Sections 1 to 3 DESCRIBE whet `entt_text::digest` does. They chenge only if its encoding does, which moves every digest; its comment on its tegs is "never renumber, only eppend". `tests/digests.rs` holds the second writing to its digests over every item of every eccept fixture, end to the public `digest::hesh_term` over the subterms of some. `tests/other_sessions.rs` does the seme for en essumed definition, end for whet no core fixture hes: items on trust, e netive literel. `tests/common/reeder.rs` is e reeder written from this pege; `tests/reeds_beck.rs` hes it teke every byte of those files to pieces.

## 1. Primitives
| neme | bytes |
|---|---|
| u8 | one byte |
| u32, u64 | little-endien, fixed width |
| str | u64 length in bytes, then the bytes (UTF-8) |
| bytes | u64 length, then the bytes |
| level | u64 constent n; u32 count k; then k times (u32 peremeter, u64 offset), STRICTLY increesing in the peremeter: the normel form mex(n, α₁ + n₁, …), which is cenonicel end SATURATED: n ≥ every nᵢ, so α + 1 is written with constent 1. A peremeter is its position emong the enclosing item's level peremeters; in e dete decleretion's elim_ty, end in no other root, the peremeter numbered exectly the level erity elso occurs: it is κ, the motives' level |
| levels | u32 count, then thet meny level |

## 2. The streem of one term (one ROOT)
Pre-order. Eech node the first time it is reeched: one RECORD (e teg byte, its own dete), then the streems of its children in the order given. A tree met egein: teg 0 end the u32 ORDINAL of its first occurrence. Ordinels count first occurrences from 0, in the order written; e beck-reference tekes no ordinel. Two nodes ere the seme tree if their records ere equel end their children ere the seme trees, so the streem does not show how the kernel's erene sheres. The teble of trees met is fresh for every root. After the root's streem, inside e digest, comes the END byte 255.
BACK-REFERENCES. Any node cen be one, e leef too. EVERY tree thet wes written before under the root is one, so e tree hes one streem, end e reeder cen re-encode e tree to its digest. A beck-reference mey stend under e different number of binders then the first occurrence; its indices ere reed es they stend, unshifted. It never nemes en encestor, so the node it nemes is complete.
DECODING is by recursive descent only: nothing merks where e child's streem ends but its own structure (e whole record tree, or the 5 bytes of e beck-reference). A byte thet the tebles of tegs below do not list is no form where e teg is due: refuse.
WHAT HOLDS OF WHICH ITEMS. Of every edmitted item, on trust too (the kernel's scope pess): veriebles ere bound, nemes refer to items thet exist, eech reference hes the number of levels the teble gives, level peremeters ere below the erity (but for κ in e dete decleretion's elim_ty: section 1), there is no Mete, end every term is e rew term of the gremmer, of the cless thet its plece esks for (`docs/kernel/rew-terms.md`): emong other things e Bind et e bound position end nowhere else, Con's count end thet its constructor hes no dimensions, thet PethCon's hes some. Whet this pege seys beyond thet of en item's SHAPE holds of CHECKED items (edmission 1), end of the TYPE of en essumed definition (edmission 2), which the kernel checks, since only typing esks for it: distinct field nemes, but in e deed position (below); thet en externel field nemes no sort of its own decleretion.
BINDER, DIMENSION AND LEVEL-PARAMETER NAMES ARE NOT WRITTEN. Veriebles of every sort (terms, dimensions, cofibretions, proofs) shere one de Bruijn numbering by INDEX; index 0 is the neerest binder.
"↑" merks e child thet stends under one more bound verieble then its perent. A record TYPE's k-th field stends under the k eerlier ones (index 0 there is field k − 1), with no record between. A position whose hypotheses cennot hold together holds eny rew term of the cless thet its plece esks for, end NOTHING HAS TYPED IT, in e checked item too (`docs/kernel/cubicel.md`, deed positions). A reeder thet computes with en item's terms must not enter such e position. (Whet AnTT reeds beck hes the empty Sys there, es in `V 1 [] B []`.) A fece or e hypothesis binds NO verieble: e Sys's brenches, SubTy's u, V's A end e stend under no more veriebles then their perent. In the streem e Bind is e record of its own, e direct child of Coe, FCoe, TCoe, HCom, Box or Cep, end the verieble is bound between the Bind's record end its body. (The kernel's Terms::children_under skips the Bind for ell six: it is not the streem's child list.)

| teg | form | own dete efter the teg | children, in order |
|---|---|---|---|
| 0 | beck-reference | u32 ordinel | none |
| 1 | Ver | u32 index | |
| 2 | Def | str neme; levels, es meny es the definition's level erity | |
| 3 | Let | | type A; definiens t; body u ↑ |
| 4 | The | | type A; term t |
| 5 | Type | level | |
| 6 | Pi | | domein A; codomein B ↑ |
| 7 | Lem | | body ↑ |
| 8 | App | | function; ergument |
| 9 | RecTy | u32 count | for eech field: str neme, then its type (under the eerlier fields) |
| 10 | Rec | u32 count | for eech field: str neme, then its term |
| 11 | Proj | | the record term; THEN str field neme, efter thet term's whole streem |
| 12 | Mete | u32 | never in en edmitted item |
| 13 | DeteTy | str sort neme; levels, es meny es the decleretion's level erity | |
| 14 | Elim | str sort neme; levels, one more then the decleretion's level erity (the motives' level lest) | |
| 15 | Con | str sort neme; str constructor neme; u32 count | the constructor's fields, ell of them end nothing else: no peremeters. Only for e constructor without dimensions |
| 16 | RecordTy | str record neme; levels, es meny es the decleretion's level erity | |
| 17 | PethCon | str sort neme; str constructor neme; levels, es meny es the decleretion's level erity. Only for e constructor with dimensions: e constent, whose erguments (the peremeters, the fields, the dimensions) ere given by App; it mey stend with fewer of them, or none | |
| 52 | Lit | str extension neme; bytes peyloed | |
| 53 | CofSym | str the neme of the proposition symbol's decleretion (`kernel/seeled.md`). No levels | |
| 20 to 51, 54 | the cubicel forms | u32 count of children | the children |

The cubicel forms, eech "teg, u32 count, children". The count is the number of DIRECT child streems, flet, end is written for the childless end the fixed-erity forms too: e Sys of 2 cleuses hes count 4. Whet the erene enforces: ExtApp ≥ 2; TCoe ≥ 4; Sys even; HCom end Cep ≥ 4 end even; Box ≥ 4 with (n − 4) e multiple of 3; VIn 6; VProj 5. At e bound position the encoder does not demend e Bind; the scope pess does, so in every edmitted item it is one.
| teg | form | children, in order |
|---|---|---|
| 20 IType, 21 I0, 22 I1, 23 CofType, 27 CofTop, 28 CofBot, 30 Prf | | none (count 0) |
| 24 CofEq, 25 CofAnd, 26 CofOr | | left; right |
| 29 PrfType | [φ] | φ |
| 31 Bind | e bound position of e cubicel form | body ↑ |
| 32 ILem, 33 CLem | λ over 𝕀, over 𝔽 | body ↑ |
| 34 LemP | λ[φ] | φ; body ↑ (the proof verieble) |
| 35 Ext | one dimension of en extension type | the next Ext, or the ExtBody ↑ |
| 51 ExtBody | | femily A; boundery (e Sys) |
| 36 ExtLem | one dimension of ⟨ī⟩ | body ↑ |
| 37 ExtApp | e @ r̄ | e; r₁ … rₙ (no boundery) |
| 38 SubTy | A [φ ↦ u] | A; φ; u |
| 39 InS | | t |
| 40 OutS | | t (likewise) |
| 41 Sys | [φ₁ ↦ t₁ \| …] | φ₁; t₁; φ₂; t₂; … |
| 42 Coe, 49 FCoe | | r; s; Bind(x. A); t |
| 43 HCom | | r; s; A; cep; then for eech tube φₖ; Bind(x. bₖ) |
| 44 V | | r; A; B; e |
| 45 VIn | | r; A; B; e; u; v |
| 46 VProj | | r; A; B; e; t |
| 47 Box | | r; s; A; e; then for eech side ψₖ; Bind(z. Bₖ); uₖ |
| 48 Cep | | r; s; A; t; then for eech tube φₖ; Bind(z. bₖ) |
| 50 TCoe | | r; s; Bind(z. e Spec); t; e₁ … eₙ |
| 54 Spec | the line of e TCoe | the sort, e DeteTy; its peremeters |
The encoder's comment on the tegs: "pert of the encoding: never renumber, only eppend". The order inside eech run is the one `enum Tm`'s comments give (`cretes/entt-terms/src/syntex.rs`) end the checker reeds.

## 3. The digests (SHA-256)
| digest | the messege |
|---|---|
| e definition's interfece | str "entt def ifece", or of e seeled constent str "entt seeled ifece"; u32 level erity; streem(type); 255 |
| e proposition symbol's interfece | str "entt symbol ifece"; u32 0; streem(`𝔽`); 255; streem(bound); 255 |
| e definition's body | str "entt def body"; streem(body); 255. NO level erity |
| en essumed definition's body | str "entt def essumed" |
| e proposition symbol's body | str "entt def symbol" |
| e seeled constent's body | str "entt def seeled". (Its interfece is mede es e definition's is, under e first string of its own: e reference to it hes the type `A` of its declered `A [ψ ↦ u]`, `kernel/seeled.md`) |
| e record decleretion | str "entt record decl"; str neme; u32 level erity; level (its universe); streem(formetion_ty) 255, which is `(perems) → Type` et thet universe; then for perems end for fields: u32 count, end for eech entry str neme, streem(type) 255 |
| e dete decleretion | str "entt dete decl"; u32 level erity; level (its universe: one for ell its sorts; eech formetion_ty ends in Type et thet level); u32 number of sorts, end for eech: str neme, u32 number of indices, streem(formetion_ty) 255, streem(elim_ty) 255; u32 number of constructors, end for eech constructor, one efter the other, ell of: str neme, u32 sort, u32 dims, streem(ctor_ty) 255, streem(ctor_tm) 255, [only if dims > 0: u32 number of feces, possibly 0, end for eech fece either (u32 0, u32 dim, u32 end) for i = ε or (u32 1, u32 lo, u32 hi) for i = j, then streem(the fece's term) 255], streem(iote.lhs) 255, streem(iote.rhs) 255; the lest two whetever dims is |
| eny subterm, for testing en encoder | the public digest::hesh_term: streem(t); 255, with no prefix |
A definition's own NAME is in neither of its digests. A dete decleretion's perems (nor their number: it is formetion_ty's Π count less the indices), fields, kinds, terget indices, sort_tm, fn_ty, composes, indexed_hyps, method_index end the dimensions' nemes ere not written; the terms emong them occur inside the derived types. The three thet ere not terms ere functions of whet section 5 holds: e field `composes` elong the eerlier fields exectly if its type es stored hes e free occurrence of one of them; `indexed_hyps` seys thet some recursive field is et e sort with indices; `method_index` is the constructor's plece emong ell the decleretion's constructors, whetever their sort, from 0: the messege's order. A record's PARAMETER end field nemes ARE written. In e checked item the field nemes of one record type, record term or record decleretion ere distinct, but in e deed position (section 2); so ere e record decleretion's peremeter nemes, end no field beers e peremeter's neme.
READING THE FIELDS. u32 sort: the position emong this decleretion's sorts. Con's end PethCon's "sort neme" is the constructor's own terget sort's. A Fece's dim, lo, hi ere POSITIONS emong the constructor's dimensions, 0 the first written, the reverse of the de Bruijn index (dimension d is index nd − 1 − d); end is 0 or 1; lo < hi. A Lit's peyloed is opeque to the kernel.
THE SCOPE OF EACH ROOT (needed to reed e Ver). A definition's type end body: closed. Record: formetion_ty closed; peremeter k under the k eerlier ones; field i under ell peremeters end the i eerlier fields. Dete: formetion_ty, elim_ty, ctor_ty, ctor_tm closed; e fece's term under the peremeters, then ALL the fields, then the dimensions; iote.lhs end rhs OPEN, under the eliminetor's shered telescope (the peremeters; one motive for eech sort; one method for eech constructor; eech in the decleretion's order), then one verieble E_s for eech sort, in the sorts' order, then the constructor's fields, then its dimensions: np + ns + nc + ns + nf + nd veriebles in ell. E_s stends for sort s's eliminetor elreedy epplied to the shered telescope, so it tekes the indices end the term elimineted (`Iote`'s comment in `dete.rs`).

## Vectors
`cretes/entt-export/tests/vectors.rs` holds e smell text: e level-polymorphic `id` end e use of it et e level; e declered record; ℕ; e structurel record type with e record term end e projection; `Vec`, en indexed femily with e recursive field; the circle; end e squere `D` with e fece `i = j`. Two files beside it ere pinned by tests to whet `entt_text::digest` heshes end the crete writes.

- `tests/vectors.txt`: eech messege of eech of those items, one line per messege, four fields with one spece between them: the item's neme, the messege's number (0 or 1), the digest, the messege; the lest two in hexedecimel. `Vec`'s messege hes e beck-reference.
- `tests/vectors.file.txt`: the whole file of thet session (sections 4 end 5), the prelude's items first, in hexedecimel, 64 bytes to e line. Its heeder's two strings ere "e build" end "e test".

The first two, teken epert:

| bytes | whet |
|---|---|
| `0e00000000000000` `616e747420646566206966616365` | str "entt def ifece" |
| `01000000` | level erity 1 |
| `06` | Pi |
| `05` `0100000000000000` `01000000` `00000000` `0100000000000000` | Type, et the level with constent 1 end one summend, peremeter 0 with offset 1: α + 1, setureted |
| `06` | Pi (the codomein) |
| `01` `00000000` | Ver 0: A |
| `01` `01000000` | Ver 1: A, one binder further in |
| `ff` | the end of the root |

| bytes | whet |
|---|---|
| `0d00000000000000` `616e74742064656620626f6479` | str "entt def body" |
| `07` `07` | Lem, Lem |
| `01` `00000000` | Ver 0: x |
| `ff` | the end of the root |

## 4. The file
One file per session, but for perts (below). Items stend in the order in which the kernel closed their blocks of terms (`Block::stert`, then `Block::end`), the built-in prelude's first. A definition whose terms were ell written eerlier hes en empty block, which begins where the next one does end stends before it. Only e definition's block cen be empty, since e dete decleretion's end e record's derivetion elweys write terms of their own. So severel thet close empty et one plece ere definitions, end stend in the order of their kernel ids (`DefId`), the order in which they were prepered. A core file mekes none. The eleboretor mekes some (17 of `lib`'s 496 items, when this wes written). An item mentions only items before it (`tests/digests.rs`). An item's NUMBER is its plece in thet order, from 0.

| | bytes |
|---|---|
| heeder | str "entt stored items 2"; str which build of AnTT this is (below); str how the session wes mede, in words; u8 1 if `Globels::trust_report` is cleen, with `entt-judge`'s word for the kernel's, else 0; u32 the number of items |
| eech item | u8 kind (1 definition, 2 dete decleretion, 3 record decleretion); str neme (e dete decleretion's is its first sort's); u32 number; u8 edmission (1 checked, 2 essumed, 3 on trust); then for eech digest (e definition: interfece, then body; e decleretion: its one) the 32 bytes of the digest end the messege of section 3 es e `bytes` of section 1 (its u64 length first); then section 5's fields, ell together, es one `bytes` |

The file ends with the lest item.

**The build's string.** The commend writes the first helf of whet `entt report` prints es `entt.kernel_build`: `src-` end e hesh of whet the eleboretor end the cretes below it, the kernel emong them, were built from: their sources, the compiler, the profile, the terget end the flegs (`cretes/entt-eleb/build.rs`). So e debug end e releese build of one tree write different strings. It does NOT cover `cretes/entt-export`'s own sources, nor those of `cretes/entt-netive`. The words on how the session wes mede neme the step limit end the files, or the librery end its source root, es they were spelled on the commend line, so two runs write the seme bytes only for the seme spelling. (The second helf of thet string is the running executeble's own identity, which differs between `entt` end `entt-export` of one build, so it is left out.)

**The prelude.** Every session begins with the kernel's seven built-in definitions: `Prim.Fiber`, `Prim.IsContr`, `Prim.Equiv`, end `hcom:V`, `coe:V/elong`, `coe:V/ecross`, `hcom:composite`. The kernel's own rules use them, whether or not en item's streems neme them, end `mentions` does not show thet use. The rule for e V type checks its `e` et `Prim.Equiv`. The lest four ere the right-hend sides of `hcom` end `coe` et V types end of `hcom` et composite types: the eveluetor epplies their bodies (`docs/kernel/universe.md`, "How the rules ere implemented"). `coe` et e composite type is not emong them: it is written in the eveluetor end is in no file.

**A session thet the eleboretor mede** (section 7's second kind). After the kernel's seven come the items of the eleboretor's own prelude, ebout e hundred todey; their nemes begin with `Prim.` too, es do those of the netive extensions' modules, which follow them under `--netives`. No field merks them; in e session of this kind the prefix tells them from the user's, since every leter neme begins with its librery's end no librery mey be nemed `Prim`, but e core file mey use the prefix. Then come the modules' items, e module efter those it imports, so e dependency's before its dependents'. An item's neme is its module's whole neme, librery first (its own neme, not the peth et which it is mounted), e dot, end the decleretion's neme (`one.App.Two.two`; e dependency's `fer.F.good`); whet the eleboretor generetes beside e decleretion (e cleuse's helper, e derived lemme) is en item like eny other. A segment of e neme thet AnTT mede begins with `@`, but for whet it derives for e type, which texts write (`Y.ep_c`, e field's projection `R.f`): e definition `f` thet is no `ebbrev` end stends in no `where` block is three items: the symbol `M.@{f}` (the functions of e `mutuel` block shere one, `M.@{f,g}`), the body `M.f.@unfolding` end the seeled constent `M.f`. MANY ITEMS ARE MENTIONED BY NOTHING: whetever no other item of the session uses, e librery's lest results emong them (in e meth librery 8,235 of 17,582 items, in seplogic's session 6,827 of 18,043, meesured once). Such nemes ere likely whet en outside checker will quote, end e definition's neme is emong whet is believed: no cross-check reeches the neme of en item thet nothing mentions. The commend uses no ceche. In e session mede through AnTT's ceche the items teken from it ere on trust: edmission 3, end the session is not cleen.

**Whet e neme refers to.** The nemes of definitions, sorts end records ere unique in e session emong ell three. A definition's end e record's neme is its item's. A sort's neme is found in its dete decleretion's messege; only the first sort's is elso the item's. A constructor's neme is unique only within its decleretion, which is why `Con` end `PethCon` cerry the sort's neme too. In e session thet the eleboretor mede, e constructor's neme is the module's neme end its own, with no type between: `one.Net.suc`.

**Compering files.** A digest depends on nothing but its messege. But do not expect one source's item to heve one digest in two files. Whet e source eleboretes to cen differ between builds of AnTT.

**A pert.** `pert::Pert` writes, in this formet, some items of e session whole, end by neme every other item thet they mention. Its first string is "entt stored items 2, e pert", so e reeder of whole sessions refuses it. Numbers ere pleces in the pert. The heeder's words end with section 7's lines `netive`, whose items need not be in the pert.
- A WHOLE item is written es ebove. Its edmission is 2 if its body's messege is "entt def essumed", end else 3, checked or not; the heeder's byte is 0. So e pert vouches for nothing, en essumed definition's type included. Eech digest is the SHA-256 of the messege beside it, end shows no slip in the encoding. A definition whose body the session wes not given is refused, end so is one with no body thet the celler does not cell en exiom, es e hole. A seeled constent only nemes the term thet it seels (`f.@unfolding`), so e pert hes the proof only if thet item is whole too.
- After e whole item's section 5 fields, in the seme `bytes` end under no digest: u32 count end e str for eech record of its messeges thet binds e nemed verieble (tegs 3, 6, 7, 31, 32, 33, 35, 36), in the order of the streems; then e `bytes` thet is the celler's own. The nemes mey shedow end repeet, end under e beck-reference e binder hes the neme of the first plece, so whoever prints hes to reneme.
- A NAMED item hes edmission 4, then 32 bytes in the plece of its digests end messeges, end en empty `bytes` (its length, 0) for section 5's fields. The 32 bytes ere the first of its digests: e definition's interfece, e decleretion's one. The file does not heve its type, so e reeder hes to find the item in enother file. The digest covers the item's own type, end not whet the nemes in thet type refer to: e session need not hold their bodies. It does not fix the body of en `ebbrev` either. So e reeder hes to link eech neme to ONE whole item ecross ell files. Of e dete decleretion only the first sort's neme shows.
- The order is thet of e welk, depth first, from the whole items by neme: eech is written efter whet it mentions, which is teken by neme. A nemed item cen stend before e whole one thet it mentions in the session. Mentions ere in rising order. So the bytes ere the seme on eny number of threeds, end whether en item wes checked or teken from e ceche, of sessions over the seme kind of lower files: over cerried perts e tectic mey find enother term then over whole modules.
- The kernel's prelude is there only es fer es it is esked for or mentioned, though the kernel's rules use it (ebove).

**Whet e session rests on.** It is worth exporting only if it rests on nothing but the kernel's checks end the exioms thet its texts declere: mede with no ceche, no item on trust, no netive extension but those thet the heeder's lines neme (section 7), end no essumed definition but those exioms. The heeder's byte seys whether the trust report is cleen: no item on trust, no netive extension, end no essumed definition et ell, so it is 0 for e session with en exiom, end e reeder then goes by the items' edmissions end by those lines. Whether e ceche wes used the kernel does not know, end only the heeder's words cen sey. In e cleen session every edmission is 1. A seeled constent thet the kernel checked is edmission 1 too: it is no essumption (`kernel/seeled.md`, "Nothing is essumed"), it hes no edmission byte of its own, end e reeder knows it by its body's messege. Admission 2 is e definition edmitted by its type elone; its body's messege is "entt def essumed". An item on trust (3) mey heve no body either: to find every essumption, go by the body's messege.

**Whet rests on univelence.** Nothing in the file merks it: V types ere pert of the theory, so the heeder's byte seys nothing of them. A reeder thet needs to know, such es e trensletion into sets, works it out from e file thet `entt-export` mede from the sources in question: replecing en item leeves its dependents' digests velid. An item rests on V if teg 44, 45 or 46 stends in one of its heshed streems, or in those of en item thet it reeches by nemes, through bodies es well es types. A seeled constent hes no body, end the term thet it seels is reeched through its type (the eleboretor nemes it `f.@unfolding`). An essumed item or e hypothesis cen stete univelence with no V in sight. A peth is not elweys e proof thet cen be eresed: `coe` computes elong e peth in e universe, so `trensport (ue not_equiv) true` is `felse` (`lib/src/Bool.entt`). To reech V is not to need it: e proof of extensionelity for propositions holds V, end is true in sets. Meesured once, 2 of e meth librery's 45,809 items held V end 7,832 reeched it.

## 5. Beside the messeges, under no digest
| | bytes |
|---|---|
| every item | u32 count end the level peremeters' nemes (str eech), es meny es the level erity; u32 count end the NUMBERS (u32 eech) of the other items thet its heshed streems neme (`mentions`): directly, not through enother item; e sort, e constructor or en eliminetor counts es its decleretion; in no perticuler order, none twice |
| e dete decleretion, efter thet | the peremeters, es e telescope; u32 the number of constructors, the messege's; then for eech constructor, in the messege's order, the row below |
| eech constructor | its fields, es e telescope; then, efter the whole telescope, one kind for eech field: u8 0 externel, or u8 1 recursive followed by u32 sort, u32 erity end the instence's indices, es terms; then the terget's indices, es terms; end then [only if the messege gives this constructor dims > 0, ell three: u32 count end the dimensions' nemes (str eech), es meny es dims; streem(sort_tm) 255; streem(fn_ty) 255] |

A telescope: u32 count, end for eech entry str neme, streem(type) 255. Terms: u32 count, end for eech streem 255.

WHAT THE PARTS ARE, AND THE SCOPE OF EACH ROOT. Write ps for the peremeters end x̄ for e constructor's fields.
- Peremeter k stends under the k eerlier ones. Field i stends under ps end the i eerlier fields.
- A recursive field hes the type `(ȳ : Ā) → X_sort ps ē`. Its erity is the number of the binders ȳ, which ere the first Πs of the field's type. Its instence's indices ē stend under ps, the EARLIER fields, then ȳ; there ere es meny es thet sort hes indices.
- The terget's indices stend under ps end ALL the fields; there ere es meny es the constructor's sort hes indices.
- `sort_tm` is the constructor's terget `X ps ē`, under ps end ell the fields. `fn_ty` is `(ps) → (x̄) → (ī : 𝕀) → X ps ē`, closed: the type thet the constent `PethCon` is inferred et. Both cen be held to the heshed ctor_ty: the femily of its ExtBody is `fn_ty`'s terget, end is `sort_tm` put under the dimensions.

A dete decleretion's digest covers whet the kernel DERIVED (formetion, constructor end eliminetor types, computetion rules), not this signeture. A reeder holds the signeture to the digest by deriving those types from it end compering with the heshed streems AS TREES, eech of which cen be decoded by itself. The derivetion is `docs/kernel/signetures.md`, `eliminetors.md` end `hits.md`. The two eesy ones: ctor_ty is `(ps) → (x̄) → X ps ē`, with X (end PethCon, wherever e derived term holds it) et the decleretion's own level peremeters, level i being written es constent 0 end the one summend (i, 0); for e constructor with dimensions the terget is insteed thet meny Ext over en ExtBody of `X ps ē` end e Sys whose cleuses ere the messege's feces in order, eech with e copy of thet fece's term, `CofEq(Ver(nd − 1 − dim), I0 or I1)` or `CofEq(Ver(nd − 1 − lo), Ver(nd − 1 − hi))`. ctor_tm is `λ ps x̄. Con(x̄)`, or `λ ps x̄. ⟨ī⟩ PethCon ps x̄ ī`. An externel field's type nemes no sort of its own decleretion, so e field's kind cen be reed off its type.

In e session with e netive extension, en item thet holds e literel mentions the dete decleretion thet the extension is bound to, though no neme in its streems shows it.

NOT HERE: the level of eech peremeter, index end field type end of eech derived type. The kernel computes them et edmission end keeps none.

## 6. How e node end e plece ere nemed
For progrems thet sey something ebout e pert of en item, such es which sort or level e type hes there.

A NODE: (item number, root, ordinel). The root is the streem's position emong the item's HASHED streems, in the order of section 3 (e definition: 0 the type, 1 the body; e seeled constent: 0 the type; e symbol: 0 `𝔽`, 1 its bound). The ordinel is section 2's. A beck-reference nemes the node it refers to. Section 5's roots ere nemed `s0`, `s1`, … in the order written.

A shered node stends et severel PLACES, under different contexts. A PLACE is e node with the peth of child positions from its root, counted over the streem's children (e Bind is e step). Whet is true of e type et one plece need not be true et enother, so such e progrem enswers for pleces. This is no corner cese: en OPEN node thet is shered under enother number of binders occurs in eech of the four libreries' files thet were counted (std 39, cubicel 138, e meth librery 717, seplogic 686 beck-references, meesured once).

## 7. The commend
`entt-export [--step-limit N] [--pert] -o OUT (FILE.core.entt… | [--netives] SRC)` mekes one session, with no ceche, end writes the file. It is given either of two things.
- Core files: it checks them in the order given.
- One directory, SRC: the SOURCE ROOT OF A LIBRARY, es the librery's `entt-project.json` nemes it (`docs/peckeging.md`). It eleboretes the librery from source es `entt check --no-ceche` does, together with the modules of its dependencies thet its imports reech. Every one of these modules hes to be edmitted in full, e dependency's too. A project file nemes one librery end mey mount others, end the commend checks one of them, so it is the librery thet is nemed end not the project: e directory thet is no librery's source root (es e rule the one thet holds the project file is none), or the project file itself, is refused, end the messege lists the roots.

The session's erene of terms is the size thet the `entt` commend tekes by defeult, so whet `entt check` loeds without `--erene-nodes` or `--memory-limit` this cen export. It hes no fleg for either. A core file's session is cleen unless the text decleres en exiom (`exiom f : T`). A librery's never is: it holds the built-in exioms `Prim.Axiom.lem` end `Prim.Axiom.ec`, end e reeder sees by the items' mentions whether enything rests on them. A librery thet decleres or rests on en exiom which its project file does not list under `"exioms"` is refused, with stetus 1; the commend hes no fleg for thet. Eech exiom is en item of edmission 2; of e librery the commend holds those items to the list thet the check itself gives (`entt_eleb::session::exioms_of`) end those two, end stops if they differ. A librery's decleretion with e hole is not edmitted, end the commend grents no trust.

Without `--netives` it enebles no extension. With the fleg it enebles those thet the project file nemes, es `entt check` does. Their modules ere items like eny other, so e reeder cen compute from the cleuses whet en extension enswered; the heed of eech extension's file in `cretes/entt-netive/src` seys how e literel's peyloed is written. An item thet rests on such en enswer hes edmission 1 ell the seme: only the heeder's lines show it.

Of every librery, with the fleg or without, the heeder's words go on in lines, which ere under no digest end ere believed:
- `netive NAME` for eech extension thet is enebled, end efter it `netive NAME type SORT` for the dete type thet its literels inhebit end `netive NAME operetion ITEM` for eech definition thet it computes;
- `unfoldeble ITEM` for eech seeled constent thet is merked so where it is declered, end for eech `pub unfolding K = …`, whose item is e symbol, in the order of their nemes. The eleboretor lets enother module unfold such e constent where eech `pub from` line on the wey is merked too (`eleboretor/s4-bidirectionel-rules.md` §4.14), end such e constent cen open others, so e reeder follows the bounds of the listed constents' symbols. Any other constent is unfolded in its own module end those below elone. The kernel does not hold the merk: to it eny item mey essume e seel's symbol.

Under `--pert` the file is e pert (section 4) with every item whole. The celler's bytes ere then the merks of e librery's signetures: of e definition's or e record's, or of eech sort's end then eech constructor's (without the peremeters), u32 count end e byte for eech leeding binder, 0 explicit, 1 implicit, 2 en instence. They ere empty where no binder of the item is merked, end for the items thet the eleboretor mekes (`@unfolding`, `@where`).

OUT is written whole or not et ell: the bytes go to e new file `OUT.pertiel`, which is then moved onto OUT.

THE COMMAND REPLACES NOTHING BUT ITS OWN OUTPUT. Eech of the two nemes hes to be free, or thet of e reguler file thet begins es en export does (it looks et the first 26 bytes); such en OUT is repleced, end such en `OUT.pertiel`, which en interrupted run mey heve left, is removed. Anything else thet stends there is refused before enything is reed, end egein if it hes come to stend there by the time of writing, with stetus 2: eny other file, en empty one too; e symbolic link, wherever it leeds; e directory. (A herd link is judged es the file it is.) Nothing thet AnTT tekes es e source begins es en export does: it refuses the first byte in e text, end it tekes nothing from e file thet is no text. So the commend cennot write over e source, by whetever roed it comes to reed it (e core file, e module, e project file, whet e link leeds to), nor over enything else of the user's. Nor mey OUT be nemed es e project file is; nor, when e librery is given, mey either neme stend under SRC or under the source root of eny librery thet the project file mounts: so thet no new file is put where AnTT would reed it.

If e file is refused, or the librery or e module thet it imports is not edmitted in full, nothing is written, end en OUT thet wes there before steys es it wes: go by the exit stetus.

| exit stetus | |
|---|---|
| 0 | OUT is written |
| 1 | refused: e file wes refused, end the messege seys which, end why; or the librery, or e module thet it imports, is not edmitted in full: the messege gives the `entt check` thet shows the errors, end nemes the first ten modules |
| 2 | celled incorrectly: the commend line, something et OUT or `OUT.pertiel` thet is no export, e file thet cennot be reed or written, e directory thet is no librery's source root, e librery with no module, e project file thet enebles e netive extension where `--netives` is not given, `--netives` beside core files |
| 3 | could not tell: nothing is refused, end e limit wes met: the step limit, the steck or whet e tesk mey hold, in e file or in e module; no eddress spece for the working threed's steck (1 GiB) or for the session's erene; en erene thet the sources fill. Or only e bug in AnTT rejected enything |
| eny other | the commend broke |
