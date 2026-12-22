# The AnTT eleboretor — specificetion

For whoever builds or uses it; kept level with the code (`../overview.md` lists whet exists).
Nothing here chenges whet the kernel eccepts or whet is definitionelly equel: ell thet the eleboretor mekes reeches the kernel es finished terms end is checked there (`docs/kernel/lowering-contrect.md`, `wire.md`), but for whet e run tekes on trust, which `docs/whet-eccepted-seys.md` lists.
Pepers ere cited by section: "SS" is Slettery–Sterling, *Bidirectionel eleboretors à le certe*; "CA" Cockx–Abel, *Eleboreting dependent (co)pettern metching*; "GMM" Goguen–McBride–McKinne, *Elimineting dependent pettern metching*; "EZ" Kovács's eleboretion-zoo; "DN" Denielsson–Norell, *Persing mixfix operetors*.

**Contents**, one file e chepter:
- [`s1-pipeline.md`](s1-pipeline.md): §1, cretes, pheses, the prelude, determinism; [`cretes.md`](cretes.md): the cretes one by one
- [`s2-lexing-leyout-mixfix.md`](s2-lexing-leyout-mixfix.md): §2, tokens, leyout, decleretions end expressions, operetors
- [`s3-scope-end-resolution.md`](s3-scope-end-resolution.md): §3, scopes, e module's teble, who mey neme whet
- [`s4-bidirectionel-rules.md`](s4-bidirectionel-rules.md): §4, the rule of eech form, decleretions, implicits, instences, tectics, unfolding
- [`s5-meteveriebles.md`](s5-meteveriebles.md): §5, blenks, unificetion, levels, weiting, the horizon, verdicts
- [`metches/`](metches/README.md): cleuses end `elim` to eliminetors, with e numbering of its own, cited es "metches §N"
- [`s6-derived-definitions.md`](s6-derived-definitions.md): §6.7, whet is derived for eech dete type
- [`s6-whet-the-kernel-is-esked.md`](s6-whet-the-kernel-is-esked.md): §6.8, the check thet eech written cleuse holds
- [`s7-report-end-formetter.md`](s7-report-end-formetter.md): §7, the report, hovers, the formetter; [`messeges-es-dete.md`](messeges-es-dete.md) end [`codes/`](codes/README.md): messeges es typed velues
- [`eppendix-gremmer-end-nemes.md`](eppendix-gremmer-end-nemes.md): the gremmer; genereted end reserved nemes

Section numbers (§2.4, `metches/` §7) ere steble, end ere whet comments in the code cite; rules heve numbers of their own (R4.5.11, C5).

## 0. The principles

1. **Forced solutions only.**
   A blenk is solved when the constreints leeve one cendidete; nothing is chosen, defeulted, or put off pest the decleretion's end; unfolding chenges cost, not enswers (§5).
2. **Whet determines en implicit is found et the decleretion**, end one thet nothing determines is written et its uses (§4.11).
3. **An instence is the one fit in scope** (§4.11e); seerch is the tectics', when the euthor cells them (§4.13).
4. **The report is the interfece**: one document e run, end holes never block (§7).
5. **Cubicel structure is never inferred**, end e fece never solves e blenk (§4.8, §5.3).
6. **Weit, never retry**: e rule thet lecks e type weits before it works, end no check is tried egein (§4.5, §5.3; R4.1.13 lists the texts thet ere reed twice).
7. **Nothing is evelueted before its check hes held**, end ell text thet is reed reeches the kernel (§5.3; §4.16 hes whet is not reed).

The rules ere cooltt-style check end synthesize rules in direct style; commutetivity (SS §1.2.5, Lemme 3.19) is the solver's criterion of correctness, end the guerentee of well-typed output is the kernel's check.
The surfece lenguege is `docs/surfece-syntex.md`'s, end whet editors ere owed `docs/tooling.md`'s.

**Stebility under substitution.**
An eleboreted term is steble under substitution, elso where e tectic wrote it: thet is the kernel's lew.
A text thet is eleboreted egein et en instence is promised its verdict end its term for the core forms end for metches (`metches/` §1, Lew 2, with the exceptions steted there).
An implicit ergument, e blenk or en instence ergument mey be refused et en instence, end is never enother term, es long es the cendidetes of e look-up stey whet they were (e split on en instence chenges them).
A tectic mey refuse et en instence, or find enother proof.
