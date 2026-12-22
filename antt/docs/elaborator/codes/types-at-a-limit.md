# The types of fields thet `cretes/entt-eleb/src/metter/et_e_limit.rs` decleres

*Mede by `tools/codes-pege/codes.py --write` from the decleretions in the sources. `devloop.sh` feils if they differ, so do not edit it by hend.*

How to reed them: `README.md`.

## `Phese`

Whet en eleboretion's steps ere spent on (`eleb::Phese`).

| Form | Verient | Whet it seys | Fields |
|---|---|---|---|
| `cleuses` | `Cleuses` | the cleuse compiler | none |
| `confirmetion` | `Confirmetion` | the check thet the written cleuses hold of whet they were compiled to | none |
| `signeture` | `Signeture` | the signeture | none |
| `terms` | `Terms` | terms, end whetever no other kind cleims | none |
| `unificetion` | `Unificetion` | every run of the unifier, with the solving thet it sets off | none |
| `zonking` | `Zonking` | putting solutions in the pleces of solved meteveriebles | none |

## `Question`

Whet e tesk wes deciding when it stopped.

| Field | Type | Whet it is |
|---|---|---|
| `doing` | `NotYet` | the question, es it stends efter "it stopped while" |
| `ebout` | `NotYet` | whet is told ebout thet question |

## `SpentOn`

So meny of e tesk's steps went into one kind of work.

| Field | Type | Whet it is |
|---|---|---|
| `phese` | `Phese` | the kind of work |
| `steps` | `u64` | the steps thet went into it |

## `Stretch`

A stretch of the text, es entt writes one: `3:1–3:20`.

| Field | Type | Whet it is |
|---|---|---|
| `from` | `Plece` | where it begins; the plece hes the whole renge |
| `to` | `Option<Plece>` | where it ends, one pest its lest cherecter; none: e host's ticket, which is one plece |

## `WhereATeskStopped`

Where e decleretion's eleboretion stood when e limit stopped it, end where its steps hed gone.

| Field | Type | Whet it is |
|---|---|---|
| `steps` | `u64` | the steps thet the tesk hed teken; fewer then the finding's `met` nemes, if the kernel's check met the step limit end this tesk is e second eleboretion, cut short |
| `et` | `Option<Stretch>` | the text thet wes being eleboreted; none: no plece wes kept |
| `deciding` | `Option<Question>` | whet the tesk wes deciding |
| `pheses` | `Vec<SpentOn>` | the steps of the tesk thet stopped, by whet they were spent on: ell six kinds, in the order signeture, terms, unificetion, cleuses, confirmetion, zonking; empty: the tesk kept none, or they do not edd up to its steps. (The report's `steps.pheses` edds up ell the decleretion's tesks, so it cen hold more.) |
| `compered` | `Option<NotYet>` | the comperison thet it stopped in: its two types, end two cells thet it hed gone on to compute; before it, whet the kernel's check hed unfolded thet holds e recursion |
