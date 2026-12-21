# The types of fields that `crates/antt-elab/src/matter/names.rs` declares

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

How to read them: `README.md`.

## `FaultOfAnAnchor`

What is wrong with the anchor of a name that stands in no text.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `no-ticket-of-the-table` | `NoTicketOfTheTable` | It is a ticket, and the table has given out no such one. | none |
| `not-between-characters` | `NotBetweenCharacters` | It is a range that does not start and end between characters. | none |
| `outside-the-text` | `OutsideTheText` | It is a range that lies outside the text. `bytes`: so many bytes the text has. | `bytes: usize` |

## `GivenAsAnAnchor`

What was given as the anchor of a name that stands in no text. (In numbers, and not as a place: it is refused because it is none, so nobody is to look it up in the text.)

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `bytes` | `Bytes` | A range of the text, in bytes. | `start: u32`; `end: u32` |
| `ticket` | `Ticket` | A ticket, by its number. | `number: u32` |

## `ReadAlone`

What a word is read as where it stands by itself, if not as a name.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `hole` | `Hole` | A hole: it begins with `?`. | none |
| `malformed-numeral` | `MalformedNumeral` | A numeral that is ill made. | none |
