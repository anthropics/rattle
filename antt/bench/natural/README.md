# bench/natural: what a person naturally writes

Six small cubical programs at two sizes each, with the four library modules they import.
They come from a corpus of 52 programs (167 files) in the style of a small library and its use: path algebra, compositions, transport, small higher inductive types, proofs by computation, over closed data of growing size.
These six are the ones whose cost moved when a change to the evaluator was measured on the corpus.
They are kept so that the next change of evaluation strategy can be run on them, before and after.

They are not part of the gate.
The folder is a project of its own whose library depends on `lib` (`antt-project.json`).
To run one, from `bench/natural/src`: `antt report --no-cache Natural/ModTwo128.antt` gives each declaration's status and its steps in both phases.

Kernel steps summed over the file (they move with the kernel and with `lib`, so run both sides of a change):
