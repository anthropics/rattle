# MIR's type checker

The type checker says what a backend must compile. It checks each item alone, with its generic parameters unknown. So code that passes never computes with a parameter or names its fields, and can be compiled once.

It also demands a panic right after the system call `"report"` (`Reports`). `logic/reordering/src/Proofs/Reports.antt` proves from that that a thread which has reported does nothing else.

The machine doesn't use it. It is trusted, since `IsVerified` names it.

Read `Headers`, `Items` and `Kinds`, and then skim `OpenTerms`, `Scalars`, `Rvalues`, `Vectors`, `Bodies` and `Reports`.
