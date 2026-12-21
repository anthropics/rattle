# Counting a `close` at its request

Linux frees a descriptor before `close` returns, so another thread may be given that number first. A claim sees only completed calls, among which both files then look open.

But a claim holds of every run, and any run can be reordered so that each `close` replies at once. So the claim also holds with each `close` counted at its request. There, given Linux's table of descriptors, the numbers say which file each call is on.

No contract or verdict assumes any of this. Read `src/Early.antt` and the two results in `src/Proofs/Claims.antt`. `tests/programs/reopen/proofs/Race.antt` applies the one about `always` to a verdict, and then to what is seen of the executable.

`src/Proofs/Paired.antt` shows that each reply follows a request by its thread. Each of MIR's operations needs a line in `Actions` or `Trees`, and std's lemmas import them.
