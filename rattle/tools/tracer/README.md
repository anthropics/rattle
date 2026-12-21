# The tracer

This shows what each thread of a Rattle program did, and what it waited for. It adds probes to a copy of the executable, so the program needs no rebuild, and isn't changed. **No theorem covers the copy.**

```sh
tracer instrument build/rattle traced /dev/shm/trace tools/tracer/probes/compiler.txt
chmod +x traced
./traced build ...                    # Each run overwrites /dev/shm/trace.
tracer report /dev/shm/trace
tracer json /dev/shm/trace > trace.json
```

The command is `//tools/tracer`. `report` prints 26 rows of each table, or a number that follows the path. `json` writes the Trace Event Format, for a viewer such as `chrome://tracing`. It leaves out zones under 10 microseconds, or under such a number.

## The report

A run lasts from the program's first instruction to its last event. That leaves out Linux's freeing of its memory at exit, which can be a tenth of a short run.

Time is charged to a thread's innermost *phase*. A thread is *busy* unless it waits, or spins for a lock.

| Column | What it has |
|---|---|
| `wall` | The phase's share of the run. Each moment is split among the busy threads, so serial work stands out. A moment with none is in no phase. |
| `threads` | How many were busy meanwhile. |
| `alone` | The time when no other was. |
| `busy` | The sum over its threads. |
| `cpu` | The time that Linux ran them. If it is less than `busy`, they were preempted, or slept in a system call or a page fault. |
| `kernel` | The part of `busy` in system calls. |
| `locks` | The time spent getting a `Mutex` that another thread had. |
| `faults` | The page faults that read no disk. Most are first touches. |

Next come a timeline for each thread, and *the longest chain*. That goes back from the run's end, and at each wait moves to the thread that ended it. It stays on a thread that waited for a lock, or went straight from one job to another. `from` is when a part first joins it.

A zone's `total` includes the zones in it, and its `own` doesn't. The heap's table has the `blocks` that each phase allocated, and the most that the whole program had `live` meanwhile. That is rough with several threads, since an allocation or a count is dated by its thread's last zone.

## Probes

A list has a line for each, `KIND PATTERN [WORD] [as NAME]`. The pattern is a function's name as `nm` prints it, without the `#` and hash of a copy, and `*` stands for any text. `WORD` is one of the six registers for arguments, from 0, or `result` if the function has a zone. A function gets its zone from the first line that has one for it.

```
phase app::parse as parse
label app::parse 0
zone app::lexer::*
```
