# What a system must match

The claim is a simulation of whole runs: some `Run` of the model follows each real run of a `Defined` program, while the assumptions hold and the world and allocator keep up. It is tested on Linux, not proved. It is one-sided: the model also allows runs that Linux never has, so a program that refines another in the model need not match it on Linux. `../README.md` explains worlds, allocators and scopes, and `COVERAGE.md` what is not `Defined`.

Fix

- an allocator `A` and scope, for `x86Isa` under `Linux.kernel A scope`,
- a `Host` that is `Valid` at a level of evidence (`../../x86/docs/CLAIM.md`), and a `loadable` file and launch,
- a world, with a **map** from a real state and the trace so far to a world state, `Initial` at the start,
- a machine of which the `UserConfig` of the host is true (`Chip/Claim` in `../../x86`), and its kernel, the **system**,
- a **real run** of the file there with that launch, from the end of `execve`.

A **start** is a state that meets `Start`. The Details bound which events a real run **shows**, and when. What they leave open, such as exact times, is a **choice**, except for a few **picks**, which come with the map as a function of the run. The claim holds if, for some choice, until the claim ends:

1. If every start is `Defined`, some `Run` from a start follows the real run. Real times go monotonically to positions in the `Run` with the same trace, status and mapped world state. Outside the vDSO (library code from Linux), each thread completes the same instructions, in order, with the same encodings and, before and after each, the same values in the registers that user code can read.
2. Otherwise that holds until the trace equals or extends that of some state reachable from a start and not `Modelled`.
3. In case 1, if the claim lasts the whole real run and the premises under Fairness hold, the `Run` is `Fair` and the real run passes each of its states.

The claim **ends** as soon as

- an assumption fails, or the run shows an undefined act that the world lacks,
- the world cannot give a sample (as of RDTSC) that the chip gives, or mirror a step of a clock, a device or a process outside the model, or
- the system is Linux and does, by design, what the world or `A` does not allow (Ends).

Ends depend on the choice, so a world or `A` that forbids an open order or form, or whose optional acts or parts depend on one, may lose the rest of the run, as may any where a thing is harmless only under another choice. The map does not see the future, but the claim is about each map and run, so a client may choose the map afterwards, say one that starts the world with the number of stops to come.

A system **matches** `Linux.kernel A scope` on the hosts, launches, worlds and maps that it serves if the claim holds there in every real run and it meets its duties. `Linux.kernel .any` models what Linux 6.18 intends. No release is claimed to match, and ordinary programs can hit defects of Linux and chips.

Memory is compared only through instructions and events, and the outside only as the map reads it.

# Details

Assumptions are listed by the system, cited (A), or about the **Chip** (L1–L7, L10, L19), **Hypervisor** (L8), **Kernel** (L9, L11–L12), **Launch** (L13–L16), **Resources** (L17–L18), **Program** (L20) or **Platform** (L21). The **World** (U1–U13) has undefined acts. Numbers have gaps.

## Terms

From here through Fairness, "Linux" with no version is the system that is to match, and "the process" is any process in the model.

- A **world call** is one that `Linux/` passes to `Signature.external`, whose entries, with what `Linux/` asks of their replies, are **rows**, or, in a shared mapping, `MADV_REMOVE` or a shared futex call. A wake on one word is one just if the word `isExternalFutex` at its last lookup.
- Linux acts **by design** unless a bug of its own is at work.
- An **act** is a step of the world on the process (`WorldAction`).
- An access is **promised** if `State.space` grants it, which it never does on a page that `lingers`, as after `MADV_FREE` or during a discard. A copy by Linux is also promised on a page that the main stack is sure to gain (`mustGrowTo`) with the right for it. That page counts as holding zeros.
- A signal is **due** for a thread if it is pending for it or its process and not blocked. A stop is due from when Linux tells the thread until it halts or Linux drops the stop.
- **World code** is any code of Linux that `Linux/` does not follow, in a call or not, with what it calls.
- A **disturbance** is a freeze (by Linux's freezers), a wake for Linux's own work such as live patching, a start with signals pending or marked as pending, or world code that masks a thread unasked or **marks** it to look for signals (`signal_pending`) other than for a due one.
- A thing is **harmless** if all that appears of it, to the process or in what Linux does outside as the map reads it, shows as a step that world and model allow, is recorded in the `Host` or launch, or is left free by the allocator or model. Otherwise it counts from where more first appears. Any change in what case 1 compares appears, even if nothing reads it.

## Ends

- The third end falls only at a state of the world, even one that user code causes, or at an error, refusal, act or other reply that this document leaves to the world, or that `Allocator.any` allows and `A` forbids. A reply must fit its row, if any. If the call had an earlier effect that no step matches, the claim ends at that effect.
- In the second end, and for what `willMove` owes, a step counts only if the map shows it or it shows as an act.
- Picks count as real and by design. Ends and Fairness are read with choice and picks. Events before an end, even at its moment, are in the `Run`.
- The run is over once the status shows. After that only Processes speaks of the outside.
- Case 2 tests every allowed order of the trace, with or without calls under way. It ends as soon as a hidden schedule or address could lead out of the model, perhaps before proved code inside an unproved program starts.

## What a real run shows

The tables force acts, and other events where Form allows them, and override the other rules. Here, under Ends, and in U lines and assumptions, a line that asks what the model, a row or `A` would do, allow or hold may be read given what Linux really did, in its order.

- **Form.** `Linux/` says which requests, replies and notices (`Linux/Interface`) a call, fault or signal leads to, in what orders, and how they are built from registers and memory. A call that the model fails or starts again before it asks the world has no request or reply. Unless a table or pick asks for or allows it, `queueFull` never shows, `allocRefused` only if `A` can give no grant, and a `cut` only
  - if its call returns, or its thread ends, before the claim ends,
  - for a reply that asks to start again, or
  - as the first request for its reply in a call that has shown a `cut`, fails before it sets the mask that it names, or whose thread is marked from then, and from setting it, until that reply or until the mark goes in world code.
- **Content.** These are the real registers and memory, and a reply has the real result. A request that the model adds, as for a count, gets what Linux uses, or the error. What a request does not carry, such as the address of a buffer or bytes that Linux reads beyond the row, does not show and may change the outcome.
- **Time.** A call's requests, replies and notices lie between its start and return. The effects of a request and, in a world call, Linux's waits and lookups outside (as of a descriptor) for the reply lie between request and reply (but see U13). So do the lookups of paths in `execve`. A lookup that finds a thread of the caller's process is not outside. An act shows while what it stands for happens. An undefined act may instead show just before an event or effect of its call that no step matches.
- **Loose ends.** The last close of a file may follow the reply if a mapping or another call held the file, or the call restores a mask or has several messages. So may all that a call does after it installs the new descriptor that it `returns`, and queued work that uses no buffer of a call, such as data on its way over TCP, which is then no effect of the call, nor U5 or U13. A failed `mmap` may count as a mapping until it returns. `shmat` may set its time and process, and count as two attachments, until it returns, and splits, moves and removing a part change these, and the time of detaching, unseen. While a thread or process starts or ends, or `execve` replaces a program, Linux takes many steps outside that have no request of their own, such as closing descriptors, dropping locks, freeing numbers and moving children to new parents. Those of `clone` follow any request, those of `execve` its reply, and else they have only the order that Processes gives.

Outside `SigInfo`, arguments, results and new numbers, events name a thread by its index in the model's list, which is never used again. The first has 0, and each thread or child that starts in the model has the next, in the order of `started` and `forked`. A data segment with a null selector counts as unusable.

Nothing else is described. Examples, which are no effects of a call unless it asks for them: other timing, memory use, accounting, audit, the kernel's log, core dumps, the times of mapped files, stores to them that no act shows or has read, holes filled as pages are brought in, and what others learn from `/proc` or `process_vm_readv`. A value that the model leaves free may depend on secrets.

### Choice and picks

The claim must hold for whatever the map picks. A pick out of bounds, even by the choice, is void: an act that it adds does not show, and a name, part, list, bit or count is chosen. The map picks

- whether each act marked **optional** below shows, and what an optional read or any `take` asks for, if anything,
- how many further ticks of a timer, `dropWakes`, `lateEnd` and optional acts that only read show, and where: within their bounds, last at their moment or just before a reply, and finding what is there. These are finite in finite time, and no such tick or `dropWakes` falls while Linux posts a signal, changes what is pending or holds the timer, nor a read where that of a device would be U13,
- whether `WorldAction.expire` stands for the act of a sending or tick and the `setTimer` for it,
- whether repeats count as one call and, unless the program is ending, whether an error for `threadId` shows instead as refused by `A`, and whether one for `openMapping` shows instead as a name, where the call asks for no huge pages,
- names of files, how the replies to `readMapping` split the bytes into non-empty parts, `fixedLayout` where L16 allows it, the order of `descriptors` and, if the load fails, all of them, and bits and counts that may be anything, unless it leaves the real ones. Which value never used before a new name gets may also depend on the trace before it, but not which file a read names.

All else is chosen, such as times, forms, the numbers of mappings, and how an access that is not atomic splits into acts.

### Calls

| What | How it shows |
|---|---|
| Input | As it was when the call started or, for one of several messages, when that started. The first starts with the call. After a count, as at its reply. |
| Output | Up to the last byte written for the buffer or promised by the result. A byte shows what was last written there, through any address, for the call or message, other than for a later buffer of the reply, later range of a vector or the count of the message, or else what it holds when the call or message has done its work, before Linux updates an `rseq` area or ends the thread. `PR_GET_AUXV` may show any bytes up to its result. |
| Data that others, or the call itself through a file, change meanwhile (`pinData`) | The request has what is sent or polled as at a chosen moment of the call or message before the request. After a change since then, even before the request, `Request.changed` with its raw bytes (chosen where the call also fills them), a chosen number of times before the reply. Each read for it of a byte that is sent or polled finds what the request or an earlier such `changed` has for that byte, or what the call wrote there. |
| A call that locks (`Locking.drains`) or drains before it asks | Lookups may precede the request until the thread's stores from before the call or message have reached memory. A reply, other than to `timeout`, shows alone only if the model allows that (`drainThenSend`) and the call or message has an effect or its result before then, or fails on those early lookups. In that case it must, or may if another line asks for `cut`. |
| A call whose arguments are copied (`unpinReads`) | Lookups, waits and effects may precede the request until Linux has last read them. This holds of `execve` if its pointers or strings change or go meanwhile, or reading them grows the stack. Its strings, the time of `sigtimedwait` and what the model reads for a futex call before it asks show as Linux found them or, if unread, as at a chosen time. |
| A wake on one word, even by `wakeOne` | A request if it is a world call, which may follow its lookups and their waits. |
| A call that gives descriptors (`FdUse`) | Taking a number and giving it back are effects. If it `returns` one, the reply as Linux installs it. Else the reply after the last install. |
| (a) Other than for `execve`, Linux takes a number that no `FdUse` or `clone` accounts for, given its reply, as for a message over netlink. (b) The soft limit on descriptors changes other than for `setsLimit`. | `WorldAction.forgetFds` as it happens, or just before the reply to a `clone` then under way: for (a) if the process has `lowestFds` and `fds`, for (b) if it has an `fdLimit`, or had one at the request of a `setsLimit` that has no reply yet. |
| A reply does not fit `openFiles` because another process took the file, or an `epoll` list with it, by `pidfd_getfd`, its number was passed in options of `mount` or `fsconfig`, a message over netlink or a write to a file, or Linux, acting for another process, held it past `close` | `WorldAction.forgetFds` just before, if the process has `lowestFds`. |
| Several requests in one call | A lookup for the first may serve the rest. A count that succeeds has no output. Later messages show if Linux tries them. |
| A call interrupted as Linux tells several threads to stop, end or take over signals | Despite other lines, the rest may show once all are told, and a message before the last, or a call that returns a descriptor, may show uncut. |
| A time limit | It may start before the request. The time left in a reply or later message shows as Linux counts it, even if read or stored later. One that is read-only has no output. |
| A call that sets a mask | If it restores the mask itself, its last reply comes then, if at all. |
| A timed wait that is no world call | A request as it last joins its queue (for `futexLockPi`, at a chosen time from then until it sleeps), and a reply only if it fails for time, once the limit that Linux keeps is up. No request need show if it (a) finds the word changed, unreadable or read-only, (b) ends for no reason or for a disturbance that does not show, or (c) leaves its queue unwoken where a wake or move, begun before it is back in user code, would have found it, had it alone stayed. `futexWaitv` joins, and its wait begins, at its last word. For it and `futexLockPi`, no request need show if the call overlaps the end or `execve` of another thread in its address space, or if it does not fail for time and overlaps a futex call of one. |
| The notices `sigaction` and `sigprocmask`, `sigtimedwait`, `halted` | At the effect (if the mask stays, at a chosen time once Linux has read the set), before the wait, and as the thread joins the stop. |
| A call on memory that fails, even `brk`, a `shmdt` that leaves pages, a page that Linux refuses, or a `clone` of a process that fails before its thread's earlier stores reach memory | A refusal by `A` may show, unless (a) a grant by `A`, even one that does not fit (`outcome`), gives the same result and pages, (b) it follows `openMapping` and the pick gave no name, or (c) it is in `shmat`, no pages go and the stack does not split. (b) and (c) spare a refusal for a page. One that `A` forbids shows only if `A` gives none in its place with the same result, and not if the call has no effect and its thread, told to end for another cause, never returns nor gets a frame. Among the changes to mappings or locks by other threads' calls on memory, where each growth of the stack counts as one, unless a pick leaves it out, a forbidden one shows only after those of calls that had made their last in Linux, and only before those of calls yet to make their first. |
| Linux grows the main stack for a call after its `changed` or in a repeat, for a buffer in `expectedFaults` after the request, for a probe (`probeReadable`) before its last try, or other than at an access that the model makes | `WorldAction.growStack` as it grows, with the new start and the oldest thread there in the `Run` whose end has not shown. Nothing while `execve` builds it. |
| A call of the vDSO | At most once in each process, as the system call it stands for. It starts as the chip begins to run it, perhaps before older instructions complete. The reply may differ and, after `Notice.vdsoInterrupted`, be older than that notice. |

Acts `growStack` are optional before the first that is needed. One is needed if, given those picked before it and all later ones, no choice makes the claim hold without it. All are optional if the claim would fail even with all shown, were the world to allow them.

### Instructions

Only threads in the model count. An instruction completes when it moves on, with or without a single-step trap. A fault, INT3, INT 3, or a round of an instruction that stops part way, such as a string or gather, completes none, and "before" in case 1 is at its first attempt since the thread last started, completed one or was sent to a handler. SYSCALL completes each time it runs, and IRET in the `Run` when `iret` returns. Repeats of a call that counts as one, and what an elided lock undoes, are left out. Once Linux begins to end the program of a process, by `exit_group`, a signal or `execve`, nothing is said of its later instructions, nor of a SYSCALL in it whose call never has an effect.

### Samples

RDTSC, RDTSCP, RDRAND and RDSEED outside the vDSO show `Event.sample`. One that faults or is undone shows nothing, and events under an elided lock show side by side at the commit. A draw of two or four bytes is the low part of the value, and the rest may be anything. A sample shows where its instruction falls in the `Run`, after the thread last left the kernel and no later than it completes or commits. The chip may take the value at another time.

### Signals and interruptions

| What | How it shows |
|---|---|
| A signal from outside, or pending at the start | An act while Linux posts it, or at the start if that is later, with the thread's number then, or the one that `execve` is about to give it. One for the process names the thread that Linux tries first, which for a POSIX timer may be the one on the processor. Other processes and world code, as for world calls, timers, limits on processor time, descriptors, terminals and kills for want of memory, count as outside, but for the next case and `pagingError`. Most signals of a process to itself, such as `kill` or `tgkill` with its number, are no world calls. |
| A signal that a row raises on its caller (`Raise`) | In the reply. Instead as a signal from outside if a mark to look for signals then cuts the call short, if it is refused room (below), if an effect of the call, a wait or lookup for the reply or a read for it of what it sends follows, or for `kill` and `pidfd_send_signal` once the process has started a thread. |
| A signal from outside that is dropped at once, or merged with a pending one | An act if it cancels a stop or SIGCONT, or merges only because one lacks a `code`. Otherwise optional, but nothing for SIGKILL to the first process of a PID namespace, or if its action is a default kill or stop and either `execve` is removing other threads or the process is dying of a signal in `dumpsCore`. One that Linux does not send shows nothing. |
| A timer's signal | While it (for `ITIMER_REAL`, any SIGALRM for the process) is pending, further ticks that Linux does not send are optional, as the timer queues it, but none of a POSIX timer whose signal Linux would drop. One that Linux does not queue as its thread is ending counts as sent and dropped at once. Another act when Linux queues it again as `SIG_IGN` is replaced. |
| The state of a POSIX timer | `WorldAction.setTimer`: `stale` each time `timer_settime` or `timer_delete` locks the timer, and just after a taking starts it again; `once` or, if it has an interval, `repeats` with any count, each time it sends the signal or a tick shows, just before any act for that; and `repeats` with the count that the thread gets just before a taking other than by `take` starts it again. A start that finds the clock gone counts. All optional if, with those picked, `State.checked` gives what Linux does with each signal taken other than by `take`. |
| A signal that is refused room for its details | `Notice.queueFull` if the process sends it to itself outside a world call. Otherwise only an act with no `code`, or nothing if Linux refuses it. |
| SIGBUS or SIGSEGV at a promised or `emulated` access by user code, at any by the vDSO, at a load from a page that `lingers`, or at a fetch from a readable page | `WorldAction.pagingError`, if swap or a file system fails to give or take the page, a memory error loses it, or the stack cannot grow other than for `RLIMIT_STACK` or a mapping below it. |
| A world call or `execve` that a due signal or stop interrupts before its reply | A request marked `cut`, if the model cuts such calls, unless it ends with a code to start again and no mark to look for signals, or the signal or stop is due no more when the first request for that reply shows. The reply is the result inside the kernel, such as `ERESTARTSYS` (but see Processes). |
| A process is calm | An optional `WorldAction.dropWakes` finds it so while it is not stopping, stopped or ending, and each thread not ended, even one still being made, has no signal due, no mark to look for signals and no mask set by a file system, and is in user code or sleeps in a call, other than `execve`, `rt_sigprocmask` or an exit, that has no result yet and is not `cut`. |
| A signal read from a `signalfd`, dropped by that read, or lost at a fault in the buffer | `WorldAction.take`, which finds the signals as they were just before. `asked` never has SIGKILL or SIGSTOP. |
| A test of the mask for a terminal, or of the signals for a `signalfd` | An optional `take` of signal zero, between request and reply (or `ending`), but not while a file system has changed the mask. For a terminal `asked` is empty. For a `signalfd`, only while the lock on signals is free or held just for the test, which counts as a lookup outside. |
| A disturbance | A chosen number, even none, of `WorldAction.spuriousWake` for threads of the process while the disturbance, or its mask or mark, lasts, even if only inherited by a new thread. A call of a disturbed thread may show `cut` after a wake for it within the call. |
| A thread takes or is marked for a signal hidden from it (`State.hides`) in a process that was not dying, partly through a disturbance, or a mask or mark that world code set unasked other than by sending a signal | `WorldAction.dropPick` may show while the signal is pending, once that cause has begun. |
| A call that asks to start again because of a disturbance, or though no signal or stop is due or has been since its wait (or the call, if it starts a thread or process or a filter refuses it) began or, if later, the first request for its last reply showed in that start | As an earlier start of one call (below), which is interrupted only in its last, or else `WorldAction.spuriousWake` and then, even if it is hidden, as an interrupted call. It asks so only if Linux looks for signals before the return. `MADV_GUARD_INSTALL` that starts again by itself shows `Notice.guardsRestart` instead. |
| A futex call, `execve` or the end of a thread, once a past or present thread in its address space has had, or was lent, a real-time or deadline policy | `WorldAction.wakeOrder` within it, each time it takes waiters from a queue in the model, with those woken, then those moved. Also just before it writes a new owner to the word of a `PiLock` or leaves its queue, with the new or present owner or, if that has ended, the next. Optional until, with those picked, the model would treat a thread otherwise than Linux does. |

The wakes for disturbances, in either line, are optional, all or none, if the disturbances together bring to the waits, repeats and signals of the process only

- what slow scheduling could bring with no such act, in forms and an order that may show without one,
- another taker of a handled signal, unless taken after a call's mask was restored,
- calls that end early with a result for the program and no signal due, and
- repeats that count as one call if no wake shows.

Finitely many starts in a row, each but the last asking for the next as in the table, may count as one call only if

- the reply of the whole fits its row,
- the call sets no mask, finds the same count each time, if the model asks for one, and has, before its last start, changed no input but bytes that are only a time limit, and each repeat that tries to read them finds in memory the arguments, other than bytes that are only futex words, `pinData` buffers or a limit that it wrote, that the first start read,
- the thread never makes `restart_syscall` itself, and filters pass the repeats,
- between the first start and the last, no wake for a disturbance shows for the thread, it takes no signal and does not stop, and the SYSCALL instruction stays in place, and
- until the call returns, only Linux's update touches the caller's `rseq` area, nothing copies it, and it is part of no buffer.

### Processes

| Event | When it shows |
|---|---|
| The reply to `clone` of a process | Once descriptors are copied or shared, with the numbers that the child and, despite Output, its descriptor will get. If the call starts with the caller alone in its address space, the reply waits until Linux takes the child's number if that was freed during the call. Else the reply to such a caller may wait as long, unless another process shares the descriptors. A control group that the request names is looked up before `childVisible`. Any error comes at the end of the call. |
| `forked`, `childVisible` | `forked` after the reply and, if pages are copied after that, while the space is locked for it. Then `childVisible`, when others can signal the child. A signal sent to the group or to all during the call, before `childVisible`, may reach the child, as an act with no `code` that names no thread. |
| The reply to `execve` | An `Executable`, as the call builds it, or would, for the next program, if the call goes on to end other threads or the old program. `fails` says whether this load fails and the process ends with SIGSEGV for it, and `fixedLayout` and `descriptors` are as in L16. |
| `threadExited` | As soon as the thread has let go of its descriptors or, if earlier, all threads of its process have let go of memory. Once a thread has been told to end, the process has begun to end, or all have called `exit` or been ended by a filter, it may come later or not at all. |
| `ending` with a status | As Linux begins to tell threads to end, if `exitObservable` holds by then and the cause is `exit_group`, or a signal in `dumpsCore` other than for a failed load. |
| The reply to a `Request.syscall` cut short because its thread is told to end | Only if it succeeded or raised a signal, and fits its row, if any. If the model cuts such calls, `cut` and then `ending` with no status come first. `wakeOne` always gets a reply. One that finishes by itself shows its reply. |
| `WorldAction.lateEnd` | Optional for any process at any time. Forced, once a signal that kills has come or Linux has begun to end the program, as a thread lets go of memory and before Linux clears its word, if the model would leave the word only for want of this act and leaving out that store and wake, with those left out before, is not harmless, even if that appears later. A thread whose interrupt comes late, as in a virtual machine, may find the store and make one more call. A call under way, the end of another thread or a child of `vfork` may find it too. |
| The reply to `abandon` | After the last effect of the call. |
| The end of a program, with any `finished` or `execDone` | Once all its threads have let go of memory (in `mm_release`, before it wakes a `vfork` parent). The status in `finished` is as below, for its process. Its mappings end here, unless another process is still in its address space, though Linux may hold files and segments longer. The parent is told of the end after it. Descriptors close after it, or stay open in a table that another process still shares, but other processes may fail to find them earlier, and `execve` or a core dump may copy, remove, unlock and flush them earlier. |
| The status | As soon as every program in the model has ended. It has the real exit code, fatal signal (once `execve` has got a program outside the scope, one that kills as it comes, or SIGSEGV if it `fails`) or next program with which the first process left the model. A `wait` that reports that exit gives the same, late or never, but after a `reboot` (U6). SIGCHLD may differ. |

