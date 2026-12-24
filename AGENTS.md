# Lean work

The proof is the code: a function that runs returns its answer and the proof about it together. What counts is what a proof says, never how long it is.

The build refuses what "This repo" lists at the end, and a reviewer holds you to the rest. When either says no, fix the code. Never loosen a check to get through.

This covers every function and state you add or change. Don't copy old code that breaks it; that has its own job.

## A rule

A rule is the statement, in Lean, of what a program or a part of it must do.

- Says what the outside world sees: what comes out for what went in, in which order, and after which failure. Never how the program does it. Limits on memory and time are measured, not part of it.
- Has one possible answer, or says exactly what it leaves open.
- If it says "if X", a proof beside it shows that X can happen.
- Comes before the code, written out in full, including what the step function promises. A promise that is only a name, without its statement, isn't handed in.
- Is handed in, and then you stop. Whoever gave you the job has another agent attack it, then approves it. Changing it later goes the same way.
- Holds the few functions that could only promise to equal their own body. They are attacked and approved with it, and reported as unproven.

## A proof

- Speaks about every input the program accepts. A limit that can stop the program, such as 2^62 bytes, is a named outcome in the rule.
- Never about inputs we picked, however it's written: no worked examples, no "if n is 5", no list of cases we thought of. Only a proof that something can happen, such as the X of a rule or a state being reached, may pick its inputs, and it says nothing else. Going through every value of a type such as a byte is fine.
- Stands apart from the code only if it shows that something can happen, or is about several steps or several functions.
- Uses no axioms but `propext`, `Quot.sound` and `Classical.choice`, and no `implemented_by`, `unsafe` or `partial`.
- Stays if it's general, even if nothing uses it yet.

## State

State is everything a running program still knows after a call to the outside world. Unmapped state is not allowed.

- A process has one `State` type, with the states of its parts inside it. Nothing is kept beside it: no mutable variable, no flag, no value caught in a continuation. What it reads back from its own files is an outside answer.
- One function makes the first state. After that, state changes only in one step function, which takes a state and the answer to that state's call, and returns the next state and the proof. Each state fixes its next call. An end has none.
- The answer's type depends on the call. Every answer that can come is handled: errors, interruptions, and calls that did only part of the work.
- No `_` over states or answers. An open-ended value, such as an error number, is first sorted into named cases. "Any other" is one of them and keeps the value.
- A combination that can't happen can't be written down. For every other combination of case and yes-or-no values, prove that the program can get there from the start.
- Every state is an end or has an answer that moves it on.
- The program can be killed between any two calls. The rule says what holds then.
- Work between two outside calls is a plain function. Its loop counters are not state.

## When something doesn't fit

1. A bug seems to need a special case: fix the general rule it breaks.
2. No general rule covers it, and a standard tool does it: pass that tool the whole call before doing any of it.
3. One of our own tools already does it: use that one, and say so if it isn't proven.
4. None of these: stop and ask.

## Done

- The build passes, and any code it replaces is deleted in the same change.
- Report size, build time and speed against the old code, or the standard tool if there is none. Slower needs the repo owner's yes.
- Name everything still trusted: Lean, Martel (our compiler from Lean to Linux programs), Linux, every `extern`, outside services. Never say "fully proven" without that list.

## This repo

Martel, Leash, Cleanker, tsp, leanos and lean-grep live in `packages/`. `martel check` builds them all and refuses:

- An import from another package.
- A function that can run and has no promise in its type, no promised callers in the same file, no line in `scripts/Reasons.lean` and no line in `scripts/Gaps.lean`. Anything that writes, deletes, starts a program or calls the system can't use `Reasons.lean`. `Gaps.lean` only shrinks.
- A changed file that `packages/martel/Martel/Frozen.lean` lists. Those hold the statement about Martel's own calls: ask before touching one.
- sorry, admit, any axiom but those three, `native_decide`, `unsafe`, `partial`, `dbg_trace`, comments and files that aren't Lean.

It can't tell whether a promise says much, or only repeats the code. A reviewer reads for that.

After a change to Leash, also run `packages/leash/scripts/Parity.lean`, which compares it with bash.
