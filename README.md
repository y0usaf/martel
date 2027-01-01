# martel

**A 100% pure-Lean 4 monorepo containing a self-hosting native x86-64 compiler (tested, not proven correct), a POSIX/Bash 5.3 shell, a formally verified comment/hygiene linter, a verified SIMD grep engine, and compile-time-proved Linux OS laws.**

- **Toolchain:** Lean `4.35.0` / Lake `5.0.0` (`lean-toolchain`), `warningAsError := true` with 28 strict linters enabled identically across all 7 `lakefile.lean`s.
- **Codebase:** 213 `.lean` files, 71,261 LOC, **0 tracked non-Lean code files**, **0 comments** (`--`/`/-`), **0** `sorry`/`admit`/`native_decide`/`axiom`/`unsafe`/`dbg_trace`.
- **Verification:** machine-checked declarations per package, audited with `#print axioms` (standard axioms `propext`, `Classical.choice`, `Quot.sound` only): `leash` **522**, `leanos` **120**, `lean-grep` **88**, `cleanker` **105**, `tsp` **12**, `martel` **4** audited. `martel` also has a few small theorems about ELF header sizes and the ones behind the statements described below. **No theorem says that code compiled by `martel` behaves like its Lean source**; that rests on the tests below. The proofs in the other packages are about their Lean definitions, not about the binaries `martel` builds from them. 7/7 automated workspace gates (`lake exe leanos-check`).
- **License:** [Apache-2.0](LICENSE) (matching `leanprover/lean4`).

## Modular Workspace Layout

All six packages under `packages/` are **standalone Lake packages with zero cross-package Lean imports** (enforced by Gate 0 via standalone `lake -d packages/<pkg> build` and static import scanning):

| Package | Path | Files / LOC | Executables | Role |
|---|---|---:|---|---|
| **martel** | `packages/martel/` | 123 / 40,371 | `martel`, `martel-ir-export`, `martel-core-check`, `martel-x86-selftest`, `martel-semantics` | Self-hosting Lean 4 LIR1 → native static zero-libc x86-64 ELF64 compiler, register allocator, optimizer, runtime, and LIR1 exporter (`MartelExport` + `MartelKernel`). Not verified as a whole: its function calls have the proof described below, and its other theorems cover small parts. Zero references to sibling packages; target hooks are passed via CLI (`--override`, `--pin`, `--shell-jobctl`). |
| **leash** | `packages/leash/` | 26 / 18,171 | `leash` | Pure-Lean POSIX + Bash 5.3 compatible shell with interactive TTY/plugins, NDJSON `--repl --json` agent protocol, sandboxed file builtins, and **522** proved theorems (0 `partial` defs). |
| **cleanker** | `packages/cleanker/` | 35 / 9,309 | `cleanker` | Multi-language comment stripper and repository hygiene linter. The functions that read a file, pick the comments and tidy the lines carry their promises in their types; see [what Cleanker promises](#what-cleanker-promises). |
| **lean-grep** | `packages/lean-grep/` | 13 / 2,419 | `lean-grep-ref`, `lean-grep-emit`, `lean-grep-pure` | Formally verified fixed-string / SWAR / AVX-512 grep engine (**88** proved theorems). |
| **tsp** | `packages/tsp/` | 17 / 2,722 | `tsp-demo` | Typed library for Tern surface apps: a view built only from Tern's standard kinds, props, tones and span tokens, encoded at run time, with a plain-text fallback. Chunking, APC sealing and frame credits are proved. |
| **leanos** | `packages/leanos/` | 37 / 10,035 | `leanos-plan`, `leanos-emit`, `leanos-x86-emit`, `leanos-build`, `leanos-check` | Compile-time OS configuration laws (mount disjointness, port uniqueness, service DAG topological sort, sealed-cell/persist/mutable containment), direct zero-C x86-64 ELF64 emitter (**120** proved theorems), QEMU/KVM E2E harness, and 7-gate workspace verifier. |

## Verified Results & Benchmarks

All timings below are wall-clock medians measured on x86-64 Linux (microseconds `µs`):

### 1. Martel Self-Hosting 3-Stage Fixed Point & Stage 2 M1

- **3-stage bootstrap fixed point:** `martel-stage1` → `martel-stage2` → `martel-stage3` achieves **`sha256(martel-stage1) == sha256(martel-stage2) == sha256(martel-stage3)`** (`1,607,552 B` static zero-libc ELF64).
- **Self-compile time (`martel-stage2` compiling `martel.lir` → `martel-stage3`):** `500,904 µs` (`0.50 s`, 4,214 fdecls / 2,677,913 B LIR).
- **Stage 2 M1 (native `martel-ir-export`):** `martel-stage2` compiles `MartelKernel` + `MartelExport.IrExport` (7,496 fdecls, 184 module inits) into a standalone `1,333,544 B` static zero-libc ELF64 in `500,445 µs`. Running `martel-ir-export-native --module Leash.Main --entry main` exports a **bit-identical** `2,545,073 B` `leash.lir` in `171,521 µs` median (matching/beating the Lean/C-compiled exporter at `183,394 µs`, and `0.908×` vs `clang`-built baseline).
- **x86-64 encoder & IR checks:** `martel-x86-selftest` verifies `157/157` encodings against GNU `as` (`58.58 µs` median emit, `2,656 B` static ELF64); `martel-core-check --ir` checks 5 optimizer/register-allocator invariants on sample functions in `232 µs` (a test, not a proof).
- **Workspace driver (`martel build all -j 8`):** `104,960 µs` warm no-op median (`1,008,057 µs` 1-leaf incremental rebuild median).

### 2. `leash` Compiled Natively by `martel`

- **Binary:** `1,610,339 B` static zero-libc x86-64 ELF64 compiled by `martel-stage2` in `494,251 µs`.
- **Compatibility:** **65/65 (100%)** POSIX compliance matrix + **180/180 (100%)** Bash 5.3 parity suite (associative arrays, namerefs, `mapfile`, `shopt`, `PIPESTATUS`, `trap ERR/RETURN`, process substitution, `[[ ]]`, `(( ))`, brace expansion, ANSI-C quoting) + **12/12** interactive TTY/plugin/`SIGWINCH` tests.
- **Startup latency (`leash -c 'echo ok'`):** `336 µs` median.
- **Memory safety & streaming:** Constant-stack (`O(1)`) tail-looping destructor in `Martel.RtAlloc`; streaming 68 MB pipelines stay under `2 MB` VmHWM (`34,130 µs`).

### 3. `cleanker` Compiled Natively by `martel`

- **Binary:** `492,392 B` static zero-libc x86-64 ELF64 compiled by `martel-stage2` in `167,103 µs`.
- **Formal proofs:** 105 theorems and promised functions audited with `#print axioms` (standard axioms only).
- **Differential parity & speed:** **50/50** differential parity tests pass; full-repository `cleanker dry-run --force` over all 131 `.lean` files (53,298 LOC) completes in `16,118 µs` (`16.1 ms`; up to `1,350×` faster than the Python reference scanner).

### 4. `leanos` Compile-Time Laws, Zero-C ELF64 & KVM E2E

- **Direct zero-C x86-64 ELF64 binaries (`leanos-x86-emit`):** `lean-x86-hello` (`201 B`), `lean-x86-arith` (`219 B`), `lean-x86-stat` (`1,059 B`), `lean-x86-grep` (`980 B`) — zero C, zero `gcc`, zero `libc`.
- **Note on generated C helpers:** `leanos-build` uses Lean-emitted C compiled via `gcc` for PID 1 / service-supervisor helpers (`lean-init`, `lean-svc`, `lean-switch`, `lean-stat`) and the AVX-512 `lean-grep` binary; `martel`, `leash`, `cleanker`, `martel-ir-export-native`, and all four `lean-x86-*` binaries are emitted directly as native x86-64 ELF64 without any C compiler.
- **Host configuration laws:** proven for every accepted host: ports are between 1 and 65535 and no two are the same (`hostValid_ports`), some order starts every service after the ones it needs (`hostValid_order`), and no URL, repository or revision contains `password=`, `token=` or `guard=` in upper or lower case (`hostValid_no_secret`).
- **Negative law tests:** `4/4` invalid host configurations (sealed-cell breach, duplicate mount, mutable path escape, persist path escape) are rejected at compile time by `decide`. The rules behind these four are weaker than their names: a mount, mutable or persist path may be a parent of `/leanos/store`, such as `/leanos` or `/`, and one cell's root may lie inside another's.
- **Headless KVM QEMU E2E:** Minimal VM (`17/17` markers in `0.52 s`) and generic `martel-desktop` profile (`20/20` markers in `0.64 s`, 10 services READY in proved topological DAG order across all 13 dependency edges, atomic Gen 1 → Gen 2 switch and zero-residue rollback).

## Quickstart

### Build the full workspace or any standalone package

```sh
git clone https://github.com/y0usaf/martel.git
cd martel

# Full workspace (all 6 packages)
lake build

# Or build any package completely standalone:
lake -d packages/martel build
lake -d packages/leash build
lake -d packages/cleanker build
lake -d packages/lean-grep build
lake -d packages/tsp build
lake -d packages/leanos build
```

`martel build`, `check` and `env` run only the Lean and the `martel-ir-export` that `martel` itself was built with. They record each one's path and a 64-bit digest of its files (not a cryptographic hash, and not the standard library's `.olean` files), never search `PATH` for them, and stop if the files there have changed. `--lean /path/to/bin/lean` (all three) and `--exporter /path/to/martel-ir-export` (`build`, `check`) name others; the choice is part of the cache key. A cached `.olean`, `.lir` or program is used only if its own digest still matches the one saved with it. A `martel` or a saved record that someone has rewritten is not detected.

```bash
lean --run packages/martel/scripts/TrustTest.lean packages/martel/.lake/build/bin/martel
```

### Read and write raw memory

A program may declare `Posix.load8`, `load16`, `load32` and `load64`, which take an address, and `Posix.store8`, `store16`, `store32` and `store64`, which take an address and a value. Each is one machine load or store of that many bytes, so there is no other width to ask for: `martel` refuses any other name. A load fills the upper bytes of its result with zero and a store writes the value's low bytes. A 2, 4 or 8 byte access is guaranteed to be whole only when its address is a multiple of that size; an unaligned one may be seen half done by another thread, a kernel or a device. Nothing checks the address. They are tested, not proven:

```bash
lean --run packages/martel/scripts/LoadStoreTest.lean packages/martel/.lake/build/bin
```


### Compile a Lean module to a native static ELF64 with `martel`

```sh
# Export LIR1 from compiled .olean files
lake env packages/martel/.lake/build/bin/martel-ir-export \
  --module Cleanker.Main --entry main -o /tmp/cleanker.lir

# Compile LIR1 directly to a static zero-libc x86-64 ELF64 binary
packages/martel/.lake/build/bin/martel lean-build /tmp/cleanker.lir --auto-hooks --deep-stack -o /tmp/cleanker
```

Programs ignore `SIGPIPE`, as with stock Lean, so a write to a closed pipe fails with an error. With `--keep-sigpipe` a program keeps the setting it was started with, as C programs do: by default a closed pipe then ends it silently. With `--deep-stack` it runs on a 1 GiB stack that only takes memory when used; Cleanker needs it for `--strip-tests` on long string literals.

`martel` stops with an error and writes no executable when the program it would emit has more than 2,097,152 functions or 67,108,864 instructions in one function; when a call, tail call, closure, thread start or signal handler gives a function fewer arguments than it takes; or when the functions that raise and lower reference counts are not the ones its lowering writes. The rules are in `packages/martel/Martel/Limits.lean`.

Freed memory goes back to Linux while a program waits. Blocks of up to 512 bytes share 1 KB units with others of their size, blocks of up to 64 KB take whole units, and larger ones are mapped on their own. A freed block goes on a list for its size, which costs the same as before. Two things empty those lists: a sweep before the heap would touch new memory, which makes empty units free for any size, and `poll`. When nothing has happened for 20 ms and at least 16 KB was taken since the last time, `poll` sweeps, gives every empty page back and goes on waiting for the rest of the time. Programs that never call `poll` keep their memory until they end.

`Martel/Semantics/Heap.lean` proves, for the instructions `martel` emits and every input, that a page is only chosen when none of its four units is in use (`emitSpare_computes`, `spare_isSet`), and that a block of `n` units claims exactly those `n` (`emitSpanBits_computes`, `spanBits_isSet`). The rest of the allocator is tested, not proven: `difftest memory`, below, fills random blocks, checks every byte when it frees them, and measures what was given back.

Known limit: an object's reference count has 4 bytes. If a thread raises a count of 4,294,967,295 while other threads run, it wraps to zero and that object is never freed. An 8-byte helper would carry into the object's size field and corrupt it, so the helper stays as it is. Without threads the count wraps too, and there it can free an object that is still in use: `Array.replicate 4294967297 x`, with `x` on the heap, should leave a count of 1. That takes about 32 GiB and we read it from the code, we did not run it. Stock Lean freezes such a count instead; `martel` does not yet.

### Compare `martel` with the stock Lean compiler on random programs

`DiffTest.lean` generates well-typed, terminating programs from fixed seeds, builds each with `martel` and with stock Lean's C backend, and compares stdout, stderr, exit code, crashes and memory growth. `cases` holds the smallest program for each mismatch it has found. `memory` runs a program under a small `ulimit -v` and expects `INTERNAL PANIC: out of memory` and exit status 1 for a failed heap chunk, large block and thread stack. It also checks random blocks byte by byte, with and without threads, and that freed memory goes back to Linux.

```sh
cd packages/martel/scripts
lean DiffTest.lean -c DiffTest.c && leanc -O2 DiffTest.c -o /tmp/difftest
cd ../../..
/tmp/difftest --work /tmp/difftest-work run 0 1000
/tmp/difftest --work /tmp/difftest-work cases packages/martel/scripts/cases
/tmp/difftest --work /tmp/difftest-work memory
/tmp/difftest --work /tmp/difftest-work shrink 526
```

Known differences from stock Lean: `martel` rejects programs that use runtime calls it lacks (for example `Array.swapIfInBounds` and `Float.toString`); it evaluates top-level constants on first use instead of before `main`; it writes stdout unbuffered; `IO.FS.Handle.read` on a pipe may return fewer bytes than asked for before end of file; a file path containing a NUL byte is cut at that byte instead of being refused; child processes get the default `SIGPIPE` action instead of inheriting an ignored one; and starting programs differs in these cases:

- After a `PATH` folder of 4,096 letters or more that is not the last, a command is not also looked for in the current folder.
- Without a `PATH`, a command is looked for in `/bin` and `/usr/bin`. Stock Lean uses the list built into the C library, which some systems extend.
- Stock Lean ignores what follows a NUL byte in a command name. Here a `/` after it still turns off the search in `PATH`, and its letters still count towards the 4,096. In the message of a failed start, a command or folder name is printed whole instead of up to the NUL byte.
- In stock Lean a failed start prints once more what the program had written to stdout but not flushed, unless the child's stdout is discarded. Here it does not.
- A failed start whose stderr is a closed pipe ends with 141 instead of 255, because of `SIGPIPE`.
- When a start fails because too many files are open or no process can be made, the pipes made for it are closed; stock Lean leaves them open.
- In a program started with stdin, stdout and stderr all closed, starting programs works; stock Lean's child aborts with 134.

### Check register assignment against the meaning of `martel`'s instructions

`Martel/Semantics/` defines what `martel`'s internal instructions do. `Martel/RegCheck.lean` checks the register assignment of every function in every build; a rejection stops the build and names the function. `AllocationPreservesBehaviour` in `Martel/Semantics/Allocation.lean` states what an accepted assignment guarantees: anything a program can do with its assigned registers and spill slots, it could also do with unlimited registers, unless the unlimited version can hit an error such as an undefined read, which is covered only up to that point. `Martel/Semantics/Preserve/` proves it, as `allocation_preserves_behaviour`. **`martel`'s register assignment step is proved, assuming its instruction definitions and clobber list are right.** This covers register assignment only, not the choices made while emitting machine code, and no other part of `martel`.

**Function calls have a proof of their own.** For martel's internal programs, after lowering and optimization, we proved in Lean that the modelled call sequences keep the program's meaning up to any undefined step, and that martel emits those sequences, checked one site at a time (`calls_preserve_behaviour` in `Martel/Semantics/Calls/Proven.lean`). It covers programs that meet `Supported` in `Statement.lean` there. A build enforces that condition's size limits and counting functions, which is proven; nothing proves that it enforces the rest. Lean's kernel has checked the whole of `Supported` only on small examples; for the five real programs it was tried on, the evidence is a test tool that found they meet it. A call through a function address with too few arguments is an undefined step, so the proof says nothing about what a program does after one. Not covered: Lean-to-internal translation, two emit shortcuts (jumping to an earlier identical return, and reusing a value still in register 0), linking, ordinary instruction bytes, signal handlers, the runtime's own memory and thread routines, and anything after the first thread starts.

**Threads are not covered.** `.spawnThread` counts as stuck, so the statement says nothing about a program after its first thread. That affects `lean-grep`'s search, `martel`'s own build driver, and `leash` at `Leash/Render.lean:461`.

How much the two statements settle is proven for every program, in `Martel/Semantics/Calls/OneResult.lean`. All of it is about runs that get the same answers from the system, where no run of the unlimited version with those answers can hit an error:
- `allocations_open_only_in_placement`: any two register assignments that keep the statement's promise give the same behaviour. The one thing left open is where stack frames are placed and what old bytes they contain.
- `calls_open_only_in_placement`: the same for any two ways of compiling calls that keep `CallsPreserved`, which additionally leaves open what is in the result register when a program returns no value. `calls_one_result` gives one result outright for a program whose own meaning has only one.
- `helpers_one_result`: any two descriptions of the reference-count helpers that match what `martel` emits stand for the same bytes.
- `machine_goes_on`: every partial run of the compiled code goes on to an ending or runs forever, so there is always a behaviour to compare.

`accepted_narrow` in `Martel/Semantics/Rejected.lean` proves that no accepted function has 2^32 registers or more, which an earlier version of the checker allowed. `spill_across_call_runs` in `Sanity.lean` shows that the checker accepts a program that keeps a value in a spill slot across a call.

The statement and everything it depends on are frozen. `martel check` fails and names the file if one of the files in `Martel/Frozen.lean` no longer matches its sha256. It also fails if the statement reaches a definition, or imports a file, that is not on that list. There is no option to skip this. To change a frozen file on purpose, update its hash in `Martel/Frozen.lean` in a commit of its own.

`martel-semantics` runs a `.lir` file by that definition, with an unlimited set of registers or with the assigned ones (`--allocated`). `selftest` compares the endings with real binaries and checks that corrupted assignments are rejected.

```sh
packages/martel/.lake/build/bin/martel-semantics selftest /tmp/semantics-test
/tmp/difftest --work /tmp/difftest-work semantics packages/martel/.lake/build/bin/martel-semantics 0 1000
```

### Compare `leash` with Bash on bytes and stdin

```sh
lake env lean --run packages/leash/scripts/Parity.lean /path/to/leash
```

`WordCompare.lean` makes random words from literals, quotes, variables, defaults, operators such as `%`, `/`, `^` and `@Q`, `~`, `$@`, arrays and `$( )` under several values of `IFS`, and compares the arguments, loop items, array elements and assigned values they become. Add `blanks` to keep `IFS` at its usual value.

```sh
lake env lean --run packages/leash/scripts/WordCompare.lean /path/to/leash bash /tmp 40000 1
```

About 1 word in 250 still differs, or 1 in 550 with `blanks`. The kinds seen:

- **A list inside a default:** when an unquoted default or alternative contains `$@` or an array, Bash drops separators at its edges (`${v:+"$@" }c` joins `c` to the last argument), and with an unusual `IFS` it may not split the rest. `leash` splits it like any other default.
- **An unquoted list that starts with a blank, with `IFS` holding both blanks and other characters:** Bash counts the blank and the separator after it as one, although it gives an empty argument for the same text in a plain variable. `leash` gives the empty argument for both.
- **An empty quoted list beside a default:** `"${x-"$@"}$@"` without parameters is one empty argument in Bash and none in `leash`.
- **`:-` and `:+` on a list whose only elements are empty:** `leash` counts the list as empty. Bash does not with an empty `IFS` or, for some forms, in an assignment.
- **`~:` in a default:** Bash treats what follows it as plain text.
- **`"${@%x}${*%x}"`:** with operators or slices of `@` and `*` in the same quotes, Bash also splits the `*` part. `leash` keeps it whole.
- **An empty `IFS`:** Bash makes one argument of an unquoted `${a[@]%x}`, `${a[@]#x}` or `${!a[*]}`. `leash` keeps the elements apart.
- **`${a[n+=1]@A}` and `${a[n+=1]@a}`:** Bash evaluates the subscript twice, `leash` once.

Differences the random words do not reach:

- **An unusual `IFS`:** in `[[ ]]`, Bash joins `"${@%x}"` with spaces, and `leash` with the first `IFS` character, as both do in an assignment. In a here-document Bash joins `$*` with spaces, and `leash` with the first `IFS` character.
- **Letters outside ASCII:** `^`, `,`, `@U`, `@L` and `@u` leave them as they are.
- **`~user`** is looked up in `/etc/passwd` only. `~1`, `~+1` and `~-1` (the directory stack) are not expanded.
- **`${x@P}`:** `\!` and `\#` are always 1, and `\V` gives `5.3`. `${a[@]@K}` and `${a[@]@k}` are refused when they run.
- **`echo -e` and `$'...'`:** `\U` with a number above `10FFFF`, which is no character, gives a zero byte.
- **Text of a function and of `$BASH_COMMAND`:** Bash prints functions and commands laid out afresh, `leash` as they were written. In a `DEBUG` trap, `for ((...))` gives the whole loop instead of its three parts.
- **`set -u`:** `${#z[@]}` after `declare -a z` is an error in Bash and 0 in `leash`.
- **`set -e` with an `ERR` trap:** when `eval` ends the script, the trap runs twice.
- **Programs that are missing from `PATH`:** `ls`, `cat`, `tail`, `wc`, `grep`, `find`, `stat`, `env` and `expr` still work in their built-in form, where Bash reports 127.
- **`wc` on a here-string or here-document:** the columns are narrower, as for a file.
- **Signals ignored when the shell starts:** `leash` can still trap them, and `trap` does not list them.
- **`set -x`:** no lines for `for`, `case`, `[[ ]]`, `(( ))`, arrays and assignments before a command, and one `+` at every depth.
- **`hash`** keeps no table, so `hash -t` also finds programs that were not used before. `complete -p` leaves out `-o`.
- **`$GROUPS`** is empty, and `$BASH_SUBSHELL` is one too low in `{ ( ... ); } &`.
- **A syntax error inside `$( )`:** Bash refuses the whole line, `leash` gives that substitution status 2 and goes on.
- **`DEBUG` traps:** with `set -e`, a trap that ends in a failure does not end the script. The trap does not run for the commands of an `ERR` trap, and with `set -T` its first run in a function shows the line of the call.
- **`declare -x a[0]=1`** does not mark the array for export, and `declare -r a[0]=1` sets the element, where Bash refuses.
- **Programs that cannot run:** a damaged program or a missing interpreter gives 255 instead of 126.

Refused with an error, though Bash accepts them:

- `;&` and `;;&` in `case`, `{name}> file`, `coproc`, `select`, a `case` with bare `x)` patterns inside `$( )`, `[[ x =~ [ ]]`, `for` with `{ }` in place of `do` and `done`, and `${!r%x}` and other operators that change text when `r` is a reference made by `declare -n`.
- `umask` with letters, `set -h`, `-b`, `-m`, `-k`, `-n`, `-t`, `-v`, `-B`, `-H`, `-o posix` and `-o vi`, `fc`, `logout`, `suspend`, `help NAME`, `enable -n`, `hash -p` and `-l`, `compgen` other than `-W`, and `complete` other than `-F` and `-W`. Lists for `-W` must be plain words.
- `shopt` names other than `dotglob`, `extglob`, `failglob`, `globstar`, `inherit_errexit`, `nocaseglob`, `nocasematch`, `nullglob` and `pipefail`. `lastpipe` and `expand_aliases` are the ones scripts use.

### Compare the `tsp` encoder with Tern's Python SDK

```sh
lake -d packages/tsp env lean --run packages/tsp/scripts/Oracle.lean /path/to/tern/sdk/python/src
```

### What Cleanker promises

For every file whose contents it decides to replace:

1. **What a comment is** is written in `Cleanker/Meaning.lean`, separately from the code that finds them. A file is read from the start. At each position a fixed list of rules is tried and the first that fits says whether the next piece is code, protected text (a string, a character, a heredoc, a first `#!` line) or a comment. `Cleanker/Policy.lean` says which markers each language uses. There is proof that every file has exactly one such reading, and the code that runs returns it.
2. **Only comments go, and protected text stays byte for byte.** `Kept` in `Laws.lean` says what may happen between the old file and the new one, reading from the start (`strings_are_kept`):
   - A piece that is cut is replaced by nothing, or by `pass` for a Python docstring. Blanks may be added there.
   - A blank outside protected text may go, and a blank may be added in front of a byte outside protected text.
   - Every other byte is copied, in the same order. So blanks, blank lines and line ends inside a string stay, and nothing is added inside it.

   For every language except HTML, Python and TSX, no cut touches a string, so each string is in the new file whole (`each_string_is_kept`). A new file from which any protected run of bytes is missing breaks the promise (`changing_a_string_fails`). For those three languages, see below. Leaving all blanks aside, the new text is the old text minus the cuts (`only_cuts_change_text`).
3. **Every removable comment goes,** apart from those `Directives.lean` says to keep, for every language except HTML, Python and TSX (`exactly_the_comments`). A Cleanker that changes nothing breaks this (`doing_nothing_fails`).
4. **No skipping without cause.** A file that needs cleaning is only refused as risky if cleaning it would change its code brackets or empty a JSX container (`Danger` in `Clean.lean`).
5. **One result.** Any two results the promise allows have the same lines, except for how many blank lines there are outside protected text (`one_result_up_to_loose_blank_lines`).
6. **A save never leaves half a file.** `CleankerSavesBatchesSafely` in `Batch.lean`: the original stays until a complete new copy is written, flushed and the original read again unchanged. Then the copy takes its name, with the same owner, group and permissions. A file that cannot be saved is named and the exit code is 1. Symlinks are skipped; read-only and hard-linked files and files with extended attributes are refused. `Kernel.lean`, which turns each step into a system call, is tested, not proven; the calls it makes to Linux are listed in `packages/cleanker/scripts/Trusted.lean`, each with what it assumes, and `martel check` keeps that list from growing unnoticed.

A killed run can leave temporary files called `.cleanker-<run>-<number>`. Each run keeps a locked list of its folders in `$XDG_STATE_HOME/cleanker`; the next `clean` removes the files of runs that are no longer alive. This is tested, not proven.

What it does not promise:

- The marker tables, the pattern matcher behind the keep list, the Python docstring finder and the search for HTML and TSX regions are not proven right. They are on the gap list.
- A second run can find more. In JavaScript, removing a comment in front of `#!` turns that into a first line, which changes how the rest reads (`second_run_can_find_more`). Removing a Python docstring can make the next string the docstring.
- In HTML, Python and TSX some cuts are found by other means, and nothing proves that those cuts stay out of strings. In HTML one kind does not: a CSS comment in a `<style>` written inside a JavaScript string is cut (`html_can_cut_inside_a_script_string`). A Python docstring is itself a string that is cut on purpose. Protected text that no cut touches is kept byte for byte there too.
- In HTML, protected text inside `<script>` and `<style>` means the strings of JavaScript and CSS. Text in `<pre>` or `<textarea>`, and text between JSX tags, does not count as protected.
- A comment on the opening line of a heredoc (`cat <<E # c`) is not removed: everything from `<<` to the end marker counts as protected text.
- `--strip-tests`, Markdown removal and formatters are not covered. `--format` runs a formatter on the file after the save, outside the saver: the promise ends before it. A formatter that fails is named with its file and the program exits 1. So is the `test` command, which checks that a formatter found on PATH can be run, when it is not on PATH itself. A formatter that is not found is skipped.
- It is assumed that Linux and the disk do what they report, and that nobody changes the file between the last check and the rename.

### What Leash's arithmetic promises

This covers `+ - * / %`, unary `+` and `-`, and `+= -= *= /= %=` inside `$(( ))`, `(( ))`, `let`, subscripts and every other place that evaluates an arithmetic expression.

The rules are in `Leash/ArithRules.lean`, in ordinary whole numbers and without using the code that computes them:

- `+ - *` give the one number from -2^63 to 2^63-1 that equals the true result modulo 2^64.
- For `a / b` and `a % b` there are `q` and `r` with `a = b * q + r`, `r` closer to zero than `b`, and `r` either 0 or with the sign of `a`. So `/` rounds toward zero. `%` gives `r`, and `/` gives `q` wrapped like the others. Only the smallest number divided by -1 needs that wrap, and gives itself. Anything `% -1` is 0.
- `/` and `%` by zero have no answer, only the error `division by zero`.

`exactly_one` proves there is exactly one answer for every pair of operands in the 64-bit range, except for division by zero. Every value the parser handles has type `Num`, a number with proof that it is in that range, so the code cannot pass any other.

`Follows` in `Leash/ShellArith.lean` says which tokens are the operands of which operator, in which order, and that these operators group from the left. The functions that run (`pAddT`, `pMulT`, `pUnaryF`, `applyAssignOp`, up to `evalArithAt`) return their result with proof that it follows this. In a part that Bash skips, such as `0 && 1/0`, division by zero is not an error and no value is promised. `one_value` in `Leash/ArithLaws.lean` proves that the same tokens cannot have two different values.

When an expression fails, the result is the error together with the variables as they were at that moment, so `a=1; echo $(((a=5) + 1/0))` leaves `a` at 5, as in Bash. `Follows` says which variables those are for every way to fail:

- An operator that fails (`/` or `%` by zero, a negative exponent, a missing `)` or `:`) keeps everything its operands changed.
- If an operand fails, its variables are passed on unchanged and nothing to its right runs.
- An assignment that fails does not change its own target: `a /= 0` leaves `a` alone, and `a += (a=7) + 1/0` leaves it at 7. The same goes for a readonly variable, which ends the expression.
- Text that is not a number or an operator fails where it is reached, so `a=5, 08` keeps the 5.

`one_outcome` proves that the same tokens cannot give two different results, whether they succeed or fail: neither the value, nor the error, nor the variables. `evalArithIn_only` says the same of `evalArithIn`, the function the shell calls: whatever result the rules allow for a text is the one it returns.

The parser counts its steps and would answer `arithmetic expression too complex` if they ran out. `Follows` allows that answer only at zero steps left, and `Follows.never_cut` proves that the number it starts with is always enough, so that answer never comes out and the evaluator cannot refuse an expression that way.

`evalArithInt_keeps` in `Leash/Eval.lean` proves that the shell stores the variables of a failed expression in the same way as those of one that succeeds.

What it does not promise:

- Turning text into tokens and numbers, and reading variables and array elements. `++` and `--` count as reading.
- What the comparison, logical, bitwise, shift and `**` operators compute, and that the order of precedence is Bash's. `Follows` names the code's own function or repeats its order for these, so an error there would be in both. `martel check` still counts their helpers as covered, because only promised functions call them.
- What happens around the evaluator in `Leash/Eval.lean`: how a variable is stored, `+=` on a `declare -i` variable, the separate `expr` command, and that every place which evaluates an expression goes on with the variables it gets back. That last part is tested, not proven.

To compare random expressions with Bash:

```sh
lake env lean --run packages/leash/scripts/ArithCompare.lean bash /path/to/leash /tmp 250000
```

To compare the other places that evaluate arithmetic, such as subscripts, `${x:off:len}`, `for (( ))` and `declare -i`, with 1,000 random cases each (1 is the seed):

```sh
lake env lean --run packages/leash/scripts/ArithCompare.lean bash /path/to/leash /tmp 1000 1 places
```

### What Leash's `>` and `>>` promise

This covers how the target of `>`, `>>`, `>|`, `2>`, `&>`, `&>>` is opened, `2>&1` and `>&2`, what a builtin then writes, and its exit status.

The rules are in `Leash/FileRules.lean`. They speak of a list of events: looked at a path, asked to open it, joined one stream to the other, started the command, asked to write and how much was taken. `Allowed` says which lists, with which exit status, are right for a command:

- The target must be exactly one name. No name, or several, opens nothing.
- `>` asks to create or empty, `>>` to create or append, and neither asks for anything else. A new file is always asked for with permissions 666; the system applies the umask.
- Under `set -C`, `>` looks first. A regular file is refused without opening it. A missing one is asked for as "must be new", so a file that appears in between is not lost. Anything else, such as `/dev/null`, is opened without creating or emptying, and looked at again.
- Redirects happen from left to right, so `> f 2>&1` and `2>&1 > f` differ. The first that fails ends it: the command does not start, and the status is 1.
- A builtin's output is one list of pieces, each marked out or err, written once and in that order. After a failed write nothing more goes to that stream. If output failed, the status is not 0.

`exactly_one` proves that for every behaviour of the system there is exactly one right list and status. `replace_result` and the theorems around it say what the files then hold, and `r1` to `r6` prove that six bad outcomes are refused, among them emptying a file and then reporting success without running the command.

The functions are in `Leash/Redirect.lean`: `openOne`, `openAll`, `run`, `writeAll`, `sayAll` and `emit`. They take the system calls as arguments. `run_allowed` and `emit_runs` prove that they do what the rules say when the calls are the ones of a logged system, which may answer anything. The shell calls the same functions with the real ones, from `applyRedirsLoop` and `emitRes` in `Leash/Eval.lean`; there is no second copy.

**Trusted, not proven:** the step from the logged calls to the real ones. That is:

- `redirOpen`, `openHigh` and `writeOut`, and the short functions `applyRedirsLoop` passes in, do what their names say, report every failure, and do nothing else to files. If a write is cut short by an error, it counts as failed, although a part may be in the file.
- Lean's file handles ask for 666. Every request the shell makes carries that number in its type, and `modeFor_asks` proves that the right kind of open is chosen, but the call that creates the file has no place to pass the number; the runtime fills it in.
- The parser's `>` or `>>`, the words after expansion and `set -C` reach the proven functions unchanged, and a builtin hands its output to `emitRes` once.

**Tested only**, by `scripts/Parity.lean`:

- What files hold after a group, a function or another program has written to them, two redirects to one file, and failed writes to the error stream.
- `<`, `<>`, here-documents and descriptors above 2. `3> f` goes through the same functions, but the rules treat it as output.
- The status when a target cannot be expanded, as in `> ${x?gone}` or `> $((1/0))`. It is not always 1, and `run` leaves it out by name (`excused`).
- The status of a failed write for `command`, `complete`, `help`, `jobs`, `kill`, `popd` and `pushd` (0, as in Bash) and `env`, `expr`, `grep` and `ls` (their own numbers).

### Check one exact executable

`OutputCheck/` follows three small executables built by `martel` one machine instruction at a time: `true`, `line` and `rule`. For each of them this holds:

> This exact file, run with these exact arguments, is proven to make exactly these system calls and exit 0, provided the processor and Linux behave as the proof assumes.

The files' bytes are part of the theorems `tiny_runs`, `line_runs` and `rule_runs`. Each covers one run, with the program started under the name `p`: `rule` with the one argument `ab`, the other two with none. What the proof assumes of the processor and Linux is in `OutputCheck/Sem.lean`: the meaning of each instruction, and `World.Linux`. The checker can accept only one ending, one list of system calls and one path for a file, whatever number of steps it is given (`acceptsTrace_one_result`), and two files accepted with the same claim do the same on every allowed Linux (`accepted_alike`). Whether the meanings in `OutputCheck/Sem.lean` match a real processor is assumed, not proven.

```sh
lake build OutputCheck
lake exe output-check rule FILE
```

The second command says whether FILE has the bytes the proof is about. A plain `lake build` in the repository root builds the proofs too. `martel check` does not.

Not covered:
- Other arguments.
- A full disk, closed output, or running out of memory.
- A file swapped after `output-check` has read it.
- A processor with Intel's FRED. The proof doesn't rely on the register FRED leaves alone, but nobody has run the files on one.
- Any other program. This says nothing about `martel` itself or about the installed tools.

### Check that the code that runs carries its promises

`martel check` runs `packages/martel/scripts/Promises.lean` once per package. It starts at the real `main` of each program (and at every `@[export]`), follows every call that can run (types, statements and proofs are skipped, because they never do), and asks of each definition of ours that it reaches for one of these:

- **A promise in its type:** the result type contains `{x // P x}` and `P` mentions `x`, or it is `Decidable P`.
- **A theorem beside it:** in the same file, the conclusion mentions that same definition applied to something the theorem holds for in general, and the proof is not just `rfl`. A proof put together only from `rfl` does not count either, whether by a tuple, a lambda, `And.intro`, unfolding or another theorem's name. Each half of an `∧` is judged on its own, so a real half does not vouch for a restated one.
- **Cover from its callers:** every caller is in the same file and has a promise.
- **A written reason:** `unproven Some.name | why` or `module Some.Module | why` in the package's `scripts/Reasons.lean`. This is refused for anything that writes, deletes, starts a program or calls the operating system directly, itself or through what it calls.
- **A line in `scripts/Gaps.lean`:** what was unproven when the check was introduced. A line that is no longer needed fails the check, and so does a line added after the file was first committed.

`sorry`, a new axiom, `partial`, `unsafe`, `implemented_by` and `extern` each need their own line, for example `extern Posix.read | why`.

The same check keeps the imports in order: `scripts/Layers.lean` lists the package's modules from the bottom layer to the top. A module may import only from its own layer or a lower one, and every module a program loads must be listed.

What broke this rule when it was introduced is in `scripts/ShapeGaps.lean`, which can also only shrink.

What it cannot catch:

- A promise that is true but says little, or that only repeats the code. A person has to read the promises.
- A theorem that needs so much to be true first that it never applies.
- A listed gap whose code changed. That is allowed, but the check prints the unproven functions whose text differs from where the branch left `origin/main`, so a person can review them. It compares text only: it does not show a function whose meaning changed because of something it uses.
- Which parsers and core logic other tools rely on, and which code handles secrets. It only recognises writing, deleting, starting programs and direct system calls.
- Code no program reaches, bugs in Lean itself, in `martel` or in the operating system.
- A module moved to another layer to let an import through. A person has to read changes to the layer list.
- Growth of a gap list when the Git history is missing, or when it happens inside a merge commit.

### Build OS images & run all 7 verification gates

```sh
# Requires gcc, busybox (in PATH or LEANOS_BUSYBOX), and a Linux bzImage (in /boot or LEANOS_KERNEL) for Gate 6
LEANOS_BUSYBOX=/path/to/busybox lake exe leanos-build
LEANOS_KERNEL=/path/to/bzImage lake exe leanos-check
```

`lake exe leanos-check` enforces all 7 gates:
- **Gate 0:** Package boundaries (6/6 standalone builds, 0 cross-package imports, 0 `Leash.`/`LeanOS.` refs in `martel`, 7/7 identical `lean-toolchain` and strict `leanOptions`).
- **Gate 1:** Hard repo purity (`git ls-files` allowlist, 0 comments, 0 forbidden tokens, 0 `partial` in `leash`).
- **Gate 2:** Axiom audit across all 7 axiom scripts (844 declarations across `leash`, `leanos`, `lean-grep`, `cleanker` and `tsp`; `martel check` audits the 4 in `martel`; standard axioms only).
- **Gate 3:** 4/4 negative compile-time law tests rejected by `decide`.
- **Gate 4:** 4/4 zero-C static x86-64 ELF64 host execution tests.
- **Gate 5:** Pure-Lean `leash` CLI, streaming, memory-safety, NDJSON `--json`, and `--sandbox` E2E tests.
- **Gate 6:** Headless KVM QEMU E2E for minimal and `martel-desktop` profiles.
