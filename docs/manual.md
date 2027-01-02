# Manyan manual

Manyan checks TLA+ specifications the way TLC does: it reads a module and a
model configuration, explores every reachable state breadth-first, and
prints what TLC 1.8.0 prints. What Manyan accepts and what it must print are
defined by [the Manyan TLA+ Standard](standards/tla2.md), [the Output
Specification](standards/output.md) and, for `-typecheck`, [the Type
Annotation Standard](standards/types.md); this manual covers how to run it.

## Building

```sh
make            # builds ./manyan from manyan-cli.c, manyan.c and manyan-std.c; needs a C11 compiler
make install    # installs bin/manyan, lib/libmanyan and include/manyan.h, manyan-std.h under PREFIX (/usr/local)
```

`make` builds Manyan instrumented, runs the conformance suite with it, and
builds it again with the profile; the result is 10 to 25% faster than a
plain `-O2` build. It needs python3 to run the suite and, with clang,
`llvm-profdata` (Xcode has it); without them, it builds Manyan plain.

Manyan is one C file with no dependencies beyond the C library and POSIX
(`fork`, `mmap` for workers).

On Windows it builds with Cygwin, as the releases do, or natively with
MinGW-w64 GCC (`make` in an MSYS2 MINGW64 shell; the Rust crates for
`x86_64-pc-windows-gnu`). Natively it cannot fork: a check has one worker,
whatever `-workers` says; `-metadir` keeps the states in memory, as with
Cygwin; and `CSVRead`'s delimiter is a regular expression of characters,
`.`, `[...]` and escapes, each perhaps followed by `*`, `+` or `?`, with no
groups, alternatives or counts.

The one-line install is `curl -fsSL https://manyan.julin.ai/install.sh | sh`,
which puts the release binary in `~/.local/bin` on macOS and Linux.
`pip install manyan` installs the executable a release ships, onto the
PATH; `python/wheel.py` packs it. `npm install @soasme/manyan` is Manyan compiled
to WebAssembly with Emscripten (`make wasm`), which runs in a browser or
Node.js on files given in memory: one worker, as WebAssembly cannot fork,
and no `IOExec` (javascript/README.md). The
[playground](https://manyan.julin.ai/playground/) runs it, built from main. For
Rust, `crates/` provides `manyan` and `manyan-sys` on crates.io, building
`manyan.c` and `manyan-std.c` from source (`make test-rust`).

`manyan-sem`, the reference semantics `-strict` follows, is built from
`lean/` with [elan](https://github.com/leanprover/elan): `lake build` at
the repository's root gives `.lake/build/bin/manyan-sem` and checks the
proofs. Releases carry it for Linux (x86-64) and macOS (arm64), and the
same code is the Lean library Manyanlib (lean/README.md).

## Running

```sh
manyan [-config FILE] [-deadlock] [-workers N|auto] [-dump dot FILE] SPEC
manyan -simulate [num=N][,file=FILE] [-depth D] [-seed S] [-aril A] [-config FILE] [-deadlock] SPEC
manyan -generate [num=N][,file=FILE] [-depth D] [-seed S] [-aril A] [-config FILE] [-deadlock] SPEC
```

`SPEC` is the root module, with or without `.tla`. Modules it extends or
instantiates are read from the same directory; the standard modules
(Naturals, Integers, Reals, Sequences, FiniteSets, TLC, Bags,
Randomization, RealTime, Toolbox, TLCExt, Json) are built in. A module of
CommunityModules beside the spec gets the operators TLC computes in Java
for it; [std.md](std.md) lists them.

A spec reaches the machine it is checked on only with `-allow-io`: without
it, `IOExec`, `IOEnvExec` and `IOEnv`, and the operators of IOUtils, Json
and CSV that read or write a file, fail (exit 75), so checking a spec you
did not write cannot run a program or touch your files. TLC with
CommunityModules on its class path always lets them; `-dumpTrace` writes
its file without it. The bindings take it as `allow_io` (C's
`ManyanOptions`, Python's `check`, Rust's `Options`) or in the command
line (Python's `run`, JavaScript's `run` and `Model.load`, whose files are
those given, read and written in memory).

| option | meaning |
|---|---|
| `-config FILE` | the model configuration; `SPEC.cfg` by default |
| `-deadlock` | do not report deadlock, as TLC's `-deadlock` |
| `-workers N` | expand states with N processes; `auto` uses one per core |
| `-coordinator PORT` | take workers on other machines that join on PORT, `manyan -join HOST:PORT [-workers N]`, and wait for the first ([Workers on other machines](#workers-on-other-machines)) |
| `-jit` | compile the check as it runs, as [jit.md](jit.md) says: where each action lowers to packed states, the search runs on them as code built once the check has run 0.2 s; otherwise, once the check has run about twice as long as compiling would take, compile the checks, guards and actions to native code with the system's C compiler (`cc`, or `MANYAN_JIT_CC`), the check going on meanwhile, and load it, in the workers too; the same report, faster where they dominate, and a short check compiles nothing. Without a compiler, or on Windows without Cygwin and WebAssembly, Manyan warns and checks as without it |
| `-jit-check` | `-jit`, with each step run by the code and by the engine's own functions, and compared: a lowered action's successors in order, their fingerprints and invariants, Init's states, and what the JIT's code computes for an action's successors, guards and invariants. A difference stops the check with exit 255, naming the action, what differs, both results and the state. A test tool, slower than `-jit` |
| `-dump dot FILE` | write the state graph to `FILE.dot` (FILE if it ends in `.dot`) in Graphviz dot format, as TLC does, with one worker; `-dump dot,actionlabels FILE` labels each step with its action, `colorize` colours it by its action and adds a legend, `constrained` also draws the successors a constraint discards, and `snapshot` copies the graph to `FILE_snapshot.dot` |
| `-dump FILE` | write each state found to `FILE.dump` (FILE if it ends in `.dump`), `State N:` and the state as a trace prints it, numbered in the order written, as TLC does, with one worker; with temporal properties each state again after its successors |
| `-simulate [num=N]` | check N random behaviors (no limit by default) instead of every state; N below 1 is 1, as TLC's. With `-workers W`, as TLC's, each of W workers generates N from a seed of its own, N×W in all, which one process does in turn |
| `-generate` | simulate, building each successor by random choices instead of all of an action's successors, as TLC's `-generate`; takes `-simulate`'s `num=` and `file=` |
| `-simulate stats=basic` | also write `SPEC_actions.dot`, a graph of the actions, each edge weighted by how often a behavior took that step, or dotted where none did, as TLC does; a run with an error counts the behaviors up to it. `stats=full` is not supported |
| `-simulate file=FILE` | also write each behavior that ends without an error to `FILE_0_N`, a module defining its states `STATE_1`, `STATE_2`, ..., each after a comment naming its action, as TLC does |
| `-depth D` | the length of each random behavior, in steps (100); 0 or below, the initial state alone; -1 (or 2147483647) no bound, an error then reported with its state alone, as TLC keeps no behavior |
| `-seed S`, `-aril A` | choose the random behaviors, as TLC's options do |
| `-symbolic` | experimental: check behaviors of up to `-length` steps with a SAT solver instead of enumerating states, as Apalache does (see [Symbolic checking](#symbolic-checking-experimental)) |
| `-length N` | the steps of the behaviors searched: with `-symbolic`, the steps in a behavior (10); otherwise (not `-simulate`) explore behaviors of at most N steps, report a violation only within them, and say in the summary that the search was bounded (see [Bounded search](#bounded-search)) |
| `-cinit C` | symbolic checking: the operator that chooses the constants the configuration leaves, as Apalache's `--cinit` |
| `-max-error N` | symbolic checking: the invariant violations to find (1), as Apalache's `--max-error`: those the configuration's `VIEW` tells apart |
| `-run-dir DIR` | write each counterexample to `DIR` in ITF, as Apalache's `--run-dir`, from any search: the state graph, `-workers`, `-jit`, `-simulate`, `-symbolic` (see [Counterexamples in ITF](#counterexamples-in-itf)) |
| `-typecheck` | experimental: check the module's types as Apalache's `apalache-mc typecheck` does, without a configuration (see [Type checking](#type-checking-experimental)) |
| `-lint` | check syntax, semantics, levels and warnings as SANY does, without a configuration or model checking (exits 0 on success, 150 on error); with `-strict`, also warn where a specification may not be [machine closed](#machine-closure--strict--lint) |
| `-fmt` | format the module to standard output in one canonical layout, preserving comments, proofs and meaning (exits 0 on success, 150 on parse error) |
| `-allow-io` | let the spec run programs, read the environment, and read and write files, through CommunityModules' IOUtils, Json and CSV, as TLC does with them on its class path |
| `-vacuity` | after a check that finds no error, warn of what may have passed for want of anything to check ([Vacuity](#vacuity--vacuity)) |
| `-version`, `--version` | print the version and exit |
| `-nowarning` | turn off TLC's warnings, such as that of an EXCEPT outside the domain |
| `-strict` | where TLC's answer is not TLA⁺'s, give TLA⁺'s, as `manyan-sem` decides it ([TLA⁺ or TLC](#tla-or-tlc--strict)); without it, TLC's |
| `-minimize` | print a shortest counterexample to a temporal property, not TLC's first: the fewest states of prefix and loop over all properties, with, for each `WF` and `SF` conjunct, whether its action is taken in the loop or why it need not be. The search runs after the state space is explored, so no earlier finite counterexample stops the run. Not with `-simulate`, `-symbolic` or `-dfid`; with `SYMMETRY`, `VIEW` or past its limits (more than 12 temporal subformulas in a negated property, or a product too large) it warns and TLC's counterexample follows |
| `-messagesAsErrors CODES` | as TLC's: make the warnings of these message codes, comma-separated, errors, `-nowarning` or not. TLC stops as it starts, with `Error:` and the warning (exit 255); an EXCEPT outside the domain (2144) is an error where it is evaluated; the warnings after a stuttering counterexample (2257, 2259) are an exception (exit 1); SANY's, as 4800 of two extended modules' definitions alike, are printed as `Warning treated as error:`, and the parse fails (exit 150) |
| `-suppressMessages CODES` | as TLC's: print no warning of these message codes, comma-separated, TLC's or SANY's (as 4800, which then is not counted either). TLC refuses a code of a SANY error, `-nowarning` beside it, and a code also given to `-messagesAsErrors`. A suppressed warning still counts as printed, so the next has no line on `-nowarning`. TLC also hides any other message of these codes; Manyan only its warnings |
| `-continue` | go on after a violated invariant or action property, as TLC does: each new state's first violated invariant and each step's violated action property is reported, and the search ends with `No error has been found.`; a simulation ends the behavior and exits 255 at the end |
| `-dfid N` | search depth-first, as TLC's iterative deepening: from the initial states to depth 2, then 3, and so on up to N, each iteration expanding again the states it meets above the depth it found them at, and printing TLC's `Starting level L:` with the counts so far. Its counts are of the states each iteration generates; a trace is the search's stack, its states labeled `State n:` (an invariant's `State n: `). As TLC, it ends with `No error has been found.` only once an iteration finds no state deeper, checks no temporal property, and takes one worker; nor does it apply the `ALIAS` or check `POSTCONDITION`s. `-dump` writes, as TLC does, every step each iteration takes, so a dot graph repeats its edges, unlabelled. `-checkpoint` is accepted with a warning and writes none; not with `-recover` |
| `-terse` | print a value TLC keeps unevaluated as it is written, as TLC does: `SUBSET S`, `[S -> T]`, `[a: S]`, `(S \X T)`, `UNION(S)`, `{x \in S : <expression ...> }`, `\cup`, `\cap` and `\` of such sets, and a function TLC keeps lazy, as `[x \in S \|-> <expression ...>]`; in `Print`, an `Assert`'s message and a trace's states. A set or function TLC computes prints in full |
| `-view` | print each state an error reports as the value of the configuration's `VIEW`, as TLC does: a tuple as long as the constants and variables the VIEW uses as `/\ name = value` lines, its values paired with them in the order of the state, one constant first |
| `-Dk=v` | set Java's system property `k`, which `TLCGet("-Dk")` reads, as `java -Dk=v` does; `-Dtlc2.tool.impl.Tool.cdot=true` turns on TLC's incomplete action composition `A \cdot B`; `-DTLA-Library=DIR:DIR` names the directories, `;`-separated on Windows, where a module not beside the spec is looked for, in order, before the standard modules, as TLC's; a `.jar` or `.zip` among them is looked in as a directory, its top-level files only, as TLC finds a jar's on its class path, so `CommunityModules-deps.jar` needs no unzipping |
| `-stack N` | let expressions nest and definitions call at most N deep, and report TLC's `StackOverflowError` past that (exit 255 while parsing, 75 while evaluating); TLC's own depth depends on its Java stack. Without it calls go 5000 deep and parsing as deep as the C stack goes; either stops with the same error short of the stack's end, on a library caller's thread too, where the system tells it (macOS, glibc Linux, Windows) |
| `-integers 64` | integers of 64 bits instead of TLC's 32, for models of code whose integers are wider, as Rust's `u64` or TypeScript's `number`: numerals, the configuration's numbers and every result from −2^63 to 2^63 − 1, past which is TLC's overflow error at that bound. `-integers 32` is TLC's, as without it. The CommunityModules operators TLC computes in Java, as `atoi`, `Bits`' and `Json`'s, keep Java's 32-bit `int` |
| `-userFile FILE` | write the output of `Print` and `PrintT` to FILE instead of standard output |
| `-tool` | frame each message as TLC's `-tool` does, for the TLA⁺ VSCode extension and the Toolbox: `@!@!@STARTMSG code:class @!@!@`, the message's lines, `@!@!@ENDMSG code @!@!@`, with TLC's message codes and classes (0 info, 1 error, 2 bug, 3 warning, 4 state); a message within another's text is framed too, and the run's stages, times and last progress are printed, as TLC's are. No `_TTrace` spec is written but with `-generateSpecTE`, as TLC. Manyan leaves out what it does not compute: the outdegree of the state graph (2268) |
| `-difftrace` | print each state of a trace after the first as the variables that changed, as TLC does; the last state model checking reports is printed whole |
| `-inv EXPR` | also check `EXPR` as an invariant, after the configuration's, as TLC's `-inv`: an operator of the spec keeps its name, another expression is named `__DebuggerExpr__` and the time in milliseconds |
| `-invlevel N` | report the first behavior of N states, as TLC's: the invariant `TLCGet("level") < N` |
| `-postCondition M!Op` | also check `Op` of module `M` once the search is done, before the configuration's `POSTCONDITION`s; as TLC, the spec extends `M` |
| `-dumpTrace json FILE` | write the counterexample to FILE in TLC's JSON: its states, the actions between them and the variables, as `CounterExample` of TLCExt gives them |
| `-dumpTrace tla FILE` | write the counterexample to FILE as a module named after it, defining `CounterExample` as TLCExt gives it, as TLC does; of a format given again the last FILE is written, once for each time, as TLC does; they are written in the order first given, after the `-postCondition`s and before the configuration's `POSTCONDITION`s (TLC takes the command line's in its order). TLC needs CommunityModules for it, and fails to parse a spec whose own module of one of their names (a shorter `Functions` or `SequencesExt` beside it) lacks what its trace modules use; Manyan needs neither |
| `-result FILE` | Manyan's own: write what the check found to FILE in JSON, however the run ends; the output is TLC's still (see [Library](#library)) |
| `-noGenerateSpecTE`, `-noTE` | write no trace spec: as TLC, without it model checking and simulation write one at an error but with `-continue` or on a module whose file is named `_TTrace`; it also shows in the order of `CounterExample`'s fields, which TLC's trace spec sets up |
| `-generateSpecTE` | write the trace spec at an error, `-continue` or not; its trace is then every behavior printed in turn |
| `-teSpecOutDir DIR` | write the trace spec into DIR, made if missing, or, given as `PATH.tla`, as that file; else beside the spec |
| `-noGenerateSpecTEBin`, `-noTEBin` | write the trace spec without its behavior's JSON |
| `-loadTrace json FILE` | check only the behavior FILE holds, as `-dumpTrace json` or the trace spec writes it, as TLC's: the states found must be its states, level by level, through `_JsonTrace`'s constraint, and its view, unless the configuration has a `VIEW`; a lasso's last state is told apart from the one it returns to by that view, so the property it violates is violated again |
| `-validateTrace FILE` | check that the spec has a behavior whose states are the trace's in FILE, ndJSON or ITF, each naming some variables ([trace validation](#trace-validation)) |
| `-validateReport FILE` | with `-validateTrace`, write its report to FILE as JSON ([trace validation](#trace-validation)) |
| `-mcp` | serve the Model Context Protocol over standard input and output, alone on the command line ([MCP](#mcp)) |
| `-maxSetSize N` | fail to build a set of more than N elements (10^6), as TLC: `Attempted to construct a set with too many elements (>N).`, where TLC builds the set, enumerating it; a set it only counts or tests, as an interval or `SUBSET S` compared, is not bounded. Rebuilding a trace, an action with more than N successors from one of its states fails as TLC's does, `Too many possible next states for the last state in the trace.` |
| `-coverage N` | print TLC's coverage statistics every N minutes, the first 3 seconds in, and as the check ends (with `-tool` each line a message): each variable's distinct values, as TLC's HyperLogLog estimates them; for `Init` and each action the states generated and found; and for them, the invariants, the constraints and the implied properties, how often each operator application in them was evaluated, a definition's body under each call, indented as TLC nests them. The counts are TLC's, but for the second count of a line within (`N:M`), what TLC's values cost as it enumerates them: Manyan's are those of a function's constructor, `[S -> T]`, and a set written out, wherever it is enumerated; those of `SUBSET`, `\X`, record sets and filters of these it leaves out, and there TLC prints lines below that Manyan folds. At an error the counts are those up to it: TLC's also count its search for the behavior's steps. With workers, each counts what it evaluates and Manyan sums the counts as each level ends, so they are the same for every N, but for one worker with `SYMMETRY`, `VIEW` or `-continue`; simulating, the variables are not counted, as TLC; the symbolic checker has none |
| `-fp N` | take TLC's fingerprints with its Nth polynomial, 0 to 130 (0 without it, where TLC picks one at random): they order a state's successors in a temporal property's check, and so its counterexample, seed the draws of `RandomElement` and the Randomization module when model checking, and are `TLCFP`'s values |
| `-metadir DIR` | keep the states found in files of the run's directory in DIR, named as TLC names it, `yy-MM-dd-HH-mm-ss.SSS`: the system writes their pages to disk and drops them as memory fills, so a model of more states than memory holds can be checked. The fingerprint set keeps the latest states in memory, in `-fpmem`'s share of it, and the older ones in a sorted file, as TLC's `DiskFPSet` does; with workers a level's states stay in memory until the next level starts. Without a temporal property to check, the states expanded leave the file, as TLC keeps only those still to expand, and a behavior to print is rebuilt from its states' fingerprints, as TLC's is. The steps liveness checks are in files too. The values states share, kept once, are in a file too; the table that finds them stays in memory, in at most a sixteenth of it, and a value met past that is kept whole with its state. What the check of a temporal property computes from the steps stays in memory. The files are sparse, and they and the directory are removed as the check ends |
| `-checkpoint N` | every N minutes, a fraction too, write the search to a checkpoint in the run's directory, of `-metadir`'s DIR or else `states`, printing TLC's `Checkpointing of run DIR/...` and `Checkpointing completed at (...)`. It is written between two states' expansions, or with workers between levels, and removed as the check ends, but for one killed. Temporal properties' steps are in it; while the search builds TLC's graphs of them, as it does where their conditions, the actions or the constraints print (`Print`), none is written. With `-continue` too, as TLC: a run that goes on from it does not report again what was found before |
| `-recover DIR` | go on from the checkpoint in a run's directory, as TLC prints `Starting recovery from checkpoint DIR/` and `Recovery completed. N states examined. M states on queue.`, instead of computing the initial states: then the check prints what one not stopped prints, its counts too, but what the spec printed before the checkpoint. The model and its configuration must be those checkpointed, with any number of workers. The checkpoint is Manyan's, its version's; TLC's is its JVM's. Not with `-simulate`, which writes no checkpoint (`-checkpoint` is then ignored, with a warning) |
| `-gzip` | compress the checkpoint, with the system's `gzip` |
| `-partitions N` | with `-coordinator`, keep the states and their fingerprints on N workers that join, not on the coordinator ([Partitions](#partitions)) |
| `-fpmem F` | with `-metadir`, the memory the fingerprint set's table and its states' fingerprints take before they go to its file: F of the memory, or of the least limit of the Linux cgroups the process is in (a container's, a systemd unit's `MemoryMax`), where TLC's is of its Java heap, 0.25 without it; or, past 1, F bytes, as TLC's. At least 256 KB |
| `-fpwidth N` | tell the states found apart by N bits of fingerprint, 64 (without it), 96 or 128, for models of so many states that two may have one fingerprint of 64 bits, the second then taken for found: among n states about n²/2⁶⁵ pairs do, some 24 among 30 billion. 96 and 128 add 4 and 8 bytes a state, and the time to fingerprint it a second time, by TLC's function. What TLC's fingerprints order or seed (`-fp`, `-dump`) is as without it. One process checks, whatever `-workers` says; not with `-coordinator`, `-join`, `-dfid`, `-checkpoint` or `-recover`. TLC has no such option, and the libraries have not this one |
| `-fpstop` | on the command line only: with `-metadir`, keep every fingerprint in memory: where the set, of `-fpmem`'s size, would go to its file, stop, with the counts so far and exit status 123, and no verdict. The states still go to `-metadir`'s files. Where nothing asks which state a fingerprint is (no liveness or `\EE` property, `-dump`, `-dfid`, `-fpwidth`, `-validateTrace` or `-simulate`), the set is the fingerprints alone, all allocated at once: when full, 10 bytes a state in a set of fewer than about 2 million states, 8.75 above that and 7.5 above about 430 million, since a larger set's slot need hold less of the fingerprint, the rest being told by where it is. On Linux, without `-coordinator`, `-vacuity` or `-coverage`, it holds as many states as the disk and memory do, up to 2^35 - 2, and the states' values still to expand up to 1 TiB in all; each state is also 20 bytes in `-metadir`'s files. Otherwise it holds at most 2^30 states, and the indexed set, 16 bytes a state (20 or 24 with `-fpwidth`), at most 2^29. Just before the set fills, a checkpoint is written, with or without `-checkpoint`, and kept at the stop: `-recover` with its directory and a larger `-fpmem` goes on from there. Where one level more than doubles the states found, as may be with workers, the set may fill first, and only an older checkpoint, or none, is left. Not with `-continue`, nor with `-fpwidth`, whose extra bits a checkpoint does not keep. The stop, and standard error at the end of a check, say how many it held and at how many bytes a state, to size `-fpmem` by. Each minute and at the stop, standard error says how many states the newest level has, against the one before, and, once the levels fall off, a projection of the states in all from a bell curve through their sizes. It is rough: on the tlaplus/Examples models it was tried on, 9 in 10 projections were within a factor of 2, but 2 of the 25 models that gave one were further off, the worst 30 times, and many models give none until late, or never. TLC has no such option |
| `-timeout SECONDS` | stop the check once it has run so long, a fraction too, with its counts so far and exit status 124 ([limits](#limits)) |
| `-memory SIZE` | stop the check once it and its workers hold SIZE bytes, or with `K`, `M` or `G` that many KiB, MiB or GiB, with its counts so far and exit status 125; on Linux without it or `-metadir`, SIZE is the machine's or the cgroup's memory less a margin ([limits](#limits)) |
| `-fpbits N`, `-cleanup` | accepted for TLC's command lines, and ignored |
| `-lncheck WHEN` | with `final`, `seqfinal` or `off`, as TLC, check temporal properties only once the search ends, but for finite counterexamples (`off` does not turn them off, as it does in TLC) |
| `-add [-dev] URL[@TAG]`, `-remove NAME`, `-lock`, `-sync`, `-test` | manage the project's packages and check its models, each alone on the command line ([tlasm](#packages-tlasm)) |
| `-backend NAME[@VERSION]` | alone first on the command line: run another checker, TLC, Apalache or tlc-rs, on the same options where it has them ([Other checkers](backends.md)); `-backend-list [-all]`, `-backend-install`, `-backend-remove` and `-backend-pin NAME[@VERSION]` manage them |
| `-h` | print the usage and exit |

A run prints TLC's report on standard output: the initial states, then
either `Model checking completed. No error has been found.` or the first
error with its trace, then the state counts and the depth of the search.
Manyan leaves out TLC's banner, timing and progress lines, but for a
search that runs past a minute: there it prints TLC's `Progress(...)`
line each minute, and once, on standard error, if the workers gave back
most of the states (see [Workers](#workers)); everything
else matches TLC's text ([Output Specification](standards/output.md)).

At an error, model checking and simulation write a trace spec as TLC
does, `M_TTrace_<seconds>.tla` beside the spec, and print `Trace
exploration spec path: ...` after the counts. It is TLC's module, its
configuration in the same file: checked as the root module with
`-config M_TTrace_<seconds>.tla`, by Manyan or TLC, it replays the
behavior to the error. Each state's values are printed as TLC prints
them. Where TLC writes the behavior beside it in Java's serialization,
`M_TTrace_<seconds>.bin`, for a commented-out module to read, Manyan
writes it as `-dumpTrace json` does, `M_TTrace_<seconds>.trace.json`, and
the commented-out module reads it with `JsonDeserialize`, which gives
sets and model values back as tuples and strings; `-loadTrace json`
reads it as it is. Two model values the spec does not declare are
declared in the order Manyan made them, where TLC's order is that of
their Java hash codes, and a missing `-teSpecOutDir` directory is made
for the JSON too, where TLC's postcondition writing its `.bin` fails.

### Where a module is found

A module named in `EXTENDS` or `INSTANCE` is looked for as SANY looks
for it, the first of:

1. a module inside the one that names it, or inside one around that,
   ended before the name: not one inside those, and not, for `EXTENDS`,
   one after it;
2. its file beside the spec, then in each directory, `.jar` or `.zip`
   of `-DTLA-Library`;
3. its file in the `tlasm_modules/` of the spec's
   [project](#packages-tlasm), if the spec is in one;
4. a standard module;
5. a module after the spec's own in the spec's file.

The third is Manyan's and not TLC's, which would say that the module is
missing; TLC finds it with `-DTLA-Library=tlasm_modules`. Without a
`tlasm.json` at or above the spec's directory, Manyan looks where TLC does.

So a file `Counter.tla` beside the spec is read before a module
`Counter` after the spec in its file. Every binding (C, Python, Rust,
JavaScript, whose files are a directory in memory) finds modules so, and
so does `lean/`'s `manyan-sem` (`tests/ref/scope`), but for
`tlasm_modules/`, which it takes as `-DTLA-Library=tlasm_modules`.

TLC also loads a Java override, `Counter.class` beside the spec or in a
directory or jar of `-DTLA-Library`, in place of module `Counter`'s
definitions. Manyan cannot run Java: it warns of one on standard error and
checks the TLA+ definitions, so its verdict may differ from TLC's. With
`-strict` too: the definitions are what the module means in TLA+.

## Packages: tlasm

tlasm takes TLA+ modules from git repositories, at their tags, into a
project's `tlasm_modules/`. [tlasm.md](tlasm.md) is the standard, for this
and any other tool.

```sh
manyan -add https://github.com/tlaplus/CommunityModules   # its latest version tag
manyan -add git@example.org:me/raft.git@v1.2.0            # or a tag, or a commit
manyan -sync                                              # install what tlasm.lock pins
manyan -remove CommunityModules
manyan -lock                                              # write tlasm.lock, install nothing
```

`-add` writes the dependency into `tlasm.json`, making one in the current
directory if there is none here or above, locks and syncs. `-sync` first
rewrites a lock that is out of date with `tlasm.json`; `-sync -locked` fails
instead, and `-sync -frozen` installs the lock as it is. A sync puts
the lock's files in `tlasm_modules/`, undoing an edit of one, and deletes
those it installed that the lock no longer has. A file it cannot show it
installed stays, and it names it. Commit
`tlasm.json` and `tlasm.lock`, not `tlasm_modules/`. A check of a spec at or
below the project's directory then finds the modules.

Two packages that give a module of the same name cannot be used together:
`tlasm: graphs and nets both give module file Utils.tla`.

The commands run the `git` program, so private repositories work as they do
with `git`. A sync of an unchanged, installed project needs no network. CI
tests them on macOS and Linux, not yet on Windows. The
commands are the executable's alone: the library and its bindings have none,
and the WebAssembly and native Windows builds, which cannot run a program,
only find the modules.

## Model configuration

The configuration file uses TLC's syntax (Standard §9):

```
CONSTANTS N = 3  Procs = {p1, p2}   \* p1, p2 become model values
INIT Init                           \* or SPECIFICATION Spec
NEXT Next
INVARIANT TypeOK Safe
PROPERTY Liveness
CONSTRAINT Bounded
ACTION_CONSTRAINT Steps
SYMMETRY Perms
VIEW Abstract
ALIAS Shown                         \* how a trace's states print
POSTCONDITION Done                  \* checked once the search is done
_POSSIBLE Reached                    \* must hold in some state or step
CHECK_DEADLOCK FALSE
```

`CONSTANT C <- Def` replaces a constant or operator by a definition, and
`CONSTANT D <- [M] Def` or `D = [M] v` a definition `D` of module `M`.
`SPECIFICATION` takes a
formula `Init /\ [][Next]_vars /\ Fairness`; its `WF_` and `SF_`
conjuncts, and others such as `<>[][A]_vars`, are the fairness assumptions
temporal properties are checked under.

## What is checked

- **Assumptions.** Each `ASSUME` must be true, or the run stops (exit 10).
- **Division.** `a \div b` and `a % b` are errors for `b <= 0`, as TLC: the divisor must be positive.
- **The next-state relation.** In `SPECIFICATION`, `[][Next]_v` allows
  every step that leaves `v` unchanged. Manyan explores `Next`'s steps,
  and that is the whole specification only when `v` is a tuple (through
  definitions) of all the variables. TLC warns of a variable missing from
  `v` and then explores `Next` anyway, which leaves behaviors out and can
  report no error where there is one; so does Manyan, and with `-strict`
  it stops instead (exit 151).
- **Safety.** Every invariant holds in every reachable state (exit 12 with
  the shortest trace to a violation); every action property `[][A]_v`
  holds on every step.
- **Deadlock.** Each reachable state has a successor, unless deadlock
  checking is off (exit 11).
- **Liveness.** Temporal properties hold on every fair behavior, checked
  after the state graph is complete (exit 13 with a lasso-shaped
  counterexample).
- **Postconditions.** Each `POSTCONDITION` holds once the search is done,
  and each `_POSSIBLE` predicate held in some state, or step, of the
  model; TLC evaluates one only where the constraints hold (exit 10).
- **Evaluation errors.** An expression TLC cannot evaluate stops the run
  with TLC's message and location (exit 75, or 255 for errors TLC's
  standard-module operators report).

`Print`, `PrintT` and `Assert` behave as in TLC, including the extra
output TLC produces when it reconstructs a trace.

## Vacuity: -vacuity

`No error has been found` is also what a model says that never does what
its properties are about. With `-vacuity`, Manyan looks over the finished
state graph and warns of

- a disjunct of the next-state relation, or an action, that no state has a
  step of;
- an implication in an invariant, an action property or a temporal property
  whose antecedent is never TRUE where it is evaluated (in `G => (A => B)`,
  `A` is looked at only where `G` holds);
- a `P ~> Q` whose `P` holds in no state;
- a `WF` or `SF` condition whose action is never enabled.

Each warning names the place. They change no exit status, and without
`-vacuity` the output is TLC's. A disjunct reported dead can be replaced by
`FALSE`, and any other part reported by `TRUE`, without changing the states
or the verdict. Subformulas other than these are not looked at.

It judges what it evaluates: an implication or disjunct that evaluation
never reaches (after a `FALSE` conjunct, or in a part TLC evaluates as a
formula once every variable has its value) is not warned of. The states are
those checked: within the constraints, and with `SYMMETRY` or a `VIEW` one
of each class. It takes a second pass over the states, and is for model
checking only, not `-simulate`, `-symbolic` or `-dfid`.

## Simulation

`-simulate` checks random behaviors instead of the whole state graph: from
an initial state drawn at random, it takes a random action's successors,
checks every one of them against the invariants and action properties,
and moves to one in the constraints at random, until the behavior has
taken `-depth` steps or stops (Standard §10.8). Temporal properties are
checked on each behavior as TLC's simulator checks them: without its
finite stuttering, on the product TLC builds from it, which follows only
the tableau nodes new at each state; a violation that needs another node
there is not found, as in TLC.
With the same `-seed` and `-aril`, Manyan draws the same behaviors as TLC
with one worker and prints the same report; `-workers` is ignored. A
seed is drawn at random unless one is given.

`-generate` simulates too, as TLC's `-generate` does, but builds one
successor at a time: within an action it tries a random disjunct, then
the others by a random prime step, and each `\E` binding and each value
of `x' \in S` or `x' \subseteq S` in TLC's random order, until a
successor is kept in the constraints. `TLCGet("config").mode` is
`"generate"`. As in TLC, a `CASE` in an action is an error.

## Trace validation

`-validateTrace FILE` checks that the spec has a behavior whose states
are a trace's, as MongoDB, Azure CCF and etcd/raft check the logs of
their systems against their specs. FILE is a state a line in ndJSON, or
ITF, as Apalache and Quint write it, if its name ends in `.itf.json`.
Each state is a record of some of the variables, or none: `{}` is any
state a step reaches. Each state after the first is a step of the
next-state relation from the one before, as in TLC's trace validation,
where each event is an action: a state repeated is a step only where
`Next` allows it, though TLA⁺ has stuttering in every behavior. In
ndJSON an array is a sequence, or a set where the variable has one
there; in ITF `#set`, `#tup`, `#map` and `#bigint` are what they encode.
In both a string is a string where the variable has one there, else the
model value of that name where the spec has one, as ITF writes a model
value: so in a set, or as a function's argument, a string is that model
value, though the state has no model value there to read it by.
Fields from `#` on, as ITF's `#meta`, are not variables; any other field
must be one.

The check is a search whose level n keeps only the states the trace's
state n matches, each level's apart from the others' (by the view
`<<level, state>>`, which replaces the configuration's), with deadlock
not checked: it ends with `The trace's N states are a behavior of the
specification.`, or with `Error: No behavior of the specification has
the trace's first N states.` and a behavior that has its first N − 1,
or, where N is 1, `Error: No initial state of the specification is the
trace's first state.` (exit 12). No step is taken from the trace's last
state. The configuration's invariants are checked on the states it
keeps. A trace of events, not states, maps each event to the variables
it shows; a mapping beyond that, as an event naming an action, is
written in TLA⁺ as TLC's trace validation does, with `Json`'s
`ndJsonDeserialize`. [Checking a system's logs against its
spec](trace-validation.md) goes through both, from what to log to a CI job.

When no behavior matches, the report follows the behavior it prints, the
one that has the most states of the trace. It gives the trace's next
state, each step matched with its action and the variables the trace did
not name, which the spec chose, and what the spec could do at the step
that failed: for each action, its successors from the states that matched
and the variables where the closest differs from the trace, and the
variables of the trace's state that no successor has. It adds a hint where the
trace repeats a state that `Next` does not leave unchanged. These lines
are Manyan's: TLC has no `-validateTrace`.

With `SYMMETRY`, the search keeps one state of each orbit, as TLC does
for a trace specification, so a trace that names a permuted value may be
rejected though a behavior has it; the report then says so. `-strict`
checks a trace without the symmetry.

```
The trace's state 3 is {"got":[2]}.
Steps matched, and what the spec chose:
  1 Initial predicate: got = {}
  2 Send: q = <<1>>, got = {}
Send, 1 successor, the closest differing in got: the spec has {}, the trace {2}
Recv, 1 successor, the closest differing in got: the spec has {1}, the trace {2}
No successor has the trace's got.
```

`-validateReport FILE` writes the same report as JSON, for a passing trace
too: `valid`, `steps` (each its `action` and the `chosen` variables), and
when invalid `stopped_at` (the trace's state that no step reaches),
`event`, `no_successor_has`, and `actions`, each with its `successors` and
where the closest `differs`. Values are written as ITF writes them.

## Model-based testing

Model-based testing goes the other way: tests of the system are generated
from the spec. Python's `manyan.mbt` loads a spec in the process, with
`check()`'s options, and steps it:

```python
from manyan import mbt

model = mbt.Model("Queue", config="Small.cfg")
[init] = model.initial()              # Steps: state, action, parameters, violated
for step in model.next(init):
    print(step.action, step.parameters, step.state)
model.eval(init, "Len(q)")            # an expression's value in a state

tests = model.sample("2 \\in got", n=3)          # the shortest behaviors to such states
runs = model.simulate(n=10, depth=20, seed=1)     # random ones
```

`sample` searches no further than a state where the test holds, so one reached
only through another is not found, and it may give fewer than `n`.

A test is a behavior, a list of Steps. Offline, `mbt.replay(test, driver)`
runs one on the system: the driver's method named as each step's action
does it, given its parameters (`\E v \in S : Send(v)` gives `Send(v=...)`),
or else its `step(action, parameters)`; after its `init()` and each step,
its `state()`, if it has one, must show what the spec's state has, a dict
of some of the variables, or `mbt.Mismatch` is raised. `mbt.to_itf` and
`mbt.from_itf` write and read a test as ITF, as Quint's `--mbt` writes it,
with `mbt::actionTaken` and `mbt::nondetPicks`. Online, `model.walk(driver,
depth, seed)` steps the spec and the system together: each step is drawn
among those the spec allows, done by the driver, and then kept to the
states its `state()` shows, so the system's own choices guide the spec's.

The library holds one model: a check, or another `Model`, ends it.
JavaScript's `Model`, of the WebAssembly build, does the same in a Worker
of its own, each method a Promise ([javascript/README.md](../javascript/README.md)). Under
them, `manyan.h`'s `manyan_explore`, `manyan_initial`, `manyan_next` and
`manyan_eval` give each step in JSON.

## MCP

`manyan -mcp` serves the [Model Context Protocol](https://modelcontextprotocol.io)
over standard input and output, for an agent to check specs with. Its
tools are `check`, `simulate`, `validate_trace` and `generate_test` (a
shortest behavior to a state a predicate holds in), each run as a process
of its own, and `explore`, `next_states` and `evaluate`, which step a
model loaded in the server. Paths are the server's, relative to the
directory it runs in; what checking prints goes to standard error.

```json
{"mcpServers": {"manyan": {"command": "manyan", "args": ["-mcp"]}}}
```

## Bounded search

`-length N` explores the behaviors of at most N steps: the initial states,
and the states a step from a state N - 1 steps or fewer from one reaches.
A violation is reported only within them, with a shortest behavior as
always, and a pass says that the search was bounded:

```
$ manyan -length 3 -config Counter.cfg Counter
Model checking completed. No error has been found in the bounded search: behaviors of up to 3 steps.
```

With `-length 5` the same model, a counter that violates its invariant at step
5, is found. A pass with `-length` does not say the model is correct, only
that no behavior of that many steps breaks it, so its summary says so. It
works with `-workers`, `-jit` and `-comp`, and `-backend` gives it to a
checker of [TLC's family](backends.md#tlc-tlc-rs-and-bbcvc-tla-rs). With
`-symbolic` it is the length of the unrolled formula, as before, and the
summary is its own.

Manyan adds an action constraint, `TLCGet("level") < N`, to the
configuration's. TLC checks the state that a step the constraint refuses
reaches, and does not go on from it. Two things follow.

- A deadlock is a state whose steps were taken: one N steps from an initial
  state is not reported, and one N - 1 steps from it is.
- `-length 0` is refused (exit 255): the steps of the initial states would be
  checked, one step too many. `-symbolic -length 0` checks the initial states
  alone.

The configuration's own constraints still apply. The bound is on depth only: a step
with infinitely many successors (`x' \in Nat`) still does not end. Without `-length`,
nothing changes.

## Counterexamples in ITF

`-run-dir DIR` writes each counterexample to `DIR` in ITF, the JSON trace
format of [ADR-015](https://apalache-mc.org/docs/adr/015adr-trace.html), which
`-validateTrace` reads (see [traces.md](traces.md)): `violation1.itf.json`
for the first violation, `violation0.itf.json` for a deadlock, and
`violation.itf.json` for the last. A lasso's `loop` is the index of the state
it goes back to, and the last state stutters where it does. `vars` are the
variables in the order the spec declares them, and `params` the constants with
values, in every state. A check that finds nothing writes nothing.

```
$ manyan -run-dir out -config Counter.cfg Counter
...
$ ls out
violation.itf.json  violation1.itf.json
```

The search has no types, so each value is written by its shape, as TLC prints
it: an integer is `{"#bigint": "5"}`, a set `{"#set": [...]}`, a sequence or a
tuple a list, a record an object, any other function `{"#map": [[key, value],
...]}`, and a model value a string. `-symbolic` writes each by its type
instead, and `#meta.varTypes` says which. The values of the same model are
the same in every search: `tests/itf.py` checks it.

[`-backend`](backends.md) writes the same file for a checker of TLC's family,
from the text it prints, and leaves Apalache's own file as Apalache wrote it.

## Symbolic checking (experimental)

`-symbolic` checks a specification the way Apalache's `apalache-mc check`
does: it unrolls `Init` and `-length` steps of `Next` into one formula,
encodes TLA⁺ values as bits, and asks a built-in SAT solver whether some
behavior that long violates an invariant or deadlocks. No state is
enumerated, so `x \in Int` or `x' \in x..(x + 100000)` costs a few
comparisons, not a state each. A counterexample is replayed through the
evaluator before it is printed, in TLC's format. Where the replay fails to
evaluate an expression, as `Head(<<>>)`, that error is reachable, and the
run stops with it, as model checking would; a counterexample that does
not replay otherwise is reported as a bug.

It reads the configuration as Apalache does: `INIT`, `NEXT`,
`INVARIANT` (an invariant with primes is an action invariant, checked on
each step; an operator of one parameter is a trace invariant, checked of
each behavior so far, given as a sequence of records of the variables),
`PROPERTY` and `CONSTANT`. In `Init`, `x'` is `x`. `-cinit C` lets the operator `C` choose the
constants the configuration leaves, as `Init` chooses the variables, and
the assumptions then constrain that choice. As Apalache's, a definition
`OVERRIDE_X` stands for the constant or operator `X` the configuration
gives none, and a cycle such definitions make is refused. A constant `Init` or
invariant is checked like any other, and an expression the evaluator
fails on, such as `Head(<<>>)`, is some unknown value there, as in
Apalache. Apalache's own module is built in. Checked against Apalache
0.63.0: `make test-symbolic` runs 226 of Apalache's integration tests and
64 more, and `make full-bench-symbolic` the models tlaplus/Examples checks
with Apalache ([symbolic-bench](symbolic-bench.md)).

A temporal property is checked as Apalache checks one, on lassos: a
behavior of up to `-length` steps whose last state is one before it,
which then repeats forever. A behavior that never repeats a state is no
counterexample, and none stutters but as `Next` does. A violation is
printed as TLC prints one, ending with `Back to state N`.

Apalache has no fairness, constraints or `ENABLED`. With a property of a
specification with `WF_` or `SF_`, or with `CONSTRAINT` or
`ACTION_CONSTRAINT` in the configuration, the verdict is TLC's: a counterexample to a property is a
fair lasso, which may also stutter forever at its last state (`State N:
Stuttering`), and is reported only if no invariant is violated and no
state deadlocks in behaviors of up to `-length` steps; a deadlock is a
state without a successor in any behavior. A state outside the
constraints has its invariants checked, but no successors. `ENABLED A`,
in an invariant, a property or an action, is TLC's too: where the solver supposes
`A` disabled, it is asked again for a step of `A` from that state.

`-max-error N` goes on past a violation, as Apalache's `--max-error`
does, until N are found: each behavior after one must differ from it in
the configuration's `VIEW` of some state, so that the violations found
are as many as the views tell apart. Each is printed as TLC prints one.

`-run-dir DIR` also writes each counterexample in Apalache's Informal
Trace Format (ITF, its ADR-015), as Apalache writes it there:
`violationN.itf.json` for the Nth violation, `violation0.itf.json` for a
deadlock, and `violation.itf.json` for the last. Each value is written by
its type, and the constants are in each state. A lasso ends at the last
state before its loop, with `"loop"` the index of the first state on it;
Apalache instead repeats that state and adds its tableau's variables.
`vars` lists the variables as declared. Apalache's `.tla` and `.json`
counterexamples are not written.

As Apalache does, `-symbolic` refuses a specification that is not well
typed, a recursive operator or function, a set or `<<>>` whose type is
left open (`Cardinality({{}})`: annotate the empty set), a `Repeat`
whose count is no literal, and a constant the configuration gives a
value not of its type: a model value is a string, but `p_OF_PROC` a
`PROC`. It refuses, too, a disjunct, or an arm of `IF` or `CASE`, that
assigns other variables than its siblings: in `(x' = 1 \/ y' = 2) /\
x' = 1 /\ y' = 2`, TLC takes either disjunct, but Apalache finds which
`x' = e` or `x' \in S` assigns by the syntax alone, and needs each
disjunct to assign the same, and every variable assigned, even by an
action never enabled.

`Gen(n)` is any value of its type, with sets, functions and sequences of
up to `n` elements, as in Apalache: the specification is type checked
first, as `-typecheck` checks it, and each call makes another value, of
the type the operators it is called in are instantiated with there. A
string, or a value of an uninterpreted type `T`, is one the specification
has or a fresh one, `FRESHk` or `FRESHk_OF_T`, as Apalache makes them; a
variant is one of its tags.

Not supported, by decision: functions over an infinite domain, and
integers beyond 64 bits. A counterexample is replayed through the
evaluator, whose integers are 64 bits (TLC's are 32), and whose
functions are finite, as TLC's are; Apalache's own verdict on such a
function is wrong where it is tested (InfDomFun). A model with an integer
beyond 64 bits, a numeral or a sum, difference, product or quotient that
some behavior reaches, is refused with a message naming the value, unless
a violation is shown, which is a behavior in 64 bits and is the answer
TLA⁺'s integers give too; never no error or a deadlock where another
behavior leaves 64 bits. An element chosen from `Int` or `Nat` or by `Gen`
is a word of 64 bits, though its set has more, and only of 32 bits is it
asked whether an operation leaves 64. [Apalache
gaps](apalache-gaps.md) tracks what Apalache does that `-symbolic` does not.

## Type checking (experimental)

`-typecheck` checks a module's types as Apalache's type checker, Snowcat,
does, and prints what it prints:

```
$ manyan -typecheck MC
Type checking MC.tla
 > Your types are purrfect!
Type checker [OK]
```

Every `CONSTANT` and `VARIABLE` needs a `@type:` annotation in the
comment before its name, and an operator may have one before its
definition. `@typeAlias: name = type;` names a type, and the old
upper-case aliases are read too. The rest is inferred: records and
variants with rows, tuples, sequences, functions, sets and operators,
polymorphic where nothing fixes a type. A type error names where it is
and the definition whose type could not be computed, and exits with 120;
a missing or unreadable annotation is a typing input error, and exits
with 255. The [Type Annotation Standard](standards/types.md) has the
rules: the grammar of types, where an annotation goes, the type of every
operator, what a type means, and where Manyan differs from Apalache. Apalache's modules (`Apalache`, `Variants`, `Option`) and the
types it gives the standard and community modules are built in, and
found with no file beside the specification, so the TLA⁺ that `quint
compile --target tlaplus` writes, which extends `Apalache` and `Variants`,
checks with no `-DTLA-Library`. In explicit state the operators are
the untyped ones: `Skolem`, `Expand` and `ConstCardinality` are the
identity, `Guess` an element, `Gen` the empty set (with a warning on standard
error, once: Apalache's `Gen` is any value of its type, which an explicit search
cannot enumerate, so the verdict may not hold for Apalache), a variant a record of one
field named by its tag ([design](../specs/quint-modules/QuintModules.tla)).
A file of that name beside the specification wins, and `-backend` gives both to a checker that takes a library ([backends.md](backends.md#installed-modules)).

`make test-typecheck` runs Apalache 0.63.0's 71 type checking tests, each
with Apalache's outcome (`tests/typecheck/apalache`), the tests of each
rule of the standard (`tests/typecheck/standard`), and each row of its
table of operators; it fails if a rule has no test. Where several
`CONSTANT`s or `VARIABLE`s lack an annotation, Manyan names the one
Apalache names: a variable before a constant, the last in the order of
SANY's table of the root module's names.

## Exit statuses

| status | meaning |
|---:|---|
| 0 | no error |
| 1 | as TLC: a state it cannot find again by its fingerprint, or a warning made an error (`-messagesAsErrors`) that ends a liveness check. Also an output that could not be written, as on a full disk, standard output's too, by a check that would otherwise exit 0 |
| 10 | an assumption is false |
| 11 | deadlock |
| 12 | an invariant is violated |
| 13 | a temporal or action property is violated |
| 14 | an `Assert` failed |
| 75 | an evaluation error |
| 76 | an invariant is not a state predicate, or cannot be evaluated in a state the search reached |
| 77 | a temporal property is a tautology |
| 120 | `-typecheck`, `-symbolic`: a type error |
| 124 | `-timeout`'s time ran out: no verdict |
| 123 | the fingerprint set is full, under `-fpstop` or in a partition of `-partitions` at its `-fpmem`: no verdict |
| 125 | `-memory`'s memory ran out, or on Linux without it the default's: no verdict |
| 150 | the spec does not parse or fails semantic checks |
| 151 | the configuration names what the spec does not have, or a constant invariant that is not `TRUE` |
| 255 | another error, such as a configuration that does not parse |

A check killed by a signal has no status: the shell reports 128 and the
signal's number.

## Limits

`-timeout SECONDS` and `-memory SIZE` end a check that would take more,
in every mode. It is no verdict: the check says which limit it met and
its counts so far, and exits 124 or 125, its workers ended and its
`-metadir` files removed.

```
Error: The check ran out of time: -timeout gave it 60 seconds.
5516101 states generated, 1863629 distinct states found, 24929 states left on queue.
```

On Linux the command line takes a `-memory` without one: all of the
machine's memory, or of the least limit of the process's cgroups (v2, as a
container's or a systemd unit's `MemoryMax`), less a sixteenth, 112 MB at
least and half at most. A check too large for it so ends with its counts,
where the kernel would kill it with none:

```
Error: The check ran out of memory: without -memory it takes 400 MB of the 512 MB its cgroup allows.
```

`-memory SIZE` sets another limit; one past the machine's memory leaves the
check to the system, as for one that fits only with swap. With `-metadir`,
whose files take what does not fit, there is no default, nor under a
`ulimit -f`, nor in the library, a worker that joined, or on other systems. It does not count other
processes' memory: beside them the kernel may still kill the check.

A verdict reached first stands. An error already being reported when the
time runs out has 10 seconds more to be reported whole (but with
`-continue`, which reports errors as it goes on); the memory has no such
grace, and may cut a report short. No checkpoint is written at a limit,
which comes amid a state where a checkpoint is of whole states: the last
one `-checkpoint` wrote is kept, and `-recover` goes on from it.

The memory is that of the search and its workers together: what they
allocate, resident or compressed, what they share counted once. Not
counted are

- pages of files, `-metadir`'s states and fingerprints among them, which
  the system writes out and drops as it needs the room: a check with
  `-metadir` lives in a smaller budget, `-fpmem`'s fraction being of it;
- the programs a spec runs (`IOExec`), `-jit`'s C compiler and
  `-checkpoint`'s `gzip`;
- in the library, what the process held as the check began.

On macOS it is the processes' footprint, and a page a worker shares with
the search since its fork may count once for each, so that a check with
workers may stop early; on Linux their anonymous memory and the memory
they share, exactly; on Windows all they have resident, shared pages in
each; in WebAssembly what the heap grows by.

Both are met between two steps of the evaluation, not at once. The memory
is sampled every 10 ms, so the check passes its budget by what it touches
until the next sample: 3 to 65 MB in our measurements, the most with three
processes filling memory at once. Leave that much between SIZE and a limit
that kills, as a container's. The time is met within a few hundredths of a
second, or some tenths where the check has much memory to give back. What
runs without a step between, as a program of the spec's, a native operator
of a library's caller or the writing of a checkpoint, ends first.

With `-coordinator` the limits are the coordinator's and its own
processes'. Workers that joined end with the check, but have no limit of
their own: `-join` takes neither.

## Workers

With `-workers N`, N processes expand states: Manyan forks N - 1 once the
search reaches a level of 256 states or more, and is the last itself. They
share the state store and the fingerprint set, read-only, and expand the
level in batches of 32 states; Manyan merges their successors in the order one
process would find them, and expands a batch while it waits for one. What
a worker's `Print` prints Manyan prints as it merges the state, in order.
A state whose expansion reports anything else (an error, a violation, a
deadlock, `Print` in an invariant of a new state, which another worker may
check too) is expanded again by Manyan itself, so the output, including
which violation is reported and its trace, is the same for every N. Levels
smaller than 256 states are expanded by Manyan alone. A level is shared
out in parts whose new states the workers can note, at most 2^26 at a
time: each part as many states as, by the successors of the level
before, fill half that, and half as many after a part that overflowed,
whose last states Manyan expands itself.

What a spec reads of the search itself is TLC's with N workers, and
depends on N, as TLC's does. A worker interns a string no state held
before as Manyan does, in a table they share: strings are ordered as they
are first made, by whichever process makes one first, so sets of them
may print in another order with workers, as TLC's. Each worker has its own `TLCSet` registers:
expanding a state, a worker sets and reads its own; Init, `ASSUME` and the
postconditions set all of them and read worker 0's, which is Manyan's; and
`TLCGet("all")` and `"all:named"` give each register's value in each of
the N workers. What a worker set expanding a state that Manyan expands
again is undone first, so each expansion counts once. An invariant that
sets a register is checked, once for each new state, by the worker that
claims it, as TLC's: which workers have the register, and a count's split
between them, are the scheduling's, and a postcondition reads worker 0's
alone, as TLC does. Under `SYMMETRY` or a view, where several workers may
check states taken for one, the first keeps what the invariant sets and
the others' is undone. Under `-strict`, `-coverage` or `-coordinator`, and
where the action set that register for the same state, Manyan checks the
invariant itself, so worker 0 has what it set; for a stable answer, that a
flag set on any state reads `TRUE` or a count is whole, use `-strict` (or
`-workers 1`). Where the search alone set a register, `TLCGet("all")` gives
each worker that value if it was set more than once, always to the same, as
TLC's workers would each hold it, and otherwise worker 0's alone. In a worker,
`TLCGet("distinct")`, `"queue"`, `"diameter"`, `"generated"` and
`"stats"` give the counts as its level began, as TLC's workers read counts
the others change, and `TLCGet("stats").worker` is the worker's number.
What is counted for the check, the `_POSSIBLE` predicates' witnesses and
`-coverage`'s counts, each worker counts for itself and Manyan sums, as
TLC does, so they do not depend on N.

The initial states are computed by the workers too, when `Init` chooses
among enough alternatives (an element of `x \in S`, a disjunct, a
binding of `\E`): its first choices split it into slices, at least 32 for
each worker, which they compute and Manyan merges in order. An `Init`
that, down to those choices, fails, prints or draws a random element,
or `-coverage`, is computed by Manyan alone;
so is a slice whose states report anything, in its turn.

### One process

These checks take one process whatever `-workers` says, and Manyan warns
on standard error as the check starts (`manyan: warning: with -dump, one
process checks the model, ...`):

| With | Why |
|---|---|
| `-simulate` | a simulation draws its behaviors one after another, each worker's from its seed |
| `-dump` | the file is written as each state is found and each step taken, in one process's order, an `ALIAS` label evaluated there |
| `-coverage` with `SYMMETRY`, `VIEW` or `-continue` | a worker may count a state's coverage that another finds again |
| a build that cannot fork (WebAssembly, 32-bit, Windows without Cygwin) | there are no workers to fork |

`-dfid` with more than one worker is an error, as it is TLC's. Short of
those, one process expands what the workers cannot share out: a level
smaller than 256 states, the states the workers give back (above), and
`Init` with `-coverage`; and if the workers give back most states for a
minute, Manyan says so on standard error.

## Workers on other machines

As TLC's distributed mode, a check can expand its states on other
machines. Manyan, started with `-coordinator PORT`, searches as it would
and waits, past `Init`, for a worker to join; on each machine, `manyan
-join HOST:PORT -workers N` starts N workers that connect to it, retrying
for a minute until it listens. A worker needs no files: it is sent the
modules and configuration the coordinator read, the files in its folder
the model read as it loaded, and its options, and loads them as the
coordinator did (it must be the same version, on a machine of the same
byte order: one of another is turned away). A worker that loads the model otherwise, as one whose
environment `IOEnv` reads differs, leaves with a warning. A state whose
step runs a program or reads or writes a file is expanded by the
coordinator, on its machine, as one process would. Workers may
join or leave at any time; the batches a worker held when it left are
sent to others. One that holds batches and says nothing for a minute
(stopped, or its machine gone without a word) is taken to have left; a
worker says it is alive between states, so only one state that takes it
a minute is mistaken for that. A state whose evaluation reads `TLCGet("duration")` is
expanded by the coordinator, by its clock. As the check ends, each worker says on standard error
how many states it expanded, and exits 0; one whose coordinator is gone
before the check ends says so and exits 255, a coordinator whose
machine is gone without a word within about two minutes (TCP keepalive). The coordinator checkpoints (`-checkpoint`)
after each batch it merges, as one process does, so its checkpoint is
recovered with or without `-coordinator`.

A level of 256 states or more is sent to the workers in batches of 256,
each worker holding two. With each batch go the strings and the
fingerprints of the states found since its last, so a worker sends back
only the successors it does not know to be seen, the first time it
finds each; the coordinator merges them in order, as it merges its
forked workers', and checks each new state's fingerprint against its
own. A state whose expansion reports anything, or would make a string
the coordinator has not, or read or set a `TLCSet` register, the worker
gives back and the coordinator expands itself, so the output is one
process's, whatever joins. `TLCGet`'s counts read in a worker are as its
level began if the coordinator has more than one TLC worker
(`-workers`), as its forked workers read them, and otherwise the
coordinator's own.

These checks the coordinator takes alone, warning on standard error
(`manyan: warning: with -dump, the coordinator checks the model alone`):
`-simulate`, `-symbolic`, temporal properties, `-coverage`, `-dump`,
`-dfid`, `-validateTrace`, `_POSSIBLE` predicates, and two files of one
name in different folders. The
coordinator stores each state a worker sends as one process stores its
own, its values interned, and frees a worker's buffers once they are
merged, so it takes about the memory of a check without workers that
join; each worker keeps the fingerprints of every state found.

The coordinator listens on every interface and sends the model to
whatever connects, and trusts what a worker sends back: use it on a
network you trust. A worker joins a check with `-allow-io` only if it
was started with `-allow-io` itself.

### Partitions

`-coordinator` spreads the expansion of states, not their memory: the
coordinator keeps every state. With `-partitions N` it keeps the initial
states, and, while it expands a state a worker could not, the behavior to
it. Each of N workers owns a range of fingerprints and keeps, for the states
in it, their fingerprints, each with its parent's, and the states
of the level being expanded and of the next. So more machines hold a larger
model. Manyan waits for N workers; `-join -workers 3` is three of them.

The workers send successors straight to each other, each listening on a port
the system picks, and accepting only a worker of the same check. Where any
two cannot reach each other (a firewall, or a tunnel that leads only to the
coordinator), the coordinator passes the successors on instead, as it does with
`MANYAN_PARTITION_RELAY` set in its environment; standard error says which.

```sh
manyan -coordinator 9000 -partitions 4 Spec        # one machine
manyan -join that-machine:9000 -workers 2          # on each of two others
```

What works: invariants; properties of the forms `[]P` and `[][A]_v`, and
predicates on the initial states; `SYMMETRY`; deadlocks, assertions and
evaluation errors, each with its behavior.

What the counts promise:

- A search that completes gives the states generated, distinct states and
  depth of a run on one machine.
- An error is reported with one process's exit status and a shortest trace,
  which may be another of that length. The counts are of the levels expanded,
  and where one level holds errors of two kinds, which is reported may differ.
- With `SYMMETRY`, the state of a class that is expanded is the one found from
  the parent of least fingerprint, so a trace is the same each run, though not
  always the one a plain run prints.
- `PrintT` output of a level comes partition by partition, and what `TLCGet`
  reads of the counts and registers is each worker's.

What is refused, and why:

| Refused | Why |
| --- | --- |
| liveness properties, and fairness a property needs | the check reads the states again as it walks the graph, so it needs them all on one machine: check without `-partitions`, as plain `-coordinator` does |
| `VIEW` | two states of one view differ in their successors, and the behavior could not be replayed |
| `-checkpoint`, `-recover`, `-metadir`, `-dump` | the states are on the workers, not where these write them |
| `-continue`, `-coverage`, `-vacuity`, `_POSSIBLE`, postconditions, `-dfid`, `-validateTrace` | each needs what one search sees whole, or another search |
| `PickSuccessor` | it marks states the partitions keep |
| a spec with no variables | it has one state: there is nothing to partition |

A state whose step only the coordinator can expand, as one that reads
`TLCGet("duration")` or `TLCSet`, costs it the whole behavior to that state
again: a model with many such is slow.

`-fpmem` gives each worker's budget for its set of fingerprints and parents,
16 bytes a slot, three slots in four used: a fraction of its machine's
memory, or bytes past 1. A partition that fills it stops the check with exit
status 123. Without `-fpmem` there is no limit. The states of two levels are
kept beside it. A lost worker takes its states with it, so the check ends,
exit 255. The states go between the workers, or through the coordinator,
unencrypted: keep them on the same trusted network as above.

## Library

`manyan.h` declares one entry point:

```c
#include "manyan.h"

ManyanResult r;
ManyanOptions o = {.spec = "MySpec", .check_deadlock = 1, .workers = 1, .result = &r};
int status = manyan_check(&o);   /* prints the report; returns an exit status */
```

The result is what the report says, as values to walk with `manyan.h`'s
`manyan_kind`, `manyan_field` and the rest, not text to parse:

- `r.length` states of the first counterexample the report prints whole, 0
  for none. A behavior cut short by an error rebuilding it has none.
- `r.states[i]`: a record of the variables that have a value (a successor an
  action leaves incomplete lacks some).
- `r.actions[i]`: the step into state `i`, as `TLCGet("action")` gives it,
  the initial predicate's for the first; with `r.loop`, `r.actions[r.length]`
  is the step back.
- `r.loop`: the state, from 1, the last steps back to, its own where it
  stutters; 0 for a behavior that ends.
- `r.violated`: the invariants and properties the report names violated,
  NULL-terminated.
- `r.generated`, `r.distinct`, `r.left`, `r.depth`: the counts it reports
  last, -1 where it reports none (a simulation reports only `generated`).

`o.timeout`, in seconds, and `o.memory`, in bytes, are `-timeout` and
`-memory`, 0 for none: past one `manyan_check` returns `MANYAN_TIMEOUT` or
`MANYAN_MEMORY`, with the counts so far ([limits](#limits)). They take a
thread of Manyan's, and no signal or timer of the process's. Python's
`check` takes `timeout=` and `memory=`, Rust's `Options` has them as a
`Duration` and bytes, and `run` in Python and JavaScript, as JavaScript's
`Model.load`, takes the options. Loading a model to step
(`manyan_explore`) and each step after are limited alike; one stopped by a
limit ends the model.

`ManyanOptions` grows with the options, its fields in no promised order:
name those you set, as above.

A tool with a language of its own builds a model in memory through the
IR, `manyan_ir_` calls in `manyan.h`, and checks it with
`manyan_check_ir`, with no TLA⁺ text: see
[Writing a frontend for Manyan](frontend.md). Rust's `Ir`, Python's
`manyan.IR` and JavaScript's `IR` build it too.

A program may check again, one model at a time: each check is as the
first in a process, and an error, even a parse error, returns its status
rather than exiting. The values live until the next check, which frees
what the last made as it starts.
`manyan_cancel()`, from another thread or a signal handler, stops the check
running: it returns 130 with the counts so far, and no verdict.

`-result FILE` writes the executable's result as one JSON object, its
fields those above, a count it does not report `null`. A value is written
as Apalache's ITF writes one: a boolean, integer or string as itself, a
tuple a list, a record (a function from names) an object, another
function `{"#map": [[key, value], ...]}`, a set `{"#set": [...]}`, and any
other, such as a model value, `{"#tla": text}`, TLC's text of it, which no
record is. The npm package's `run` and the Python package's `manyan.run`
give it as their languages' values; `manyan.check` gives the same from
the library, in Python's process.

FILE is whole or absent: an earlier run's is removed as the check starts,
and the new one is renamed into place. It is written however the check
ends, `-timeout`, `-memory` and `SIGINT`, `SIGTERM` or `SIGHUP` among them:
after a signal the check stops, writes FILE with its counts so far, prints
nothing more, and ends by that signal; one that has not stopped 10 seconds
later ends without it. A command refused before the check starts leaves no
FILE, as does `SIGKILL`. A FILE that is a symbolic link, a pipe or a device
is written in place.

To link the library, `manyan.c`, into another program, compile it with
`manyan-std.c` and a call of `manyan_std_init()` before `manyan_check` for the
operators of [std.md](std.md). `manyan_define` adds a native operator of your
own, as std.md shows. `make lib` builds the two as `libmanyan.so`
(`.dylib` on macOS), as the Python package loads them.

## Testing

```sh
make test              # tests/spec with 1 and with 4 workers, also checking each result against its report and each second check in a process against a first; recovery from checkpoints; a worker killed; the Python package
make test-full-disk    # each output where writing it fails, as on a full disk: said, and not exit 0
make test-too-deep     # inputs nested past the stack: StackOverflowError, not a crash
make test-javascript   # tests/spec with the WebAssembly build, but for IOExec, and its result in JavaScript (needs emcc and node)
make site              # docs/ as the site's HTML pages, with the playground, in .obj/site (needs Python-Markdown)
make test-corpus       # expressions over the module operators, against TLC's recorded answers (no Java)
make test-verdicts     # exit statuses against TLC's recorded ones, liveness among them (no Java)
make test-spec-oracle  # also runs TLC on every test (downloads tla2tools 1.8.0)
make test-sem          # builds lean/'s proofs and tests manyan-sem on tests/ref (needs Lean 4)
make mutants-sem       # checks that manyan-sem's tests catch changes to it
make test-jit          # tests/spec with -jit, each check compiled as it starts: the same reports, and with -jit-check, which must find no difference, and a planted one (needs cc)
make bless ONLY=name   # writes a test's expected output from TLC
make sanitize          # tests/spec, tests/lint, tests/fmt and -recover under UBSan (and Guard Malloc on macOS)
make fuzz              # mutated tests/spec models under the sanitizer build
make fuzz-fmt          # mutated modules formatted under the sanitizer build (idempotence + comments)
make fuzz-lint         # mutated modules linted under the sanitizer build
make fuzz-types        # random typed modules, their -typecheck outcome by Manyan and by Apalache
make fuzz-oracle       # random expressions, printed by Manyan and by TLC
make fuzz-sim          # random simulations of tests/spec models, by Manyan and by TLC
make fuzz-check        # tests/spec models checked with random options, by Manyan and by TLC
make fuzz-live         # random temporal properties under fairness, by Manyan and by TLC
make fuzz-workers      # random models past the workers' thresholds, with one worker and four
make fuzz-prove        # random expressions: TLAPS proves Manyan's value, or proves it wrong (downloads TLAPS)
make fuzz-sem          # random expressions, Manyan's value against lean/'s semantics of TLA⁺ (needs Lean 4)
make fuzz-grid         # each standard operator on each kind of value, by Manyan, TLC, and with -strict by lean/
make fuzz-model        # random models, Manyan's verdict, counts and traces against lean/'s
make fuzz-joints       # features forced together, errors in them: Manyan, lean/ and TLC (downloads it)
make fuzz-model-simulate  # the same with -simulate: each error found is one, by a behavior of the spec
make fuzz-model-symbolic  # the same, typed for Apalache, with -symbolic and a random -length
make bench             # times Manyan against TLC; writes docs/benchmark.md
make test-symbolic     # tests/symbolic with -symbolic; its wide_* models also against the explicit engine
make test-symbolic-oracle  # also runs Apalache 0.63.0 on every test (downloads it)
make bless-symbolic ONLY=name  # writes a test's expected outcome from Apalache
make full-bench-symbolic  # tlaplus/Examples' Apalache models; writes docs/symbolic-bench.md
make test-typecheck    # tests/typecheck with -typecheck
make test-typecheck-oracle  # also runs Apalache 0.63.0 on every test
make bless-typecheck ONLY=name  # writes a test's expected outcome from Apalache
make test-lint         # tests/lint with -lint
make test-lint-oracle  # also runs SANY on every test
make bless-lint ONLY=name  # writes a test's expected outcome from SANY
make test-fmt          # tests/fmt with -fmt (layout and idempotence)
make test-fmt-oracle   # also validates formatted modules with SANY
make test-tla          # tests/tla: the TLA⁺ models of the search, the evaluator and its caches, and SYMMETRY, in Manyan and TLC, with the same reports
make test-tla-slow     # also the MCSlow* models: minutes each
make test-ftlc         # tests/spec with 1 and with 4 workers on a build by FTLC, which also analyses the code (Linux on x86-64; downloads it)
```

`make test-ftlc` builds Manyan with [FTLC](https://ftlc.sh), a second
compiler, at a pinned release checked by its SHA-256, into `.obj/manyan-ftlc`.
FTLC builds its plugins into itself, so this first builds it from the
release's source with each plugin of `FTLC_PLUGINS`. The first is
[KRAMPUS](https://github.com/chadbrewbaker/krampus), pinned to a commit,
which warns of memory trouble in the C source: unbounded copies, `alloca`,
recursion, large structs passed by value and results nobody looks at, such as
`fclose`'s. It does not see a call inside a macro, and its SMT proofs cover
assembly files only, which Manyan has none of. The warnings go to
`.obj/ftlc-report.txt`. To add a plugin, add it to `FTLC_PLUGINS` and the
file that turns it on to `FTLC_SWITCHES`, with a rule that fetches it under
FTLC's `plugins/`.

A warning that `tests/ftlc_baseline.txt` does not accept fails `make
test-ftlc`. Fix it, or accept it: `make bless-ftlc` adds it under `# REASON?`,
for you to give the reason.

`tests/lint/sany` is ported from SANY's own tests in tlaplus/tlaplus by
`tests/sany_port.py`: its syntax corpus, its semantic corpora, the
modules its Java tests build, and TLC's test models, each with SANY's
outcome.

A test in `tests/symbolic` is a module and its configuration, as in
`tests/spec`, with an `options:` line for `-length`, `-deadlock` and
`-cinit`; `NAME.out` is Apalache's outcome (no error, the invariant
violated or a deadlock, with the length of the counterexample) and exit
status. With `NAME.itf.json`, `-run-dir` must write that counterexample. `tests/symbolic/apalache` is ported from Apalache's own
integration tests by `tests/apalache_port.py`. `tests/symbolic/validation` holds
the models tlaplus/ValidationTestSuite checks TLC against with Apalache,
ported by `tests/validation_port.py` as `tests/spec/validation` is. Each run is killed past
`--memory` MB resident (1000, 3000 with an oracle), and only as many run
at once as keep to half the machine's memory.

A test in `tests/typecheck` is `NAME.tla` with the modules it uses in
`NAME.files`; `NAME.out` is Apalache's outcome: `Type checker [OK]`,
`Type checker [FAILED]` with the definitions it could not type, or its
typing input error, then the exit status.

A test in `tests/spec` is `NAME.tla`: a module, then its configuration
after the line that ends the module. `NAME.out` is TLC's normalized
output and exit status. `tests/spec/tlc` holds models imported from TLC's
own test suite. `tests/spec/validation` is ported from
tlaplus/ValidationTestSuite by `tests/validation_port.py`: the models
that reach code the rest of `tests/spec` does not, and one for each of
its features.

`make fuzz` swaps, drops or repeats one to three tokens of a random test's
model (most mutants still parse) and runs the sanitizer build on it, half
the time as a random simulation; it
must end with one of Manyan's exit statuses, without a signal or a sanitizer
report. A model that fails is kept as `.obj/crash-SEED-RUN.tla`.
`make fuzz-oracle` writes random constant expressions as `ASSUME
PrintT(e)` and checks that Manyan prints what TLC prints, narrowing a
difference to one expression. `make fuzz-sim` simulates random tests'
models with random seeds and depths, with Manyan and with TLC, one
behavior of a model that prints, asks or counts `_POSSIBLE` predicates:
TLC's worker goes on past an error until it is stopped. `make fuzz-check` checks random tests' models
with random options (`-deadlock`, `-continue`, `-difftrace`,
`-nowarning`, `-view`), Manyan with one or four workers; it first
checks that Manyan takes each option TLC's `-help` lists, or that
Limitations below says why not. `make fuzz-live` checks a random
temporal property of a random state graph under random weak and strong
fairness, sometimes with an invariant, with Manyan and with TLC. Its
properties pass formulas through operator parameters, prime functions
kept in tuples and records, take actions that hold on every step, and
now and then hold an expression that fails, which shows a check that
evaluates what TLC does not, or does not evaluate what TLC does.

TLC can be wrong too, so two fuzzers check Manyan against the semantics
of TLA⁺ instead. `make fuzz-prove` takes the value Manyan prints for a
random expression `e`, `v`, and asks TLAPS to prove `e = v`, and
otherwise `e # v`: a proof of that is a value TLA⁺ says is wrong.
What TLAPS proves neither way is left out. `make fuzz-sem` asks
`lean/`, a reference semantics in Lean 4, whether `e` equals `v`; it
leaves out what TLA⁺ leaves unspecified, as `<<>>[1]` or `1 = "a"`, and
what it cannot compute, as a quantifier over `Nat`. Where the semantics
and TLC disagree on a verdict, the semantics wins; what Manyan prints
stays TLC's. `make fuzz-grid` is not random: it applies each operator
of the standard modules to each value of a table, at each argument in
turn, wrong kinds and values equal but built otherwise (`<<>>` and
`[i \in 1..0 |-> i]`) included. Manyan must print TLC's value or error,
and with `-strict` `lean/`'s value wherever `lean/` has one.
`make fuzz-model` checks random models, each with a
universe (a set of records of its variables that its behaviors stay
in), with Manyan and with `lean/`: their verdicts, their distinct
states and depth, and that each trace Manyan prints is a behavior of
the specification that shows the error. `make fuzz-model-symbolic` does
the same with `-symbolic -length L`: an invariant violated, or (where
the verdict is TLC's) a deadlock, within L steps of an initial state
must be found, by a shortest behavior. A model `-symbolic` takes over
30 seconds on is counted as too slow, not failed. `make fuzz-model-simulate` checks that each
error `-simulate` reports is one: a behavior of the specification at
least as long as the shortest that shows it. `--keep DIR` keeps each
failing model.
`make fuzz-joints` puts features of the language together in one model,
most with an expression that fails somewhere in it, and checks it three
ways: Manyan's output against TLC's, and each one's verdict against
`lean/`'s. It prints one model of each kind of disagreement, cut down
while the disagreement holds. CI runs it every 6 hours
(`.github/workflows/joints.yml`); `tests/fuzz_coverage.py` counts what
of the grammar its models write.
`tests/joints_known.txt` names the disagreements an open issue already
covers: the run prints their counts and fails only on another, or on one
whose issue is closed. A fix takes its lines out in the same pull request.

All of them take `RUNS=` (1000) and `SEED=` (1); a run with a seed is
repeatable. A case any of them finds becomes a test in `tests/spec`.
A test where TLC's verdict is wrong has a line `\* semantics: WHY`; its
expected output is Manyan's, and the oracle does not run it.

Specular, an AI agent that models the code in TLA⁺, found more bugs than the suites above; [Specular findings](specular.md) lists each with its issue, fix and release.

Each feature's design is a TLA⁺ spec in [`specs/`](../specs/README.md), checked in CI by Manyan and by TLC, before the feature is built.

## Hidden variables: \EE

TLC cannot check a property `\EE h : F`, and neither does Manyan without
`-strict`. With it, `F` of initial predicates, `[]P` and `[][A]_v` is
checked (`h`, `k` and more `\EE` within alike): a behavior satisfies
`\EE h : F` when some values of `h`, stepping also while the rest
stutters, make `F` hold of it (Lamport, *The Temporal Logic of Actions*,
(49)). So
`F` may be an instance's `Spec`, as `\EE q : Inner(q)!Spec`. Manyan
searches the state graph with the set of values `h` may have; the property
is violated, `Temporal properties were violated` (exit 13), when a behavior
leaves none, and the trace is that behavior.
`\AA h : F` and `~\EE h : ~F` are not checked: TLC's error, as without
`-strict`.

- `F` must say the values of `h` as `Init` and `Next` say a variable's:
  `h = e` or `h \in S` initially, and `h' = e`, `h' \in S` or
  `UNCHANGED h` in every step `[A]_v` allows, before `h'` is read.
- `h` may have at most 1024 values after one behavior. A counter that steps
  while the rest stutters has no end of them, and is an error.
- The search's nodes are a state and a set of `h`'s values, exponentially
  many in the values at worst; past 2^24 it is an error
  ([cost](ee-design.md#cost)).
- `F` with `WF`, `SF` or `<>` is not checked, nor is `\EE` with `SYMMETRY`,
  a `VIEW`, `-simulate`, `-dfid` or `-symbolic`.
- `\EE` is checked without the specification's fairness, which must be `WF`
  and `SF` conditions of subactions of `Next`, so that it is machine closed:
  on each state of the graph, every step of their actions is a `Next` step.
  Else, or with a constraint, `\EE` is refused.
- `manyan-sem` does not decide `\EE` yet.

To check a refinement instead of `\EE`, with history, stuttering and
prophecy variables, see [refinement.md](refinement.md).

## Machine closure: -strict -lint

A specification `Init /\ [][Next]_v /\ L` is machine closed when `L` adds
no safety property to `Init /\ [][Next]_v`: every finite behavior of it can
go on to a behavior that satisfies `L`. One that is not may rule out steps
that `Next` allows, and no check says so. It is machine closed if `L` is a
conjunction of `WF` and `SF` conditions on subactions of `Next`
(*Specifying Systems* §8.9). `-strict -lint` warns, for each definition of
the module that conjoins an initial predicate and `[][Next]_v`, of

- a `WF_v(A)` or `SF_v(A)` whose `A` is not written as a subaction of
  `Next`: with definitions expanded and put in disjunctive normal form,
  `\E` passed through, some disjunct of `A` has all the conjuncts of no
  disjunct of `Next`;
- a liveness condition that is not a `WF` or `SF` condition, as `<>P`,
  `[]<>P`, `P ~> Q` or a disjunction of fairness conditions.

It judges what is written, not the states: an `A` that is a subaction only
for what is reachable is warned of too, a bound identifier of `Next` stands
for any expression, a definition is expanded only where its arguments are
bound identifiers, and an action of more than 256 disjuncts is not judged.
The warnings change no exit status.

## TLA⁺ or TLC: -strict

Manyan answers as TLC does. Where TLC's answer is not what TLA⁺ defines,
`-strict` gives TLA⁺'s instead, as `manyan-sem` (`lean/`) decides it.
[docs/strict.md](strict.md) is the record: what the flag is, how it works,
a table of each difference with its reason, and examples. A new difference
adds its row there. Where `-strict` does not yet give `manyan-sem`'s value,
it gives TLC's error (`make fuzz-grid` finds each): an integer past 480
bits, or one past 64 bits given to an operator that is not arithmetic or a
comparison.

## Limitations

Not supported, by decision, each for the reason given:

- the proof language: TLC checks no proof, and neither does Manyan. It
  parses and resolves proofs as SANY.
- `-debugger` and `-debug`: the first serves TLC's state to a debugger
  front-end, as the TLA⁺ VSCode extension, over the Debug Adapter
  Protocol; the second prints TLC's own internals.
- `-dumpTrace tlc` and `-loadTrace tlc`, which write and read a trace in
  Java's serialization: `-dumpTrace json` and `-loadTrace json` keep the
  same behavior in an open format. `-dumpTrace`'s other formats are
  written by CommunityModules' operators that Manyan does not have.
- a model value in IOUtils' `IOSerialize` and `IODeserialize`: TLC
  writes one as its index in the run's table of model values, which
  another run does not share. A check that writes or reads one stops,
  saying so; other values are written as TLC writes them.
- TLC's checkpoints, which are its JVM's (Manyan's `-recover` reads its
  own), and TLC's distributed mode, which [`-coordinator` and
  `-join`](#workers-on-other-machines) replace with Manyan's own.
- the checks of temporal properties during the search on a state space
  without end: TLC makes them at its progress reports, by the clock, the
  first a few seconds in; Manyan by the states, at the first level of the
  search by which 1024 are expanded, then once 2^20 are and at each four
  times as many. (an
  evaluation error in a property from 2^16, each time they double; a
  property's `PrintT` prints at each of those), so the
  two stop at other states, with other counts and traces, but a model gives
  Manyan the same ones each time (with `-minimize`, Manyan checks only once
  the search ends; with `-lncheck final` only a finite counterexample stops
  it). A violation the first check finds is not reported there
  but at 8192 states, so that an invariant or a deadlock failing before is
  reported instead, as TLC reports it where no progress report has come. The 8192 is
  measured (racknerd, `-workers 1`): of the arena's 99 models with a
  `PROPERTY`, TLC is still running at its first check, 3 s in, on 41, and has
  expanded by then 273 states at the tenth percentile, 2694 at the median and
  10863 at the ninetieth; 8192 covers 4 in 5 of them. A violation is looked for during the search only where every
  property and fairness condition depends on the states alone: with one that
  reads `TLCGet` or `TLCSet`, draws a random value or prints, Manyan checks
  them once the search ends, as a state not yet expanded has no
  `TLCGet("queue")` to give. A model that violates a liveness property, and
  an invariant or a deadlock in a state the search would expand only after the
  report (past 8192 states, where the property breaks among the first 1024),
  is reported for the property, where TLC ending before its first progress
  report reports the other; `-lncheck final` reports the same as TLC. No flag
  gives the early report of 0.38.3, on the check that finds it;
  `MANYAN_LIVE_LEVEL=1024` in the environment does, each later check then
  coming four times as far (4096, 16384 and on), which can cost a model that
  holds up to half its search again. A check that
  never ends otherwise, as one with `-continue` reporting a
  violated invariant at each state, stops at another state than TLC's.
- an invariant that fails to evaluate on an initial state under `-dfid`:
  TLC reports the error and exits 0, without its nested expressions;
  Manyan exits 75 and prints them, as both do searching breadth-first.
- `-dfid`'s order: TLC picks the initial state and the successor to
  search next at random, so where a state is reached on several paths
  its counts and traces change from run to run. Manyan takes the first.
- `-terse` where Manyan has computed what TLC keeps: a function TLC
  keeps lazy prints in full once Manyan has had it in full, and an error
  that compares a set prints it in full, as TLC does where it enumerates
  it, but not always where TLC does.
- some errors on a value of the wrong kind, as `make fuzz-grid` finds
  them. TLC builds `S \X T`, `SUBSET S`, `[a : S]` and `[S -> T]`
  without checking that `S` and `T` are sets, and fails only where it
  uses one, with an error that depends on the use and on the value (and
  is often a Java failure, as "Shouldn't call isEmpty()"); Manyan fails
  at once, as it builds it. So TLC's `Len(<<SUBSET 0>>)` is 1 and its
  `Cardinality(SUBSET <<1, 2>>)` is 4, where Manyan stops at an error.
  Matching TLC would carry such a non-set into every use of the four
  kinds of set. And where TLC holds a function or set unsorted (a
  function in the order it was written, as `2 :> 1 @@ 1 :> 2`; a set it
  computed and has not sorted, as `{x : x \in S}` or a `LET`'s; the
  domain of `[x \in S |-> e]`, `S` written as a set of other than
  numbers or strings, applied or in an `EXCEPT`), Manyan holds it
  sorted: seeking a value of another kind in it names another element
  than TLC's, or says "compare" where TLC says "check equality". The
  verdict is the same.
- where an error stops a simulation, Manyan counts the states and
  behaviors generated up to it. TLC's worker runs on until the error
  stops it, so its counts are larger, and vary from run to run.
- the configuration's `_PERIODIC` is evaluated, as TLC does, at a
  simulation's last progress report; TLC evaluates it at its report each
  minute too, which Manyan does not print. `_RL_REWARD` is read only by
  TLC's reinforcement learning simulation, which a Java property turns
  on and which learns by TLC's fingerprints. `_POSSIBLE` is not read
  with `-symbolic`.
- TLC's check of a temporal property under `SYMMETRY` or a `VIEW`: from
  a state its graph keeps one step to each state kept, the first its
  table holds, so where a violation takes another step to it, TLC misses
  the violation, as its warning says it may. Manyan keeps each step, and
  a cycle it reports meets the property's negation and the fairness on
  the same steps.
- TLC picks its fingerprints' polynomial at random on each run, so a
  temporal property's counterexample, the order in which what its
  conditions print shows, `TLCFP`, and the draws of
  `RandomElement`, `RandomSubset` and `RandomSetOfSubsets` in `Init` and
  `Next` when model checking, which TLC seeds with the state's
  fingerprint, change from run to run. Manyan takes TLC's first, or the
  one `-fp` gives, and so prints what TLC prints with the same `-fp`.
  TLC fingerprints a model value by its name's index in its table of
  names, which the configuration's begin; one `TLCModelValue` makes is
  indexed after the names SANY reads, and Manyan's index is another.

In a simulation
that stops at an error before its last behavior, TLC's worker goes on
with the next one while the behavior is printed, so its `Print` output
may come between the states; Manyan stops at the error. There a temporal
property is checked on the whole graph of each behavior, where TLC may
miss a counterexample of a property such as `P ~> Q`, or report another.
A simulated behavior prints each record with its fields in the standard
order; TLC prints a record in its constructor's order until it first
compares or fingerprints it, which it does as it goes. Real numbers
(`Reals`, decimals), `\AA`, and `\EE` (but with [`-strict`](#hidden-variables-ee)) give TLC's errors, as TLC cannot
check them either. `RandomElement`, `RandomSubset` and
`RandomSetOfSubsets` draw as TLC in a simulation, and in the assumptions
and constants when model checking. SANY also parses `\A <<>> \in S :
P`, a tuple of no names, and a label named with an instance's prefix,  `A!B!l(x) :: e`
([tlaplus#888](https://github.com/tlaplus/tlaplus/issues/888),
[#885](https://github.com/tlaplus/tlaplus/issues/885)); Manyan rejects both.
Where *Specifying Systems* gives a value TLC does not, Manyan follows
TLC, and the book with `-strict` ([TLA⁺ or TLC](#tla-or-tlc--strict)).
`"ab"[1]` fails in both: TLA⁺ leaves a character open. And where the book has no formula, Manyan, as TLC, may check one:
`<>(1 * x' = 2)` is `<>` of an action (§17.2), but TLC's `Naturals`
writes `*` with a body that uses neither operand, so SANY finds the
action constant.
`[<<>> EXCEPT !["a"] = 1]` is `<<>>`, with TLC's warning that the
`EXCEPT` names a key outside the domain, as TLC gives it for
`[i \in {} |-> 1]`, the same value; TLC fails on the tuple `<<>>`,
which Manyan, holding both alike, does not yet tell apart.

Where Manyan does not answer as TLC on its bugs (#859), each with its module
and a configuration of `INIT` and `NEXT`:

- `LongestCommonPrefix` of two strings, one a prefix of the other, fails in
  TLC's Java method.

  ```tla
  EXTENDS Sequences, TLC, SequencesExt
  ASSUME PrintT(LongestCommonPrefix({"abz", "ab"}))
  VARIABLE v
  Start == v = 0
  Step == UNCHANGED v
  ```

  TLC: `Attempted to apply the operator overridden by the Java method ...
  Index 2 out of bounds for length 2`, exit 10. Manyan: prints `"ab"`,
  exit 0.
- A module of your own with a standard module's name is, in TLC, read by
  the other standard modules too.

  ```tla
  ---- MODULE local_tlc ----
  EXTENDS TLC
  ASSUME Extra = 4
  VARIABLE v
  Start == v = 0
  Step == UNCHANGED v
  ====
  ---- MODULE TLC ----
  Extra == 4
  ====
  ```

  TLC: six semantic errors in `TLCExt`, ``Unknown operator: `PrintT'``,
  exit 150. Manyan: reads yours for your module only, no error, exit 0.
- With `-strict`: one `RECURSIVE` declaration for a state operator and an
  action operator gives both the action's level in TLC. Manyan accepts it by
  default too, until #867 makes the default refuse it as TLC does.

  ```tla
  EXTENDS Naturals, Sequences
  VARIABLE word
  RECURSIVE Size(_), Keep(_)
  Size(s) == IF s = <<>> THEN 0 ELSE 1 + Size(Tail(s))
  Keep(s) == IF s = <<>> THEN word' = word ELSE Keep(Tail(s))
  Boot == word = <<>>
  Move == IF Size(word) < 2 THEN word' = Append(word, "x") ELSE Keep(<<1, 2>>)
  Short == Size(word) < 5
  ```

  With `INVARIANT Short`, TLC: `The invariant Short is not a state
  predicate`, exit 76. Manyan: no error, 3 distinct states, exit 0.
- TLC fingerprints a string by the low byte of each character, so two
  strings that differ only above it make one state.

  ```tla
  VARIABLE pick
  Boot == pick \in { <<"B", TRUE>>, <<"ł", TRUE>> }
  Hold == pick' = pick
  ```

  TLC: `2 states generated, with 1 of them distinct`. Manyan: `2 distinct
  states generated`. Both exit 0, TLC having not checked one state.
- A `SYMMETRY` definition that is no set of permutations fails in both, exit
  255, TLC while it compares the elements.

  ```tla
  VARIABLE a
  I == a = 0
  N == a' = a
  Sy == {2, "s"}
  ```

  With `SYMMETRY Sy`, TLC: `Attempted to compare string "s" with non-string`.
  Manyan: `The symmetry operator must specify a set of functions.`
- A violating behavior with a state TLC cannot find again, because its step
  reads a register that has changed since: after the states it has, TLC dies
  of its own `NullPointerException`, exit 12.

  ```tla
  EXTENDS Naturals, TLC
  VARIABLE pos
  Boot == pos = 5 /\ TLCSet(9, "none")
  Move == pos = 5 /\ \/ pos' = 8
                     \/ TLCGet(9) = "far" /\ pos' = 6
  Near == pos < 7
  Note == TLCSet(9, IF pos = 8 THEN "far" ELSE "near")
  NotFar == pos # 6
  ```

  With `CONSTRAINT Near` and `INVARIANT Note NotFar`, Manyan reports `Failed to
  recover the initial state from its fingerprint.` with the state, and exits 1,
  as for any state it cannot find again.
- An operator of a standard module named through a parameterised instance:
  TLC hands the instance's arguments to the operator's Java method (#1099).

  ```tla
  VARIABLE y
  I(v) == INSTANCE Base WITH x <- v   \* Base: EXTENDS TLC, Sequences; VARIABLE x
  Start == y = 0
  Step == UNCHANGED y
  Short == I(5)!Len(<<1>>) = 1
  ```

  With `INVARIANT Short`, TLC: `Attempted to apply the operator overridden by
  the Java method ... array is not of length 1`, exit 75. Manyan: no error,
  exit 0, which is correct. With `I(5)!TLCEval(1) = 1` TLC gets the argument,
  5, and reports the invariant false.

Known gaps, not decisions, each to be closed:

- Under a `VIEW`, a function, a filter or a union over an infinite set that
  the view leaves out is refused (`fingerprint an operator` for a function
  over `Nat`), where TLC accepts it; a set such as `STRING`, `SUBSET Nat` or
  `[S -> Nat]` is kept (#400). With `INIT`, `NEXT` and `VIEW Clock`, TLC
  passes this and Manyan exits 75:

  ```tla
  EXTENDS Integers
  VARIABLES price, hour
  Start == price = [n \in Nat |-> 3 * n] /\ hour = 9
  Step == hour < 11 /\ hour' = hour + 1 /\ UNCHANGED price
  Clock == hour
  ```
- An `e` of `{e : <<a, b>> \in S}` or `[<<a, b>> \in S |-> e]` that names
  `a` or `b` is TLC's error on an element that is no pair, even where it
  does not evaluate them there (`IF FALSE THEN a ELSE 0`).

- In a simulation, a temporal property's conditions print where Manyan
  evaluates them on the behavior's product, not each time TLC's
  simulator does.
- With `-continue`, after the exception TLC reports past a temporal
  property's finite counterexample, it prints again what the last
  state's actions print, after the behavior up to it; Manyan does not.
- Where TLC fails with a Java exception or hangs, Manyan reports what
  the model does instead. So with `TLCSet` in a temporal property: TLC,
  model checking, fails on its simulator, which only a simulation has.
- TLC stops at a variable of the state inside some `TLCEval`, as in
  `x' = TLCEval(0 * x)`, with "the identifier x is either undefined or not
  an operator". Manyan gives the value.
- With temporal properties, `-dump dot FILE` writes the state graph as
  TLC does; TLC also writes `FILE_liveness.dot`, its graph of states and
  tableau nodes named by its fingerprints, which Manyan does not. A
  property `[]P` whose `P` is a LET defining an action TLC checks as a
  temporal property, with the same verdict, where Manyan checks it as an
  invariant: TLC's `-dump FILE` then writes each state again after its
  successors.
- With some `-fp` seeds, TLC closes a liveness counterexample whose cycle
  ends where it starts, in its state but not its tableau node, by
  printing that state again and `State N: Stuttering` with the cycle's
  first number, and, without fairness, its warning that the stuttering
  may come of that, where Manyan prints `Back to state N`. Both are
  behaviors that violate the property.
- TLC keeps a set it makes unsorted until it must sort it, and tests
  membership in it by comparing each element in turn for equality.
  Manyan sorts a set whose elements compare as it makes it, and keeps it
  as TLC does only where they do not, as `{1, "a"}`, or where it is
  written in place, as in `1 \in {"a", "b"}`. So where membership in
  another such set fails, Manyan reports the error TLC reports for a
  sorted set: `{1, "a"} \cap {"a"}` fails in TLC comparing "a" with 1
  for equality ("Attempted to check equality of string "a" with
  non-string"), and in Manyan comparing 1 with "a" ("Attempted to
  compare integer 1 with non-integer"). So too where a value of another
  kind is tested for membership in a set TLC has not sorted, an operand
  of `\cup`, as in `3 \in (SUBSET (1..7)) \cup {{3}}`, or the domain of
  a function not yet computed, as `LET g == [x \in {"a", "b"} |-> 1] IN
  g[{1}]`: TLC names the set's first element written, Manyan the one its
  search compares first.
- Manyan stores a state's sets by their elements, so a successor made
  from a stored state holds a variable it leaves unchanged by its
  elements, where TLC holds the set it was made as: `-dump` prints
  `SUBSET (1..7)` of such a state by its 128 elements, where TLC prints
  it as written (Standard §7.6). A trace and a counterexample rebuild
  their states as TLC does, and print as TLC.
- A property `\A x \in S : P` is checked part by part, for each `x`,
  where `S` is constant. TLC splits it wherever `S` evaluates with no
  state, which a variable inside a function it has not built yet does not
  stop: of `Variant("T", v)`, Apalache's `[t \in {"T"} |-> v]`, it takes
  `DOMAIN` with no state. Manyan splits where `S` has no variable. A part
  that is `FALSE` is then TLC's `The spec is trivially false`, where
  Manyan reports the property violated by the initial state.
- Four of tlaplus/Examples print other output than TLC, for the reasons
  the [full benchmark](fullbench.md) gives.
- `-symbolic` and `-typecheck`: what Apalache does that they do not is in
  [Apalache gaps](apalache-gaps.md).
- A module's PlusCal translation is checked as SANY checks it, for
  `-lint` and a check alike: a translation older than its algorithm
  (4803, 4804, 4805), labels the translator would add, symbols it would
  rename. Where the translator fails on the algorithm, SANY prints why
  (`Unrecoverable error`) and may still warn; Manyan prints it, and
  warns, for an assignment to what is no variable of the algorithm and
  for a token the parser expected and did not find (`Expected "begin"
  but found "{"`, a `;` left out), and otherwise says nothing for that
  module. So too where SANY would fail
  as it writes the translation, and for a module SANY reads first by
  `INSTANCE` and later by `EXTENDS`, which SANY checks and Manyan does
  not.
