# Quint through Manyan

Quint checks a model with one of two checkers, TLC or Apalache. This page
measures whether Manyan can stand between them: Quint hands a model to Manyan,
Manyan runs the checker that `-backend NAME[@VERSION]` names
([backends.md](backends.md)), and Quint gets the checker's verdict, trace and
exit status back as it reads them today. The hand-off itself is not built. This page is a
measure of what works now, the gaps, and the plan that closes them; two of its steps are
general features of Manyan, built: `-length N` for a checker of TLC's family, and `-run-dir DIR` for
its counterexample ([backends.md](backends.md#options-that-depend-on-the-checker)). Manyan is
before 1.0, so all of this can change. The design is the TLA⁺ spec in
[`specs/quint-routing`](../specs/quint-routing/QuintRouting.tla).

Measured on Linux x86-64 with Quint 0.35.1, Manyan 0.40.2, Apalache 0.62.4
(Quint's own default), TLC 1.8.0-pre+26dcc43, tlc-rs 0.10.1 and bbcvc-tla-rs
0.3.0. 32 Quint commands, each run straight and through Manyan. The cells
`B` and `I` were measured again with Manyan 0.40.3 and `-length` and `-run-dir`.

## Count

Combinations are a Quint command and a checker. There are 177 of them: 32
commands against five checkers (Manyan's own check, `tlc`, `apalache`, `tlc-rs`,
`bbcvc-tla-rs`), and Apalache a second time, with Quint's own JSON request, for
the commands Quint sends to Apalache. A combination is equal when the answer
through Manyan has the verdict Quint reads from the checker straight (ok,
violation, or failure), a trace when there is a violation, and, where Quint
writes ITF, the same ITF.

| | equal | of |
|---|---:|---:|
| Quint 0.35.1 to Manyan, as it is: no way to hand a request over | **0** | 177 |
| the request Quint builds, given to `manyan` by hand, today | 41 | 177 |
| the same, with `Apalache.tla` and `Variants.tla` beside the spec | 133 | 177 |

`Apalache` and `Variants` are now built in, and `-backend` gives them to a
checker with a library path, so the second row no longer needs the files and
the third is what it is expected to be. The counts of this page are from 0.40.2
and are not measured again; the 72 cases of row A in
[quint-gaps.md](quint-gaps.md#how-manyan-is-measured), on the TLA⁺ Quint
writes for `verify --backend tlc`, are measured again, and equal with `manyan`
and with `manyan -backend tlc`.

The first row is the count of the goal. It is 0 because Quint has no way to
reach Manyan (`quint verify --help` lists the backends `apalache`, `tlc` and
`veil`, and `manyan -help` has no option for a server endpoint). The other two
rows are what Manyan does with the request once it has it: each equal cell
there is one the plan does not have to build. The 9 cells that `-length` and `-run-dir`
made equal (legend `B` and `I`) are in the second of them only: the request
carries `-length N` for Quint's `--max-steps N` (10 if it gives none), and
`-run-dir` for `--out-itf`, as a hand-made request would (plan, step 4).

Not measured, and not in the 177: `quint run` (it simulates with Quint's own
evaluator and calls no checker); Quint's `--backend veil`; the other twenty
checkers `manyan -backend-list -all` names (`aemiformal`, `diodor`, `dive`,
`everystate`, `fasttlc`, `irontla`, `moon-tla`, `statehound`, `stla`,
`taehoon-tla-rs`, `tla-lean`, `tla-mc`, `tla-rs`, `tla-ts`, `tlac`, `tlago`,
`tlaplusplus`, `tlc-static`, `tlx`, `warpspec`) and the `manyan` id; other
versions of the four; Quint commands it stops on before it calls a checker
(`--init nonExistentInit` gives `QNT404`), which Manyan cannot change.

## What Quint does

From `quint/src/verify.ts`, `tlc.ts`, `apalache.ts` and `cliReporting.ts`.

| path | request | answer | exit |
|---|---|---|---|
| `verify --backend tlc` | the IR goes to Apalache's server (command `TLA`) and comes back as TLA⁺ that `EXTENDS ... TLC, Apalache, Variants` and assigns with `x' := e`. Quint writes `INIT q_init`, `NEXT q_step`, `INVARIANT q_inv` and `PROPERTY q_temporalProps` as the `.cfg`, and runs `java -cp apalache.jar tlc2.TLC -deadlock -workers auto -metadir DIR Module.tla` | TLC's exit status (0, 10 to 14, other) and the line `Invariant X is violated`; the trace is TLC's text. No ITF | Quint's own: 0 or 1 |
| `verify` (Apalache) | the IR as JSON (`format: qnt`) in a gRPC call `CmdExecutor.Run` with `cmd: CHECK` to `--server-endpoint` (default `localhost:8822`, started from `--apalache-version` if nothing answers). The config holds `length` (`--max-steps`), `init`, `next`, `inv`, `temporal` and `tuning.search.simulation` (`--random-transitions`) | JSON: a counterexample as ITF, `Error` or `Deadlock`, or a pass failure | Quint's own: 0 or 1 |
| `--inductive-invariant` | Apalache only: three `CHECK` calls (the initial states, one step, the implication) | as above | as above |
| `--observation` | the observation is an invariant; Quint reads a violation of it as "observed" | as above | as above |

Quint's TLC path does not read `--max-steps`, `--inductive-invariant` or
`--random-transitions` (`verifyWithTlcBackend`) and says nothing of them:
`quint verify violateOnFive.qnt --backend tlc --invariant inv --max-steps 3`
finds the violation at step 5, where Apalache passes. Quint's TLA⁺ needs Apalache even for TLC, so
"install only Manyan" means Manyan must fetch Apalache, or write that TLA⁺ itself.

## Table

`=` is equal. Each cell is *as it is / with the two modules*. The letters name
the first thing that differs:

- `M`: `Apalache.tla` or `Variants.tla` not found (Manyan's explicit check and every `-backend` TLC-family checker, in 0.40.2, which the cells are measured on; Apalache and `manyan -symbolic` had them built in).
- `F`: a flag of Quint's with no counterpart in the request: it is dropped, and the check runs without it.
- `B`: bounded against unbounded: Quint's Apalache stops at `--max-steps`, a TLC-family checker explores every state; with no invariant it does not end in 60 s. Closed by `-length N`: no cell has it now.
- `I`: the checker writes no ITF (`--out-itf`). Closed by `-run-dir DIR`: no cell has it now.
- `R`: the checker rejects the request: TLC-family checkers a spec with no variable; Apalache a temporal property with fairness.
- `T`: a violation with no trace.
- `N`: Apalache's command line does not read Quint's JSON (exit 150), and `-backend apalache` refuses the invariant name `q::inv` before it runs anything.
- `-`: not run, as Quint sends no JSON for a TLC request.

| row | Quint straight | verdict | manyan | tlc | apalache (TLA+) | apalache (IR) | tlc-rs | bbcvc-tla-rs |
|---|---|---|---|---|---|---|---|---|
| `violate` | `quint verify violateOnFive.qnt --backend apalache  --invariant inv` | violation, exit 1 | =/= | M/= | =/= | N | M/= | M/= |
| `violate-tlc` | `quint verify violateOnFive.qnt --backend tlc  --invariant inv` | violation, exit 1 | M/= | M/= | =/= | - | M/= | M/= |
| `maxsteps-apa` | `quint verify violateOnFive.qnt --backend apalache  --invariant inv --max-steps 3` | ok, exit 0 | =/= | M/= | =/= | N | M/= | M/= |
| `maxsteps-tlc` | `quint verify violateOnFive.qnt --backend tlc  --invariant inv --max-steps 3` | violation, exit 1 | M/= | M/= | =/= | - | M/= | M/= |
| `pass` | `quint verify properties.qnt --backend apalache --main properties --max-steps 3 --invariant nonNegative` | ok, exit 0 | =/= | M/= | =/= | N | M/= | M/= |
| `pass-tlc` | `quint verify tlcCounter.qnt --backend tlc  --invariant inv` | ok, exit 0 | M/= | M/= | =/= | - | M/= | M/= |
| `initstep` | `quint verify defaultOpNames.qnt --backend apalache  --init myInit --step myStep` | ok, exit 0 | =/= | M/R | =/= | N | M/R | M/R |
| `invariants` | `quint verify properties.qnt --backend apalache --main properties --max-steps 3 --invariants nonNegative belowFive` | ok, exit 0 | =/= | M/= | =/= | N | M/= | M/= |
| `invariants-tlc` | `quint verify properties.qnt --backend tlc --main properties --max-steps 3 --invariants nonNegative belowFive` | ok, exit 0 | M/= | M/= | =/= | - | M/= | M/= |
| `noinv` | `quint verify violateOnFive.qnt --backend apalache  --no-invariant` | ok, exit 0 | =/= | M/= | =/= | N | M/= | M/= |
| `deadlock` | `quint verify deadlock.qnt --backend apalache  ` | violation, exit 1 | =/= | M/= | =/= | N | M/= | M/= |
| `deadlock-tlc` | `quint verify deadlock.qnt --backend tlc  ` | ok, exit 0 | M/= | M/= | =/= | - | M/= | M/= |
| `temporal-ok` | `echo y \| quint verify temporalTest.qnt --backend apalache  --temporal eventuallyOne` | ok, exit 0 | =/= | M/= | =/= | N | M/= | M/= |
| `temporal-ok-tlc` | `quint verify temporalTest.qnt --backend tlc  --temporal eventuallyOne` | ok, exit 0 | M/= | M/= | =/= | - | M/= | M/= |
| `temporal-bad` | `echo y \| quint verify temporalTest.qnt --backend apalache  --temporal eventuallyZero` | violation, exit 1 | =/= | M/= | =/= | N | M/= | M/= |
| `temporal-bad-tlc` | `quint verify temporalTest.qnt --backend tlc  --temporal eventuallyZero` | violation, exit 1 | M/= | M/= | =/= | - | M/= | M/= |
| `inductive` | `quint verify ewd840.qnt --backend apalache --main ewd840_3 --invariant TerminationDetection --inductive-invariant "TypeOK and Inv"` | ok, exit 0 | F/F | M/F | F/F | N | M/F | M/F |
| `main-tlc` | `quint verify ewd840.qnt --backend tlc --main ewd840_3 --invariant TerminationDetection` | ok, exit 0 | M/= | M/= | =/= | - | M/= | M/= |
| `random` | `quint verify violateOnFive.qnt --backend apalache  --invariant inv --random-transitions` | violation, exit 1 | F/F | M/F | F/F | N | M/F | M/F |
| `outitf` | `quint verify violateOnFive.qnt --backend apalache  --invariant inv --out-itf out.itf.json` | violation, exit 1 | =/= | M/= | =/= | N | M/= | M/= |
| `observation` | `quint verify properties.qnt --backend apalache --main properties --max-steps 3 --observation two` | ok, exit 0 | =/= | M/= | =/= | N | M/= | M/= |
| `observation-tlc` | `quint verify properties.qnt --backend tlc --main properties --max-steps 3 --observation two` | ok, exit 0 | M/= | M/= | =/= | - | M/= | M/= |
| `apa-config` | `quint verify deadlock.qnt --backend apalache  --apalache-config apa.json` | ok, exit 0 | F/F | M/F | F/F | N | M/F | M/F |
| `tlc-config` | `quint verify violateOnFive.qnt --backend tlc  --invariant inv --tlc-config tlc.json` | violation, exit 1 | M/= | M/= | =/= | - | M/= | M/= |
| `endpoint` | `quint verify violateOnFive.qnt --backend apalache  --invariant inv --server-endpoint localhost:8837` | violation, exit 1 | F/F | M/F | F/F | N | M/F | M/F |
| `ex-binsearch` | `quint verify BinSearch.qnt --backend apalache --main BinSearch10 --invariant Postcondition` | ok, exit 0 | =/= | M/= | =/= | N | M/= | M/= |
| `ex-booleans` | `quint verify booleans.qnt --backend apalache  ` | ok, exit 0 | =/= | M/= | =/= | N | M/= | M/= |
| `ex-ewd840-live` | `quint verify ewd840.qnt --backend tlc --main ewd840_3 --temporal liveness` | ok, exit 0 | M/= | M/= | R/R | - | M/= | M/= |
| `ex-ewd840-false` | `quint verify ewd840.qnt --backend tlc --main ewd840_3 --temporal falseLiveness` | violation, exit 1 | M/= | M/= | R/R | - | M/= | M/= |
| `ex-weak` | `quint verify weakFairness.qnt --backend tlc  --temporal notDoneLeadsToDone` | ok, exit 0 | M/= | M/= | R/R | - | M/= | M/= |
| `ex-strong` | `quint verify strongFairness.qnt --backend tlc  --temporal eventuallyHundredDegrees` | ok, exit 0 | M/= | M/= | R/R | - | M/= | M/= |
| `missing` | `quint verify violateOnFive.qnt --apalache-version 99.99.99 --invariant inv` | failure, exit 1 | =/= | =/= | =/= | - | =/= | =/= |

A violation's trace is compared by its number of states where the checker is
Quint's own (TLC family against Quint's TLC, Manyan's `-symbolic` and Apalache
against Quint's Apalache), and by being there otherwise. A temporal
counterexample is compared by being there: TLC with `-workers auto` gives
another loop each run. `observation` cells are equal when the checker reports a
violation of the observation's invariant, which Quint reads as "observed"; the
line `Invariant X is violated` is the one Quint looks for, and Manyan prints it.

A missing checker is reported by each of the five, not read as a pass:
`manyan -backend NAME@99.99.99 violateOnFive` exits 255 (the row `missing`),
and a checker killed by a signal is 255 too (`manyan: tlc killed by signal 9;
reporting 255`). Quint reads both as a failure, as it reads its own failure to
fetch Apalache.

## Gaps

By cells still unequal, most first. Each number is of the 44 that differ with the
modules (53 before `-length` and `-run-dir`).

1. **No hand-off** (177 of 177 end to end). Quint 0.35.1 has no `--backend manyan` and Manyan serves no endpoint for Quint's Apalache client.
2. **The two modules** (83 cells, as it is). Quint's TLA⁺ names `Apalache` and `Variants`. Manyan's explicit check said `Cannot find source file for module Variants`, and the TLC-family checkers failed the same way, exit 150. With both files beside the spec, 83 more cells are equal. Manyan now has them built in for every check, and gives them to a checker with a library path ([manual.md](manual.md#type-checking-experimental), [backends.md](backends.md#installed-modules)).
3. **Flags with no counterpart** (20): `--inductive-invariant`, `--random-transitions`, `--server-endpoint`, `--apalache-config`. `-backend apalache` has no option for Apalache's `simulate` or a config file. Quint's config `{"checker": {"no-deadlock": true}}` turns off the deadlock check, and the request given to Manyan keeps it: it says violation, exit 11, where Quint says ok.
4. **Quint's own request reaches only Apalache's server** (17). Apalache's command line cannot read the IR (`apalache-mc check --init=q::init --next=q::step --inv=q::inv spec.json` exits 150: `Error parsing file`), so the IR can only travel over gRPC, and `-backend` runs the command line.
5. **Bounded and unbounded** (0, was 6). `--max-steps 3` is a pass in Apalache and `-backend tlc` reported the violation at step 5, and with `--no-invariant` a TLC-family run on a counter did not end. Closed by `-length N`, which a TLC-family checker is given as a generated depth constraint ([backends.md](backends.md#options-that-depend-on-the-checker)): with `-length 3` the 6 cells are equal (`violateOnFive`: `-length 3` is ok, `-length 4` a violation, as Apalache; `-length 10` with no invariant ends, ok).
6. **No ITF from a TLC-family checker** (0, was 3). Closed by `-run-dir DIR`, which writes the text trace as ITF: the same 5 states as Quint's `--out-itf`, for TLC, tlc-rs and bbcvc-tla-rs.
7. **Checker limits** (7, not closable by routing): TLC-family checkers reject a module with no variable (3); Apalache rejects fairness in a temporal property (4), with exit 255. Each is an error, not a pass.

## Plan

In this order. Each step's count is the end-to-end count after it, of 177.

| step | count |
|---|---:|
| 0. Now | 0 |
| 1. **`Apalache` and `Variants` built in for model checking and for `-backend`**, built: the explicit check finds them as `-typecheck` does, and `-backend` gives a checker with a library path a scratch directory that holds them with the links to `tlasm_modules/` ([backends.md](backends.md#installed-modules)). Raises the request given by hand, not the end-to-end count | 0 (by hand: 41 to 124, expected) |
| 2. **Manyan serves Quint's Apalache endpoint**: gRPC `CmdExecutor.Run` with server reflection at `--server-endpoint`, `CHECK` and `TLA` passed to an `apalache-mc server` that Manyan installs with `-backend-install apalache@VERSION` (`--apalache-version`). Quint's JSON reaches Apalache in its own form, with no change to Quint | 17 |
| 3. **`quint verify --backend manyan`** forwards `-backend NAME[@VERSION]`: the TLC-family checkers get the TLA⁺ from step 2's `TLA`, with a file and a `.cfg` as in the table, and the modules of step 1; Apalache is step 2's. This is a change in Quint's repository: ask its maintainers before starting | 141 |
| 4. **A flag map for each checker**, in [backends.md](backends.md#options): `--max-steps` to `--length`, `--init` and `--step` to the `.cfg`, `--invariant(s)`, `--temporal` and `--observation` to `INVARIANT` and `PROPERTY`, `--random-transitions` to `-simulate` or Apalache's `simulate`, `--apalache-config` keys (`no-deadlock` to `-deadlock`), `--inductive-invariant` as three runs in the order Quint makes them, `--server-endpoint` read by step 2. A flag a checker has no counterpart for is refused and nothing runs | 161 |
| 5. **An explicit-state meaning for bounds** (built: `-length N`, [manual.md](manual.md#bounded-search)): `--max-steps N` is a depth bound of N steps, for a TLC-family checker as a generated depth constraint, and for Manyan's own check as a bound on the search. It does not make a step with infinitely many successors finite: such a check still does not end | 167 |
| 6. **ITF only where a checker differs** (built: `-run-dir DIR`, [manual.md](manual.md#counterexamples-in-itf)): a TLC-family trace (text) becomes ITF for `--out-itf`; Apalache's and Manyan's `-symbolic` ITF pass unchanged | 170 |
| 7. **Errors and exit codes**: the checker's status goes back unchanged (Manyan's statuses, [manual.md](manual.md#exit-statuses)); a checker that is missing, refused, or killed is 255 with the reason on standard error, and is never a pass (the spec's `NeverPass`); Quint's `Invariant X is violated` line stays in the output. This already holds for the five checkers measured, so no count rises; the step makes it a test | 170 |

What is left is the 7 checker limits of gap 7, so the plan ends at
170 of 177. The twenty checkers not measured, `quint run` and Veil
need the same measure first; only then can the table say what they raise.

## Measure again

Quint's requests are recorded, not guessed. A `java` ahead of the real one on
`PATH` keeps what Quint gives TLC, and a module loaded with `NODE_OPTIONS`
keeps what Quint sends Apalache:

```sh
mkdir -p bin cap hooks
cat > bin/java <<'EOF'
#!/bin/bash
n=$(ls "$CAPTURE" | grep -c '^tlc-'); d=$CAPTURE/tlc-$n; mkdir -p "$d"
printf '%s\n' "$@" > "$d/argv"
for a in "$@"; do case "$a" in *.tla) cp "$a" "${a%.tla}.cfg" "$d/" ;; esac; done
exec "$REALJAVA" "$@"
EOF
chmod +x bin/java
cat > hooks/grpc.js <<EOF
const fs = require('fs')
const g = require('$(npm root -g)/@informalsystems/quint/node_modules/@grpc/grpc-js/build/src/make-client')
const load = g.loadPackageDefinition
let n = 0
g.loadPackageDefinition = def => {
  for (const k of Object.keys(def)) {
    const run = def[k] && def[k].run
    if (run && run.requestSerialize) {
      const ser = run.requestSerialize
      run.requestSerialize = a => {
        fs.writeFileSync(process.env.CAPTURE + '/req-' + n++ + '.json', JSON.stringify({cmd: a.cmd, config: JSON.parse(a.config)}))
        return ser(a)
      }
    }
  }
  return load.call(g, def)
}
EOF
export CAPTURE=$PWD/cap REALJAVA=$(which java) PATH=$PWD/bin:$PATH NODE_OPTIONS="--require $PWD/hooks/grpc.js"
quint verify violateOnFive.qnt --backend tlc --invariant inv     # cap/tlc-N/ holds argv, Module.tla and Module.cfg in the last N
quint verify violateOnFive.qnt --invariant inv                   # cap/req-0.json: the CHECK request
```

Each cell of the table is then the command in the next section, run in a
directory that holds the recorded `.tla` and `.cfg` (and, for the second
count, `Apalache.tla` and `Variants.tla` from `tla2sany/StandardModules/` in
`apalache.jar`). A cell that runs a checker longer than 60 s is stopped and is
a failure. The fixtures are `quint/testFixture/apalache/` and
`testFixture/simulator/properties.qnt`; the examples are `classic/distributed/ewd840`,
`classic/sequential/BinSearch`, `language-features/{booleans,weakFairness,strongFairness}.qnt`
and `verification/defaultOpNames.qnt` from Quint's `examples/`.
Quint's `echo y |` answers the question it asks before it runs Apalache on a
temporal property; without it Quint exits 0 without checking.

Other commands the text relies on:

```sh
quint verify --help | grep -c -i manyan                   # 0
manyan -help | grep -c -i -e grpc -e endpoint             # 0
manyan -backend apalache@0.62.4 -length 10 -- --init=q::init --next=q::step --inv=q::inv spec.json   # exit 255
apalache-mc check --length=10 --init=q::init --next=q::step --inv=q::inv spec.json                   # exit 150, Error parsing file
manyan -backend tlc@99.99.99 violateOnFive                # exit 255, has no tlc 99.99.99
```

## Evidence

One block for each row: Quint's own command, then the command through Manyan
for each checker (the module name is the module Quint wrote). `raw` and
`modules` are the two counts.

```
# violate
quint verify violateOnFive.qnt --backend apalache  --invariant inv    # violation, exit 1, 5 states
quint verify violateOnFive.qnt --backend tlc  --invariant inv    # the TLA+ and .cfg Quint gives TLC (recorded by the java shim)
manyan -symbolic -length 10 -config violateOnFive.cfg violateOnFive -run-dir run    # exit 12, violation; raw =, with modules =
manyan -backend tlc -config violateOnFive.cfg violateOnFive    # exit 12, violation; raw M, with modules =
manyan -backend apalache@0.62.4 -length 10 -config violateOnFive.cfg violateOnFive    # exit 12, violation; raw =, with modules =
manyan -backend apalache@0.62.4 -length 10 -inv q::inv -- --init=q::init --next=q::step spec.json    # Quint's IR, exit 255
manyan -backend tlc-rs -config violateOnFive.cfg violateOnFive    # exit 12, violation; raw M, with modules =
manyan -backend bbcvc-tla-rs -config violateOnFive.cfg violateOnFive    # exit 12, violation; raw M, with modules =
```
```
# violate-tlc
quint verify violateOnFive.qnt --backend tlc  --invariant inv    # violation, exit 1, 5 states
manyan -deadlock -config violateOnFive.cfg violateOnFive    # exit 12, violation; raw M, with modules =
manyan -backend tlc -deadlock -config violateOnFive.cfg violateOnFive    # exit 12, violation; raw M, with modules =
manyan -backend apalache@0.62.4 -deadlock -config violateOnFive.cfg violateOnFive    # exit 12, violation; raw =, with modules =
manyan -backend tlc-rs -deadlock -config violateOnFive.cfg violateOnFive    # exit 12, violation; raw M, with modules =
manyan -backend bbcvc-tla-rs -deadlock -config violateOnFive.cfg violateOnFive    # exit 12, violation; raw M, with modules =
```
```
# maxsteps-apa
quint verify violateOnFive.qnt --backend apalache  --invariant inv --max-steps 3    # ok, exit 0
quint verify violateOnFive.qnt --backend tlc  --invariant inv --max-steps 3    # the TLA+ and .cfg Quint gives TLC (recorded by the java shim)
manyan -symbolic -length 3 -config violateOnFive.cfg violateOnFive -run-dir run    # exit 0, ok; raw =, with modules =
manyan -backend tlc -length 3 -config violateOnFive.cfg violateOnFive    # exit 0, ok; raw M, with modules =
manyan -backend apalache@0.62.4 -length 3 -config violateOnFive.cfg violateOnFive    # exit 0, ok; raw =, with modules =
manyan -backend apalache@0.62.4 -length 3 -inv q::inv -- --init=q::init --next=q::step spec.json    # Quint's IR, exit 255
manyan -backend tlc-rs -length 3 -config violateOnFive.cfg violateOnFive    # exit 0, ok; raw M, with modules =
manyan -backend bbcvc-tla-rs -length 3 -config violateOnFive.cfg violateOnFive    # exit 0, ok; raw M, with modules =
```
```
# maxsteps-tlc
quint verify violateOnFive.qnt --backend tlc  --invariant inv --max-steps 3    # violation, exit 1, 5 states
manyan -deadlock -config violateOnFive.cfg violateOnFive    # exit 12, violation; raw M, with modules =
manyan -backend tlc -deadlock -config violateOnFive.cfg violateOnFive    # exit 12, violation; raw M, with modules =
manyan -backend apalache@0.62.4 -deadlock -config violateOnFive.cfg violateOnFive    # exit 12, violation; raw =, with modules =
manyan -backend tlc-rs -deadlock -config violateOnFive.cfg violateOnFive    # exit 12, violation; raw M, with modules =
manyan -backend bbcvc-tla-rs -deadlock -config violateOnFive.cfg violateOnFive    # exit 12, violation; raw M, with modules =
```
```
# pass
quint verify properties.qnt --backend apalache --main properties --max-steps 3 --invariant nonNegative    # ok, exit 0
quint verify properties.qnt --backend tlc --main properties --max-steps 3 --invariant nonNegative    # the TLA+ and .cfg Quint gives TLC (recorded by the java shim)
manyan -symbolic -length 3 -config properties.cfg properties -run-dir run    # exit 0, ok; raw =, with modules =
manyan -backend tlc -config properties.cfg properties    # exit 0, ok; raw M, with modules =
manyan -backend apalache@0.62.4 -length 3 -config properties.cfg properties    # exit 0, ok; raw =, with modules =
manyan -backend apalache@0.62.4 -length 3 -inv q::inv -- --init=q::init --next=q::step spec.json    # Quint's IR, exit 255
manyan -backend tlc-rs -config properties.cfg properties    # exit 0, ok; raw M, with modules =
manyan -backend bbcvc-tla-rs -config properties.cfg properties    # exit 0, ok; raw M, with modules =
```
```
# pass-tlc
quint verify tlcCounter.qnt --backend tlc  --invariant inv    # ok, exit 0
manyan -deadlock -config tlcCounter.cfg tlcCounter    # exit 0, ok; raw M, with modules =
manyan -backend tlc -deadlock -config tlcCounter.cfg tlcCounter    # exit 0, ok; raw M, with modules =
manyan -backend apalache@0.62.4 -deadlock -config tlcCounter.cfg tlcCounter    # exit 0, ok; raw =, with modules =
manyan -backend tlc-rs -deadlock -config tlcCounter.cfg tlcCounter    # exit 0, ok; raw M, with modules =
manyan -backend bbcvc-tla-rs -deadlock -config tlcCounter.cfg tlcCounter    # exit 0, ok; raw M, with modules =
```
```
# initstep
quint verify defaultOpNames.qnt --backend apalache  --init myInit --step myStep    # ok, exit 0
quint verify defaultOpNames.qnt --backend tlc  --init myInit --step myStep    # the TLA+ and .cfg Quint gives TLC (recorded by the java shim)
manyan -symbolic -length 10 -config defaultOpNames.cfg defaultOpNames -run-dir run    # exit 0, ok; raw =, with modules =
manyan -backend tlc -config defaultOpNames.cfg defaultOpNames    # exit 151, failure; raw M, with modules R
manyan -backend apalache@0.62.4 -length 10 -config defaultOpNames.cfg defaultOpNames    # exit 0, ok; raw =, with modules =
manyan -backend apalache@0.62.4 -length 10 -inv q::inv -- --init=q::init --next=q::step spec.json    # Quint's IR, exit 255
manyan -backend tlc-rs -config defaultOpNames.cfg defaultOpNames    # exit 151, failure; raw M, with modules R
manyan -backend bbcvc-tla-rs -config defaultOpNames.cfg defaultOpNames    # exit 75, failure; raw M, with modules R
```
```
# invariants
quint verify properties.qnt --backend apalache --main properties --max-steps 3 --invariants nonNegative belowFive    # ok, exit 0
quint verify properties.qnt --backend tlc --main properties --max-steps 3 --invariants nonNegative belowFive    # the TLA+ and .cfg Quint gives TLC (recorded by the java shim)
manyan -symbolic -length 3 -config properties.cfg properties -run-dir run    # exit 0, ok; raw =, with modules =
manyan -backend tlc -config properties.cfg properties    # exit 0, ok; raw M, with modules =
manyan -backend apalache@0.62.4 -length 3 -config properties.cfg properties    # exit 0, ok; raw =, with modules =
manyan -backend apalache@0.62.4 -length 3 -inv q::inv -- --init=q::init --next=q::step spec.json    # Quint's IR, exit 255
manyan -backend tlc-rs -config properties.cfg properties    # exit 0, ok; raw M, with modules =
manyan -backend bbcvc-tla-rs -config properties.cfg properties    # exit 0, ok; raw M, with modules =
```
```
# invariants-tlc
quint verify properties.qnt --backend tlc --main properties --max-steps 3 --invariants nonNegative belowFive    # ok, exit 0
manyan -deadlock -config properties.cfg properties    # exit 0, ok; raw M, with modules =
manyan -backend tlc -deadlock -config properties.cfg properties    # exit 0, ok; raw M, with modules =
manyan -backend apalache@0.62.4 -deadlock -config properties.cfg properties    # exit 0, ok; raw =, with modules =
manyan -backend tlc-rs -deadlock -config properties.cfg properties    # exit 0, ok; raw M, with modules =
manyan -backend bbcvc-tla-rs -deadlock -config properties.cfg properties    # exit 0, ok; raw M, with modules =
```
```
# noinv
quint verify violateOnFive.qnt --backend apalache  --no-invariant    # ok, exit 0
quint verify violateOnFive.qnt --backend tlc  --no-invariant    # the TLA+ and .cfg Quint gives TLC (recorded by the java shim)
manyan -symbolic -length 10 -config violateOnFive.cfg violateOnFive -run-dir run    # exit 0, ok; raw =, with modules =
manyan -backend tlc -length 10 -config violateOnFive.cfg violateOnFive    # exit 0, ok; raw M, with modules =
manyan -backend apalache@0.62.4 -length 10 -config violateOnFive.cfg violateOnFive    # exit 0, ok; raw =, with modules =
manyan -backend apalache@0.62.4 -length 10 -inv  -- --init=q::init --next=q::step spec.json    # Quint's IR, exit 255
manyan -backend tlc-rs -length 10 -config violateOnFive.cfg violateOnFive    # exit 0, ok; raw M, with modules =
manyan -backend bbcvc-tla-rs -length 10 -config violateOnFive.cfg violateOnFive    # exit 0, ok; raw M, with modules =
```
```
# deadlock
quint verify deadlock.qnt --backend apalache      # violation, exit 1, 5 states
quint verify deadlock.qnt --backend tlc      # the TLA+ and .cfg Quint gives TLC (recorded by the java shim)
manyan -symbolic -length 10 -config deadlock.cfg deadlock -run-dir run    # exit 11, violation; raw =, with modules =
manyan -backend tlc -config deadlock.cfg deadlock    # exit 11, violation; raw M, with modules =
manyan -backend apalache@0.62.4 -length 10 -config deadlock.cfg deadlock    # exit 11, violation; raw =, with modules =
manyan -backend apalache@0.62.4 -length 10 -inv  -- --init=q::init --next=q::step spec.json    # Quint's IR, exit 255
manyan -backend tlc-rs -config deadlock.cfg deadlock    # exit 11, violation; raw M, with modules =
manyan -backend bbcvc-tla-rs -config deadlock.cfg deadlock    # exit 11, violation; raw M, with modules =
```
```
# deadlock-tlc
quint verify deadlock.qnt --backend tlc      # ok, exit 0
manyan -deadlock -config deadlock.cfg deadlock    # exit 0, ok; raw M, with modules =
manyan -backend tlc -deadlock -config deadlock.cfg deadlock    # exit 0, ok; raw M, with modules =
manyan -backend apalache@0.62.4 -deadlock -config deadlock.cfg deadlock    # exit 0, ok; raw =, with modules =
manyan -backend tlc-rs -deadlock -config deadlock.cfg deadlock    # exit 0, ok; raw M, with modules =
manyan -backend bbcvc-tla-rs -deadlock -config deadlock.cfg deadlock    # exit 0, ok; raw M, with modules =
```
```
# temporal-ok
echo y | quint verify temporalTest.qnt --backend apalache  --temporal eventuallyOne    # ok, exit 0
quint verify temporalTest.qnt --backend tlc  --temporal eventuallyOne    # the TLA+ and .cfg Quint gives TLC (recorded by the java shim)
manyan -symbolic -length 10 -config temporalTest.cfg temporalTest -run-dir run    # exit 0, ok; raw =, with modules =
manyan -backend tlc -config temporalTest.cfg temporalTest    # exit 0, ok; raw M, with modules =
manyan -backend apalache@0.62.4 -length 10 -config temporalTest.cfg temporalTest    # exit 0, ok; raw =, with modules =
manyan -backend apalache@0.62.4 -length 10 -inv  -- --init=q::init --next=q::step spec.json    # Quint's IR, exit 255
manyan -backend tlc-rs -config temporalTest.cfg temporalTest    # exit 0, ok; raw M, with modules =
manyan -backend bbcvc-tla-rs -config temporalTest.cfg temporalTest    # exit 0, ok; raw M, with modules =
```
```
# temporal-ok-tlc
quint verify temporalTest.qnt --backend tlc  --temporal eventuallyOne    # ok, exit 0
manyan -deadlock -config temporalTest.cfg temporalTest    # exit 0, ok; raw M, with modules =
manyan -backend tlc -deadlock -config temporalTest.cfg temporalTest    # exit 0, ok; raw M, with modules =
manyan -backend apalache@0.62.4 -deadlock -config temporalTest.cfg temporalTest    # exit 0, ok; raw =, with modules =
manyan -backend tlc-rs -deadlock -config temporalTest.cfg temporalTest    # exit 0, ok; raw M, with modules =
manyan -backend bbcvc-tla-rs -deadlock -config temporalTest.cfg temporalTest    # exit 0, ok; raw M, with modules =
```
```
# temporal-bad
echo y | quint verify temporalTest.qnt --backend apalache  --temporal eventuallyZero    # violation, exit 1, 6 states
quint verify temporalTest.qnt --backend tlc  --temporal eventuallyZero    # the TLA+ and .cfg Quint gives TLC (recorded by the java shim)
manyan -symbolic -length 10 -config temporalTest.cfg temporalTest -run-dir run    # exit 13, violation; raw =, with modules =
manyan -backend tlc -config temporalTest.cfg temporalTest    # exit 13, violation; raw M, with modules =
manyan -backend apalache@0.62.4 -length 10 -config temporalTest.cfg temporalTest    # exit 12, violation; raw =, with modules =
manyan -backend apalache@0.62.4 -length 10 -inv  -- --init=q::init --next=q::step spec.json    # Quint's IR, exit 255
manyan -backend tlc-rs -config temporalTest.cfg temporalTest    # exit 13, violation; raw M, with modules =
manyan -backend bbcvc-tla-rs -config temporalTest.cfg temporalTest    # exit 13, violation; raw M, with modules =
```
```
# temporal-bad-tlc
quint verify temporalTest.qnt --backend tlc  --temporal eventuallyZero    # violation, exit 1, 2 states
manyan -deadlock -config temporalTest.cfg temporalTest    # exit 13, violation; raw M, with modules =
manyan -backend tlc -deadlock -config temporalTest.cfg temporalTest    # exit 13, violation; raw M, with modules =
manyan -backend apalache@0.62.4 -deadlock -config temporalTest.cfg temporalTest    # exit 12, violation; raw =, with modules =
manyan -backend tlc-rs -deadlock -config temporalTest.cfg temporalTest    # exit 13, violation; raw M, with modules =
manyan -backend bbcvc-tla-rs -deadlock -config temporalTest.cfg temporalTest    # exit 13, violation; raw M, with modules =
```
```
# inductive
quint verify ewd840.qnt --backend apalache --main ewd840_3 --invariant TerminationDetection --inductive-invariant "TypeOK and Inv"    # ok, exit 0
quint verify ewd840.qnt --backend tlc --main ewd840_3 --invariant TerminationDetection --inductive-invariant "TypeOK and Inv"    # the TLA+ and .cfg Quint gives TLC (recorded by the java shim)
manyan -symbolic -length 10 -config ewd840_3.cfg ewd840_3 -run-dir run    # exit 0, ok; raw F, with modules F
manyan -backend tlc -config ewd840_3.cfg ewd840_3    # exit 11, violation; raw M, with modules F
manyan -backend apalache@0.62.4 -length 10 -config ewd840_3.cfg ewd840_3    # exit 0, ok; raw F, with modules F
manyan -backend apalache@0.62.4 -length 1 -inv q::inductiveInv -- --init=q::inductiveInv --next=q::step spec.json    # Quint's IR, exit 255
manyan -backend tlc-rs -config ewd840_3.cfg ewd840_3    # exit 11, violation; raw M, with modules F
manyan -backend bbcvc-tla-rs -config ewd840_3.cfg ewd840_3    # exit 11, violation; raw M, with modules F
```
```
# main-tlc
quint verify ewd840.qnt --backend tlc --main ewd840_3 --invariant TerminationDetection    # ok, exit 0
manyan -deadlock -config ewd840_3.cfg ewd840_3    # exit 0, ok; raw M, with modules =
manyan -backend tlc -deadlock -config ewd840_3.cfg ewd840_3    # exit 0, ok; raw M, with modules =
manyan -backend apalache@0.62.4 -deadlock -config ewd840_3.cfg ewd840_3    # exit 0, ok; raw =, with modules =
manyan -backend tlc-rs -deadlock -config ewd840_3.cfg ewd840_3    # exit 0, ok; raw M, with modules =
manyan -backend bbcvc-tla-rs -deadlock -config ewd840_3.cfg ewd840_3    # exit 0, ok; raw M, with modules =
```
```
# random
quint verify violateOnFive.qnt --backend apalache  --invariant inv --random-transitions    # violation, exit 1, 5 states
quint verify violateOnFive.qnt --backend tlc  --invariant inv --random-transitions    # the TLA+ and .cfg Quint gives TLC (recorded by the java shim)
manyan -symbolic -length 10 -config violateOnFive.cfg violateOnFive -run-dir run    # exit 12, violation; raw F, with modules F
manyan -backend tlc -config violateOnFive.cfg violateOnFive    # exit 12, violation; raw M, with modules F
manyan -backend apalache@0.62.4 -length 10 -config violateOnFive.cfg violateOnFive    # exit 12, violation; raw F, with modules F
manyan -backend apalache@0.62.4 -length 10 -inv q::inv -- --init=q::init --next=q::step spec.json    # Quint's IR, exit 255
manyan -backend tlc-rs -config violateOnFive.cfg violateOnFive    # exit 12, violation; raw M, with modules F
manyan -backend bbcvc-tla-rs -config violateOnFive.cfg violateOnFive    # exit 12, violation; raw M, with modules F
```
```
# outitf
quint verify violateOnFive.qnt --backend apalache  --invariant inv --out-itf out.itf.json    # violation, exit 1, 5 states
quint verify violateOnFive.qnt --backend tlc  --invariant inv --out-itf out.itf.json    # the TLA+ and .cfg Quint gives TLC (recorded by the java shim)
manyan -symbolic -length 10 -config violateOnFive.cfg violateOnFive -run-dir run    # exit 12, violation; raw =, with modules =
manyan -backend tlc -run-dir run -config violateOnFive.cfg violateOnFive    # exit 12, violation; raw M, with modules =, run/violation.itf.json has Quint's 5 states
manyan -backend apalache@0.62.4 -length 10 -config violateOnFive.cfg violateOnFive    # exit 12, violation; raw =, with modules =
manyan -backend apalache@0.62.4 -length 10 -inv q::inv -- --init=q::init --next=q::step spec.json    # Quint's IR, exit 255
manyan -backend tlc-rs -run-dir run -config violateOnFive.cfg violateOnFive    # exit 12, violation; raw M, with modules =, the same 5 states
manyan -backend bbcvc-tla-rs -run-dir run -config violateOnFive.cfg violateOnFive    # exit 12, violation; raw M, with modules =, the same 5 states
```
```
# observation
quint verify properties.qnt --backend apalache --main properties --max-steps 3 --observation two    # ok, exit 0
quint verify properties.qnt --backend tlc --main properties --max-steps 3 --observation two    # the TLA+ and .cfg Quint gives TLC (recorded by the java shim)
manyan -symbolic -length 3 -config properties.cfg properties -run-dir run    # exit 12, violation; raw =, with modules =
manyan -backend tlc -config properties.cfg properties    # exit 12, violation; raw M, with modules =
manyan -backend apalache@0.62.4 -length 3 -config properties.cfg properties    # exit 12, violation; raw =, with modules =
manyan -backend apalache@0.62.4 -length 3 -inv q::inv,q::noObservation0 -- --init=q::init --next=q::step spec.json    # Quint's IR, exit 255
manyan -backend tlc-rs -config properties.cfg properties    # exit 12, violation; raw M, with modules =
manyan -backend bbcvc-tla-rs -config properties.cfg properties    # exit 12, violation; raw M, with modules =
```
```
# observation-tlc
quint verify properties.qnt --backend tlc --main properties --max-steps 3 --observation two    # ok, exit 0
manyan -deadlock -config properties.cfg properties    # exit 12, violation; raw M, with modules =
manyan -backend tlc -deadlock -config properties.cfg properties    # exit 12, violation; raw M, with modules =
manyan -backend apalache@0.62.4 -deadlock -config properties.cfg properties    # exit 12, violation; raw =, with modules =
manyan -backend tlc-rs -deadlock -config properties.cfg properties    # exit 12, violation; raw M, with modules =
manyan -backend bbcvc-tla-rs -deadlock -config properties.cfg properties    # exit 12, violation; raw M, with modules =
```
```
# apa-config
quint verify deadlock.qnt --backend apalache  --apalache-config apa.json    # ok, exit 0
quint verify deadlock.qnt --backend tlc  --apalache-config apa.json    # the TLA+ and .cfg Quint gives TLC (recorded by the java shim)
manyan -symbolic -length 10 -config deadlock.cfg deadlock -run-dir run    # exit 11, violation; raw F, with modules F
manyan -backend tlc -config deadlock.cfg deadlock    # exit 11, violation; raw M, with modules F
manyan -backend apalache@0.62.4 -length 10 -config deadlock.cfg deadlock    # exit 11, violation; raw F, with modules F
manyan -backend apalache@0.62.4 -length 10 -inv  -- --init=q::init --next=q::step spec.json    # Quint's IR, exit 255
manyan -backend tlc-rs -config deadlock.cfg deadlock    # exit 11, violation; raw M, with modules F
manyan -backend bbcvc-tla-rs -config deadlock.cfg deadlock    # exit 11, violation; raw M, with modules F
```
```
# tlc-config
quint verify violateOnFive.qnt --backend tlc  --invariant inv --tlc-config tlc.json    # violation, exit 1, 5 states
manyan -deadlock -config violateOnFive.cfg violateOnFive    # exit 12, violation; raw M, with modules =
manyan -backend tlc -deadlock -config violateOnFive.cfg violateOnFive    # exit 12, violation; raw M, with modules =
manyan -backend apalache@0.62.4 -deadlock -config violateOnFive.cfg violateOnFive    # exit 12, violation; raw =, with modules =
manyan -backend tlc-rs -deadlock -config violateOnFive.cfg violateOnFive    # exit 12, violation; raw M, with modules =
manyan -backend bbcvc-tla-rs -deadlock -config violateOnFive.cfg violateOnFive    # exit 12, violation; raw M, with modules =
```
```
# endpoint
quint verify violateOnFive.qnt --backend apalache  --invariant inv --server-endpoint localhost:8837    # violation, exit 1, 5 states
quint verify violateOnFive.qnt --backend tlc  --invariant inv --server-endpoint localhost:8837    # the TLA+ and .cfg Quint gives TLC (recorded by the java shim)
manyan -symbolic -length 10 -config violateOnFive.cfg violateOnFive -run-dir run    # exit 12, violation; raw F, with modules F
manyan -backend tlc -config violateOnFive.cfg violateOnFive    # exit 12, violation; raw M, with modules F
manyan -backend apalache@0.62.4 -length 10 -config violateOnFive.cfg violateOnFive    # exit 12, violation; raw F, with modules F
manyan -backend apalache@0.62.4 -length 10 -inv q::inv -- --init=q::init --next=q::step spec.json    # Quint's IR, exit 255
manyan -backend tlc-rs -config violateOnFive.cfg violateOnFive    # exit 12, violation; raw M, with modules F
manyan -backend bbcvc-tla-rs -config violateOnFive.cfg violateOnFive    # exit 12, violation; raw M, with modules F
```
```
# ex-binsearch
quint verify BinSearch.qnt --backend apalache --main BinSearch10 --invariant Postcondition    # ok, exit 0
quint verify BinSearch.qnt --backend tlc --main BinSearch10 --invariant Postcondition    # the TLA+ and .cfg Quint gives TLC (recorded by the java shim)
manyan -symbolic -length 10 -config BinSearch10.cfg BinSearch10 -run-dir run    # exit 0, ok; raw =, with modules =
manyan -backend tlc -config BinSearch10.cfg BinSearch10    # exit 0, ok; raw M, with modules =
manyan -backend apalache@0.62.4 -length 10 -config BinSearch10.cfg BinSearch10    # exit 0, ok; raw =, with modules =
manyan -backend apalache@0.62.4 -length 10 -inv q::inv -- --init=q::init --next=q::step spec.json    # Quint's IR, exit 255
manyan -backend tlc-rs -config BinSearch10.cfg BinSearch10    # exit 0, ok; raw M, with modules =
manyan -backend bbcvc-tla-rs -config BinSearch10.cfg BinSearch10    # exit 0, ok; raw M, with modules =
```
```
# ex-booleans
quint verify booleans.qnt --backend apalache      # ok, exit 0
quint verify booleans.qnt --backend tlc      # the TLA+ and .cfg Quint gives TLC (recorded by the java shim)
manyan -symbolic -length 10 -config booleans.cfg booleans -run-dir run    # exit 0, ok; raw =, with modules =
manyan -backend tlc -config booleans.cfg booleans    # exit 0, ok; raw M, with modules =
manyan -backend apalache@0.62.4 -length 10 -config booleans.cfg booleans    # exit 0, ok; raw =, with modules =
manyan -backend apalache@0.62.4 -length 10 -inv  -- --init=q::init --next=q::step spec.json    # Quint's IR, exit 255
manyan -backend tlc-rs -config booleans.cfg booleans    # exit 0, ok; raw M, with modules =
manyan -backend bbcvc-tla-rs -config booleans.cfg booleans    # exit 0, ok; raw M, with modules =
```
```
# ex-ewd840-live
quint verify ewd840.qnt --backend tlc --main ewd840_3 --temporal liveness    # ok, exit 0
manyan -deadlock -config ewd840_3.cfg ewd840_3    # exit 0, ok; raw M, with modules =
manyan -backend tlc -deadlock -config ewd840_3.cfg ewd840_3    # exit 0, ok; raw M, with modules =
manyan -backend apalache@0.62.4 -deadlock -config ewd840_3.cfg ewd840_3    # exit 255, failure; raw R, with modules R
manyan -backend tlc-rs -deadlock -config ewd840_3.cfg ewd840_3    # exit 0, ok; raw M, with modules =
manyan -backend bbcvc-tla-rs -deadlock -config ewd840_3.cfg ewd840_3    # exit 0, ok; raw M, with modules =
```
```
# ex-ewd840-false
quint verify ewd840.qnt --backend tlc --main ewd840_3 --temporal falseLiveness    # violation, exit 1, 27 states
manyan -deadlock -config ewd840_3.cfg ewd840_3    # exit 13, violation; raw M, with modules =
manyan -backend tlc -deadlock -config ewd840_3.cfg ewd840_3    # exit 13, violation; raw M, with modules =
manyan -backend apalache@0.62.4 -deadlock -config ewd840_3.cfg ewd840_3    # exit 255, failure; raw R, with modules R
manyan -backend tlc-rs -deadlock -config ewd840_3.cfg ewd840_3    # exit 13, violation; raw M, with modules =
manyan -backend bbcvc-tla-rs -deadlock -config ewd840_3.cfg ewd840_3    # exit 13, violation; raw M, with modules =
```
```
# ex-weak
quint verify weakFairness.qnt --backend tlc  --temporal notDoneLeadsToDone    # ok, exit 0
manyan -deadlock -config weakFairness.cfg weakFairness    # exit 0, ok; raw M, with modules =
manyan -backend tlc -deadlock -config weakFairness.cfg weakFairness    # exit 0, ok; raw M, with modules =
manyan -backend apalache@0.62.4 -deadlock -config weakFairness.cfg weakFairness    # exit 255, failure; raw R, with modules R
manyan -backend tlc-rs -deadlock -config weakFairness.cfg weakFairness    # exit 0, ok; raw M, with modules =
manyan -backend bbcvc-tla-rs -deadlock -config weakFairness.cfg weakFairness    # exit 0, ok; raw M, with modules =
```
```
# ex-strong
quint verify strongFairness.qnt --backend tlc  --temporal eventuallyHundredDegrees    # ok, exit 0
manyan -deadlock -config strongFairness.cfg strongFairness    # exit 0, ok; raw M, with modules =
manyan -backend tlc -deadlock -config strongFairness.cfg strongFairness    # exit 0, ok; raw M, with modules =
manyan -backend apalache@0.62.4 -deadlock -config strongFairness.cfg strongFairness    # exit 255, failure; raw R, with modules R
manyan -backend tlc-rs -deadlock -config strongFairness.cfg strongFairness    # exit 0, ok; raw M, with modules =
manyan -backend bbcvc-tla-rs -deadlock -config strongFairness.cfg strongFairness    # exit 0, ok; raw M, with modules =
```
```
# missing
quint verify violateOnFive.qnt --apalache-version 99.99.99 --invariant inv    # failure, exit 1
manyan -backend manyan@99.99.99 violateOnFive    # exit 255, failure; raw =, with modules =
manyan -backend tlc@99.99.99 violateOnFive    # exit 255, failure; raw =, with modules =
manyan -backend apalache@99.99.99 violateOnFive    # exit 255, failure; raw =, with modules =
manyan -backend tlc-rs@99.99.99 violateOnFive    # exit 255, failure; raw =, with modules =
manyan -backend bbcvc-tla-rs@99.99.99 violateOnFive    # exit 255, failure; raw =, with modules =
```
