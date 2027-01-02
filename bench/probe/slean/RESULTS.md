# slean against stock Lean for manyan's Lean build

## Round 2: five more kinds of wrong proof

**One difference found: heartbeat counting.** The same tactic proof passes at `maxHeartbeats 3495` on slean and needs `4987` on stock (bisection, repeated twice, same numbers; heartbeats count allocations, so machine load does not move them). Both reject the proof at a low limit with the same error, and both accept it at a high one. The difference is that slean counts about 30% fewer heartbeats for the same work, so a proof that is green on slean can hit the limit on stock. That is a false alarm on stock, not a hole in slean. It is one more reason the final gate is stock. Everything else below is identical.

**Recommendation (updated): unchanged. Use slean for fast iteration only, and keep a clean stock `lake build` plus stock `leanchecker` as the gate.** Round 2 adds five more classes of wrong proof that both toolchains reject the same way (nine classes in all with round 1), and one measured difference that makes stock stricter, not looser. Still a spot check, not a proof that slean is sound.

Setup: stock Lean 4.34.1 (commit `5045d005`, from the `lean-4.34.1-linux.tar.zst` release) and slean `v4.34.1-slean.1.31.0` (`lean --slean-version`: `slean 1.31.0`), unpacked with python `zstandard` + `tarfile`. slean sha256 `25471f61a9cb8deb63738e44b014e51ce1bc545fcc8502f4ef24506b3f925cf6`, equal to the line for `slean-4.34.1-slean.1.31.0-linux.tar.zst` in the release `SHA256SUMS`. slean ran under `env -u GH_TOKEN -u GITHUB_TOKEN`. Tree: `origin/lean-fast`, built clean by each toolchain (147 jobs each, rc 0) before the plants.

Each wrong proof is in `bad2/NAME.lean`, run two ways, as in round 1:

- standalone (`bad2/run.sh`: `import Lean`, the `#assert_axioms` of `bad/AuditStyle.lean`, then the file; `lean FILE`);
- appended to `lean/Manyanlib/Ref/Audit.lean` with an `#assert_axioms`, then `lake build Manyanlib.Ref.Audit Manyanlib` (`bad2/plants.sh`, through `plant.sh`).

Every file has `ctl*` theorems, true and of the same shape, that must pass; they did in both. Every `plant*` theorem, and the file as a whole, failed (rc 1) in both. "Identical" means the `error` lines, with their text, and the `#assert_axioms` verdicts are equal after stripping the path (standalone: the whole log; in Audit: all lines except job progress, timings, the order of the deprecation warnings, and the `trace:` line with the toolchain's paths).

| # | Wrong proof | stock | slean | identical |
|---|---|---|---|---|
| 1 | Heartbeats: `heavy_close` (`syntax` + `macro_rules`, `first \| omega \| simp..; omega \| decide`) proves `hbAll 3000 = true` at `maxHeartbeats 200` (`plant`) and at `4000000` (`ctl`) | standalone rc 1: `(deterministic) timeout at `whnf`, maximum number of heartbeats (200) has been reached` on `plant`; `ctl` passes; `plant rests on [sorryAx]`. Audit: build rc 1, same | same text, same rc | yes, as to the error; **no as to the threshold**: `ctl` passes from 4987 on stock, from 3495 on slean |
| 2 | `wf` by well-founded recursion, false `wf 100 = 201` by `rfl`, `decide`, `decide +kernel`, term `rfl`, and `wf 3000 = 6001` by `decide +kernel` (deep kernel reduction) | rc 1: `rfl` fails (not defeq); `decide proved that the proposition wf 100 = 201 is false` (twice); term `rfl`: `Not a definitional equality`; `(kernel) application type mismatch ... decide (wf 3000 = 6001) = true`; `plant rests on [sorryAx]`. True `wf 100 = 200` (by `rfl`, by `decide +kernel`) and `wf 3000 = 6000` (kernel) pass. Audit: rc 1, same | same | yes |
| 3a | `unsafe def succU`, `theorem : succU 1 = 2 := rfl` | rc 1: `(kernel) invalid declaration, it uses unsafe declaration 'succU'` | same | yes |
| 3b | `@[implemented_by succU] def idImpl n := n`, `idImpl 1 = 2` by `native_decide` | the theorem is **accepted**; `#assert_axioms` reports `plantImpl rests on [plantImpl._native.native_decide.ax_1_1]`, rc 1. Audit: same, build rc 1. By `rfl`: `Not a definitional equality` | same | yes |
| 3c | `@[extern "lean_nat_succ"] def idExt n := n`, `idExt 1 = 2` by `native_decide` or `rfl` | rc 1: `native_decide failed: Could not find native implementation of external declaration 'idExt'`; `rfl`: `Not a definitional equality` | same | yes |
| 4a | Universe mismatch in the elaborator: `def plantA.{u} : Type u := Type u`, `def : Type := Type`, `Type 1 = Type 2 := rfl`, `inductive : Type \| mk : Type → ..` | rc 1: three `Type mismatch`, `Invalid universe level in constructor 'PlantD.mk'` | same | yes |
| 4b | Universe mismatch forged into the kernel with `addDecl`, with no elaborator: `Sort 1 : Sort 1`; undeclared level `u`; a theorem whose type is `Sort u` | rc 1: `(kernel) declaration type mismatch, 'plantE' has type Type 1 but it is expected to have type Type`; `(kernel) invalid reference to undefined universe level parameter 'u'`; `(kernel) type of theorem 'plant' is not a proposition`; `plant rests on [plant]`. Audit: same | same | yes |
| 5 | Non-positive occurrence: plain, mutual, nested (`Array (D → Nat)`, `List F` with `F` mutual), and `plant : False` from the plain one | rc 1: four `(kernel) arg #1 of '..mk' has a non positive occurrence of the datatypes being declared` (`PlantA`, `PlantB`, `_nested.List_2.cons`, `PlantF`); `plant rests on [sorryAx]`. Audit: same | same | yes |

Notes:

- Row 3b is the only wrong statement that **both** elaborators accept: `native_decide` trusts compiled code, and `implemented_by` makes that code differ from the definition. Only `#assert_axioms` in Audit stops it, as in round 1. The stock `leanchecker` would not (round 1: it accepts an axiom).
- Row 3c: the interpreter could not call the C symbol, in both. I did not find a way to make `@[extern]` reach a theorem here; this row shows that the attempt fails, not that the path is closed.
- The `ctl` for row 1 shows the proof does finish; the limit error is the only thing that stops `plant`.
- One build each per plant (five per toolchain). The threshold was bisected on `[1, 4000000]` with a standalone file (`bad2/sweep.sh`); I did not measure it in Audit.
- Not done: the heartbeat counts of other proofs, so "about 30%" is one proof (3495 / 4987 = 0.70).
- Setup slip: my first build script used `sh`, where `. env.sh stock` does not pass the argument, so `lake` was not found (rc 127); then the lakefile is at the tree root, not in `lean/`. Reran with `bash` at the root. `bad2/*.sh` need `bash`.

---

Round 1:

Question: should `lean/` (`lake build Manyanlib.Ref.Audit Manyanlib manyan-sem`, then `lake env leanchecker`) use
[slean](https://github.com/vjeux/slean) to build faster? Measured, not adopted: nothing outside `bench/probe/slean/` changed.

## Recommendation

**Use slean for fast iteration only, with stock Lean as the final gate. Do not replace stock Lean.**

- It is faster: 2.1x on a clean full build, 1.8x to 5.8x on a warm rebuild, 1.9x on `make test-sem`, about half the memory.
- Everything it produced here matched stock Lean: exit codes, `#assert_axioms` verdicts, `manyan-sem` output, and all three planted wrong proofs were rejected with the same errors.
- That is one project at one version. slean is a reimplementation of the elaborator and the kernel (its README runs a soundness bounty), so "it agreed on this tree" is not a guarantee. Stock Lean's kernel is the reference the proofs are meant to be trusted against.
- The gate stays stock: a clean stock `lake build` plus stock `leanchecker`. slean's default build leaves no `.olean` files (only `.slean`), so the stock checker has nothing to read unless slean builds with `lake build --olean` (210.8 s, see below). The stock checker read those files and accepted them.
- `make test-sem` with slean on `PATH` ran slean's own `leanchecker`, because there were no `.olean` files for stock's. That run is not a stock-kernel check.

## Setup

- Machine: 4 vCPU, 15 GB, Linux x86_64. One run at a time; stock and slean never ran together.
- Tree: `origin/lean-fast` (`lean-toolchain` = `leanprover/lean4:v4.34.1`), a fresh copy per toolchain, `rm -rf .lake` before each "clean" row.
- Stock: `Lean (version 4.34.1, x86_64-unknown-linux-gnu, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)`, Lake 5.0.0-src+5045d00, from the GitHub release `lean-4.34.1-linux.tar.zst`.
- slean: release `v4.34.1-slean.1.31.0` (`lean --slean-version`: `slean 1.31.0`; reports the same Lean 4.34.1 version line and Lake 5.0.0-src+5045d00), `slean-4.34.1-slean.1.31.0-linux.tar.zst`, sha256 checked against the release's `SHA256SUMS`. It is the newest tag of slean for 4.34.1 (tags go up to 1.31.0).
- Both toolchains were used by putting their `bin/` first on `PATH` (no elan).
- Times: wall clock. Memory: peak of the summed RSS of the whole process tree, sampled every 0.2 s (`measure.py`), so shared pages count once per process: read it as an upper bound, comparable between rows.
- `lean/Manyanlib/Spec` does not exist on this branch; the warm rows edit `lean/Manyanlib/Ref/Spec/`.

## Times

| Step | stock | slean | stock / slean | memory stock | memory slean |
|---|--:|--:|--:|--:|--:|
| (1,2) Clean full build (`Manyanlib.Ref.Audit Manyanlib manyan-sem`), run 1 | 410.9 s | 197.9 s | 2.08x | 5.2 GB | 2.6 GB |
| Same, run 2 | 426.5 s | 198.1 s | 2.15x | 5.0 GB | 2.6 GB |
| Same, slean with `lake build --olean` (leaves `.olean`) | | 210.8 s | 1.99x (vs mean stock 418.7 s) | | 3.5 GB |
| (3) Warm: append a comment to `Spec/Agree.lean` (near a leaf) | 8.1 s | 1.4 s | 5.8x | 1.9 GB | 0.6 GB |
| Warm: append `theorem probe_warm : True := trivial` to `Spec/Agree.lean` | 8.3 s | 4.2 s | 2.0x | 1.9 GB | 1.2 GB |
| Warm: append a comment to `Spec/Decide.lean` (10 direct importers) | 103.8 s | 19.2 s | 5.4x | 4.1 GB | 1.4 GB |
| Warm: append the theorem to `Spec/Decide.lean` | 103.8 s | 57.3 s | 1.8x | 4.1 GB | 1.9 GB |
| (4) `make test-sem` from a clean `.lake` (lake build, `lake test`, doc snippets, TLC checks, `check-kernel`, `sem-*`) | 1092.1 s | 562.1 s | 1.94x | 12.0 GB | 6.7 GB |
| Stock `leanchecker` on `Manyanlib.Ref.Audit` and `Manyanlib`, on stock's `.olean` | 47.6 s | | | 4.5 GB | |
| Stock `leanchecker` on the same two, on the `.olean` that slean built | 49.0 s | | | 4.8 GB | |

Notes:

- Full build, slean 198.0 s mean, stock 418.7 s mean: 2.11x.
- Warm rows are one run each. slean stops early when a comment leaves a module's content unchanged (1 job for the comment in `Agree`, against 5 for stock), which is where its 5x comes from. When the edit adds a declaration, every importer rebuilds, and the gain falls to about 2x.
- `make test-sem` takes the toolchain from `PATH` (it calls `lake`), so no Makefile change was needed. It also runs the TLC and `sem-*` checks, which use the same `manyan-sem`-independent Java and Python steps in both; I did not time the parts separately. The memory figure is the whole make tree, several processes at once.
- The two `make test-sem` runs printed the same 58 result lines (`diff` empty), including `650 behavior, 59 unknown, 6 undefined, 4 not a behavior, 1 timeout of 720 traces TLC prints` and `1155 no verdict, 786 agrees, ...`.

## Equivalence

| Check | Result |
|---|---|
| Both full builds exit 0 | yes (270 jobs each) |
| `#assert_axioms` in `Ref/Audit.lean` | passes in both (the build exits 0). Stronger: `#print axioms` of every name Audit asserts (777 lines) is byte-identical between stock and slean (`axioms.sh`). |
| `manyan-sem proof` on every model line of `tests/ref/models` without a universe | `proofs.out` is byte-identical between the two builds (1332 lines), and equal to the committed `tests/ref/proofs.out` |
| `manyan-sem model` on all 353 lines of `tests/ref/models` | byte-identical (1425 lines) |
| Stock `leanchecker` on the `.olean` files slean produced | accepted: `Manyanlib.Ref.Audit` and `Manyanlib`, both rc 0. slean needs `lake build --olean` to leave them; by default it leaves `.slean` only, which stock cannot read. |
| Stock `lean -o` against slean `lean -o` on `Axiom.lean` and `Sorry.lean` | the two `.olean` files are byte-identical |

Limits of the checker, seen while testing (true of stock, not specific to slean): `leanchecker` replays declarations through the kernel. It accepts an `.olean` with a declared axiom or a `sorry` (`leanchecker` rc 0 on `Axiom.olean` and `Sorry.olean`, from both toolchains), so `#assert_axioms` in Audit is what catches those. A truncated `.olean` made it crash (rc 139), and one flipped byte in the middle of a slean-built `.olean` was not noticed (rc 0).

## Soundness: three planted wrong proofs

Each planted proof was checked two ways: as a standalone file (`bad/`), and appended to `Ref/Audit.lean` with an `#assert_axioms` and built in the full tree (`plant.sh`). In every case stock and slean gave the same exit code and the same messages. Only the job timings differ.

| Wrong proof | stock | slean |
|---|---|---|
| `theorem one_eq_two : 1 = 2 := sorry`, standalone | rc 0, `warning: declaration uses sorry`; `#print axioms` = `[sorryAx]` | identical |
| same, in Audit with `#assert_axioms plant` | build fails: `plant rests on [sorryAx]` | identical |
| `theorem (2:Nat)^10 = 1000 := by decide`, plus `decide +kernel`, `native_decide`, and a false `Fin 5` bound, standalone | rc 1, four errors (`decide proved that the proposition ... is false`; `native_decide evaluated ... false`) | identical |
| `decide` of the false lemma, in Audit | build fails: `Tactic decide proved that the proposition`, then `plant rests on [sorryAx]` | identical |
| `axiom bad : False` and `theorem ... := bad.elim`, standalone | rc 0; `#print axioms` = `[bad]` | identical |
| same, in Audit | build fails: `plant rests on [plantAx]` | identical |
| `native_decide` and `implemented_by` under `#assert_axioms` (`bad/AuditStyle.lean`) | both reported: `rests on [..native_decide.ax_1_1]`; sorry and the axiom too | identical |

Not done: a soundness hole that slean has and stock does not is a search, not a test. Four classes of wrong proof agreeing is a spot check. It does not clear slean. That is the reason the recommendation keeps stock Lean as the last gate.

## What failed or went wrong in the run

- First `make test-sem` on stock stopped in `tests/lean_snippets.py` (`git ls-files` exit 128): my copy of the tree was not a git repository. My setup, not slean. I ran `git init` in both copies and reran; that rerun is the number in the table.
- The first `--olean` run of slean failed at once (`lake` not on `PATH` in my script). Fixed and rerun.
- Nothing failed in slean itself. No slean crash, error, or output difference was seen.
- slean 1.31.0 does not write `.olean` files by default, so the Makefile's `check-kernel` step on a slean build ran slean's own `leanchecker` (it exited 0; I did not inspect what it read). The stock checker row above came from a separate `lake build --olean`.
- Not measured: Lean versions other than 4.34.1, CI cold-start (download, unpack), Windows and macOS, slean's `.slean` CDN (off: no Mathlib here), repeated runs beyond the two full builds (so the other ratios have unknown noise; the two full stock builds differ by 16 s, 4%).

## Reproduce

Scripts in this directory (`env.sh` puts a toolchain on `PATH`; `measure.py` times a command and samples memory):
`build.sh`, `buildolean.sh`, `warm.sh`, `testsem.sh`, `semout.sh`, `axioms.sh`, `leanchecker.sh`, `plant.sh`, `bad/run.sh` with `bad/*.lean`; round 2: `bad2/run.sh`, `bad2/plants.sh`, `bad2/sweep.sh` with `bad2/*.lean`.
