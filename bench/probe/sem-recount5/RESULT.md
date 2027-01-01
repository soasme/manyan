# Recount 5: manyan-sem proofs against TLA+ (49 constructs)

Read-only measurement. No source changed; no PR. Rows, convention and citations as `../sem-recount/recount4.md` (`origin/probe/sem-recount-4`), denominator 49 (its 51 minus `\EE` and `\AA`, dropped 01-01).

- Lean: `lean --version` = `Lean (version 4.34.1, x86_64-unknown-linux-gnu, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)`, from the GitHub release tarball, wrapped with `-M 12000`. 15 GB, 4 cores.
- `lake build Manyanlib.Ref.Audit Manyanlib manyan-sem`: **exit 0** on both trees (integration tree 264 jobs, lean-fast 252 jobs), so every `#assert_axioms` of `Ref/Audit.lean` holds on both. Not run: `leanchecker`, `make test-sem` as a whole, TLC comparison, `make mutants-sem`, `tests/prove`.
- **lean-fast** = `1b31b95b0`. **Integration tree** (local, unpushed) = lean-fast + merge commits of the PR heads below, in the given order (`integ-merges.txt`).
- Probes: all of recount 4's (`run5.sh`; outputs in `lf/` and `integ/`), plus `extras5.txt` (11 `@`/filter/compare forms for rows 13-23, mine, not in recount 4), plus `proofs.out`, `exprs`, `exprs.proofs.out` regenerated with each built binary: **identical to each tree's own golden on both** (the keep-both-sides `proofs.out` of the integration tree regenerates identical). Lines differ between `lf/` and `integ/` only where a merged PR added goldens or changed an answer.

## Merges

| PR | result |
|---|---|
| 2051, 2069, 2091, 2087, 2098 | merged clean |
| 2082, 2071 | merged; `tests/ref/proofs.out`, `models`, `ref_mutants.py` kept both sides |
| **2080** | **skipped**: Lean conflict in `Spec/Complete, Correct, Decide, Fragment, LazyRep.lean` (+ `exprs.proofs.out`) |
| **2078** | **skipped**: conflict in `tests/ref/exprs`, `exprs.out`, `exprs.proofs.out` (no Lean file; these are line-aligned, so not kept both sides) |
| **2093** | **skipped**: Lean conflict in `Spec/Decide.lean`, `Spec/Report.lean` |
| **2081** | **skipped**: Lean conflict in `Audit.lean`, `Spec/LazyRep.lean`, `lean/README.md` |
| **2074** | **skipped**: Lean conflict in `Audit.lean`, `Spec/Complete, Decide, Verdict.lean`, `lean/README.md` |
| **2088** | **skipped**: Lean conflict in `Main.lean`, `Spec/Complete, Decide, Fragment, LazyFcn, LazyRep, OpenRun.lean` |
| **2092** | **skipped**: Lean conflict in `Spec/Complete, Correct, Decide, Fragment, LazyRep, Module.lean` |

Each skip was tried once, in the given order, against the tree at that point; a different order (or a rebase by the PR owner) might merge some. So the "with every open PR" number below is for the 7 merged, not for all 14.

## Headline

**lean-fast: 35 of 49 (71.4%).** **With every open PR (7 of 14 merged): 37 of 49 (75.5%).** Recount 4 on 49: 36 of 49.

| | full | partial | open-only |
|---|---|---|---|
| recount 4 (`d6e3fff89`), on 49 | 36 | 10 | 3 |
| lean-fast `1b31b95b0` | 35 | 11 | 3 |
| integration tree | 37 | 9 | 3 |

Row 47 is soft as in recount 4 (its uncovered inputs are charged to 45 and 15); without it: 34 and 36.

Open-only (3): 4, 6, and the `\cdot` row (`ActCdot`: model `unknown`). I took `Hid.tla`'s `\EE` and `\AA` as two of recount 4's rows 34/41/42 and the `ActCdot` one as the third; recount 4 does not say which number is which.

## Rows that changed since recount 4

Going down, **46 CONSTANT/VARIABLE + cfg: full → partial on both trees.** New golden `CfgRowsSubst` (#2084, `F <- G` beside `F(0) = 1 ...` rows): model `invariant Inv 3` (definite), proof `an operator the configuration defines by rows is not of the fragment`. What #2093 (skipped) is about; open on both.

Moved forward on lean-fast since recount 4 (still partial): 13 (`CASE 1 = 1 -> SUBSET {1} [] OTHER -> {}`, exprs3.txt:47, and `F(SUBSET)` (E:59) now proved), 15 (`At([i \in Nat |-> i], 3) = 3`, `At(Id, 3) = 3` and `[i \in Nat |-> [j \in Nat |-> i + j]][1][2] = 3` as an assumption proved), 33 (`PrimedEnabled` proved), 49 (`InstEnabled` proved). Rows 16, 17, 21, 23 show the same EXCEPT inputs as recount 4 (setforms.txt:18, setforms2.txt:40, 41, 43-46, exprs3.txt:34-41).

Going up with the merged PRs:

| # | row | before (lean-fast) | integration tree | why |
|---|---|---|---|---|
| 19 | recursive function | `MutualFcn`: `fact1, which mentions fact defined after it is not of the fragment` | `MutualFcn` `Inv`, deadlock proved; `fact1[3] = 6` proved | #2091 |
| 45 | RECURSIVE | `RecursiveUnfixedKeptBad` assumption 1 (`R(n + 1) is not of the fragment`, `assume FALSE`) | proved; only `RecLocal`, `RecLocalInst` and `3 \in R(0)` left (model `unknown`, open) | #2069 |

Moved forward, still partial (integration tree): 13, 16, 17, 21, 23 (the EXCEPT of a tuple, record, function of sets with a set that names no `@`: setforms.txt:18, setforms2.txt:40, 41, 43-46, exprs3.txt:34-41 go from not proved to proved) from #2051; 49 (`InstEnabledAtomBad` `Some`, `Quant`, `Nested`) from #2071; 15 (`FragUnion` `Outside`, `FcnLazyRcd` 1-6) from #2087; 33 (`PrimedEnabledRecBad`) from #2098. #2082 changes no row (`OnePoint*`: model `unknown`).

## Partial rows (integration tree; lean-fast adds 19 and 45 above; both list 46)

| # | row | smallest uncovered definite input | model | proof | closes when |
|---|---|---|---|---|---|
| 13 | SUBSET | `[[a |-> SUBSET {n}] EXCEPT !.a = @].a = SUBSET {n}` (extras5.txt:1); golden `ExceptSet` `AtOld`: `[Sub EXCEPT ![n] = @][n] = SUBSET {n}`, `Sub == [i \in Nat |-> SUBSET {i}]` | holds | `not of the fragment` | #2080 (skipped) |
| 15 | f[x], DOMAIN | `LET Same(f) == f = f IN Same([i \in Nat |-> i])` (extras5.txt:10); goldens `FcnLazyEq` assumption 3 (`~Same(Id, [i \in 1 .. 3 |-> i])`), `FcnLazyEqBad` 1, `FcnLazyRcdBad` 1, `FcnLazyCall` 4 (`Same(Id)`); `[<<[i \in Nat |-> i]>> EXCEPT ![1] = @][1][n] = n` (:8, :9) | holds | `[i \in Nat |-> i] is not of the fragment` | #2081 (skipped) |
| 16 | [x \in S \|-> e] | `[[x \in {1,2} |-> SUBSET {x}] EXCEPT ![1] = @][1] = SUBSET {1}` (extras5.txt:2, :3 with `\X`) | holds | `not of the fragment` | #2080 |
| 17 | [S -> T] | `[[a |-> [{1} -> {n}]] EXCEPT !.a = @].a = [{1} -> {n}]` (extras5.txt:4) | holds | `not of the fragment` | #2080 |
| 21 | record sets | `[[a |-> [b : {n}]] EXCEPT !.a = @].a = [b : {n}]` (extras5.txt:5) | holds | `not of the fragment` | #2080 |
| 23 | \X | `[<<{n} \X {2}>> EXCEPT ![1] = @][1] = {<<n, 2>>}` (extras5.txt:6; `ExceptPart` `AtOld`, `Filter`: extras5.txt:7, `exprs` lines 230, 231); and `{{x} \X {1} : x \in {n, 2}} # {}` (setforms2.txt:30, as recount 4, no PR addresses it) | holds | `not of the fragment` | #2080 for the EXCEPT forms; setforms2.txt:30 open |
| 33 | ENABLED | `recprimed/RecActionArg`: `R(A, n) == IF n = 0 THEN ENABLED A /\ [A]_x /\ A ELSE R(A, n - 1)`, `Next == x < 2 /\ R(x' = x + 1, 1)` (an action passed to a recursive operator that takes its ENABLED) | `states 3` | `ENABLED A in the next-state action is not of the fragment` | not shown; #2088, #2092 (skipped) are about ENABLED beside recursion, #2098's title says Route B open |
| 46 | CONSTANT + cfg | `CfgRowsSubst` (above) | `invariant Inv 3` | `an operator the configuration defines by rows is not of the fragment` | #2093 (skipped) |
| 49 | INSTANCE | `BookInstance`: `BookG == I!G(x, FALSE)`, `Arg == I!K(x)`, `OwnPrime`, `FromModule == ~I!H9`, `Lambda`, `Let == ~I!L`, `LetIn` and their 7 `Always*` (14 lines) | holds | `I!K(x) is not of the fragment` etc. | #2074 (skipped) |

lean-fast only: **19** `MutualFcn` (#2091), **45** `RecursiveUnfixedKeptBad` (#2069); lean-fast 33 also has `PrimedEnabledRecBad` (#2098); lean-fast 49 also `InstEnabledAtomBad` (#2071); lean-fast 15 also `FragUnion` `Outside`, `FcnLazyRcd` 1-6 (#2087); lean-fast 13, 16, 17, 21, 23 also the unguarded EXCEPT forms (#2051).

"Closes when" is my reading of the PR title and the probe before/after on merged PRs; I did not merge the skipped ones, so it is not measured.

## Full rows

Unchanged from recount 4 on both trees, apart from 46, 19, 45 above: Act 11 of 11, T1 24 of 24 (`T1s` 24 of 24), T2 21 of 22 (Q8 model `unknown`), W2 5 of 12 (the 7 not proved have model `unknown`), `kinds.txt` 5 of 5, Hid `\EE` model `unknown`. Every not-proved `exprs` line of `exprs.proofs.out` is `unknown`/`undefined`, or `Permutations`/`SortSeq`/`Fold` (outside the 49), or charged above; on the integration tree the new ones are `exprs` 230, 231 (row 23) and 252, 253 (`CHOOSE x : ...`, `\E x : ...`, model `unknown`: open). `exprs2-4`, `letop` as values and invariants: same not-proved lines on both trees except the rows listed.

## Second number: definite `proofs.out` claims proved (`count4.sh`)

| | proved | not proved | left out | definite | % |
|---|---|---|---|---|---|
| recount 4, `d6e3fff89` | 724 | 96 | 15 | 805 | 89.9 |
| lean-fast `1b31b95b0` | 771 | 65 | 22 | 814 | 94.7 |
| integration tree | 816 | 68 | 29 | 855 | 95.4 |

(The integration tree gains 45 proved claims, of which goldens added by the merged PRs are most.)

## Limits

- A "full" row means no uncovered definite answer found in the probes above; `extras5.txt` is a sample I added, not recount 4's.
- Row numbers 34/41/42 not mapped to names (see above).
- The skipped PRs' effect is read from titles, not measured.
- `CfgRowsSubst` makes row 46 partial by the same convention that made recount 4 call a definite not-proved input partial.
