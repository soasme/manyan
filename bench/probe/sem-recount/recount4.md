# Recount 4: manyan-sem proofs against TLA+ (51 constructs)

A measurement run. No source changed; no PR. Same rows, convention and citation format as `recount3.md` (`origin/probe/sem-recount-3`, 03ff3340a), with the two changes sem-gaps writes:

- **THEOREM/proof (row 52) is out of the denominator: 51 rows.** Recount 3, re-based on 51, is 30 full (58.8%).
- **TLC-module operators (`Permutations`, `SortSeq`, `Fold`; exprs 63-69) are outside the 51**: charged to no row. Recount 3 charged E:63-67 to row 44.

- **Head counted:** `lean-fast` = `d6e3fff89` (#1904). 50 commits after recount 3's `39a30dfc5` touch `lean/` or `tests/ref` (those that matter per row are listed below).
- Lean 4.34.0 from GitHub (elan-init.sh, `elan toolchain link`). 15 GB RAM, 4 cores.
- `lake build Manyanlib.Ref.Audit Manyanlib manyan-sem`: **exit 0** ("Build completed successfully", 248 jobs, 7m42s). Every `#assert_axioms` in `Ref/Audit.lean` (235) holds. `lake env leanchecker Manyanlib` and `lake env leanchecker Manyanlib.Ref.Audit`: **both rc=0**. No trusted file touched (nothing in `lean/` was edited).
- `proofs.out` regenerated with the built binary (every module of `tests/ref/models` without a universe, `manyan-sem proof`): **identical** to the golden. `manyan-sem proof -values < exprs` and `manyan-sem < exprs`: **identical** to `exprs.proofs.out`, `exprs.out`. Not run: `make test-sem` as a whole, TLC comparison, `make mutants-sem`, `tests/prove` (`InstFair*`).
- Citations: `name (File:line, Audit:N)`; lines at this head. `E:n` = line n of `tests/ref/exprs`; `P:n` = header line of the module in `tests/ref/proofs.out`; `X.txt:n` = line n of a probe file in this directory.
- Convention (unchanged): a definite answer that `manyan-sem proof` does not prove is charged to the construct that takes it outside the fragment; `unknown`/`undefined` answers are open and count as covered; a set not enumerated (`Nat`) is open.

## Headline

**36 of 51 rows full: 70.6%.** (Recount 3 on the same 51: 30, 58.8%.)

| | full | partial | open-only |
|---|---|---|---|
| recount 3, `39a30dfc5`, 52 rows | 30 (57.7%) | 16 (30.8%) | 5 (9.6%), none 1 |
| recount 3 re-based on 51 | 30 (58.8%) | 16 (31.4%) | 5 (9.8%) |
| **recount 4, `d6e3fff89`** | **36 (70.6%)** | **10 (19.6%)** | **5 (9.8%)** |

- **full (36):** 1, 2, 3, 5, 7, 8, 9, 10, 11, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 35, 36, 37, 38, 39, 40, 43, 44, 46, 47, 48, 50, 51.
- **partial (10):** 13, 15, 16, 17, 19, 21, 23, 33, 45, 49.
- **open-only (5):** 4, 6, 34, 41, 42.

**Row 47 is the soft one.** It is full because its remaining uncovered definite inputs (`RecursiveUnfixedNot`, the `FcnLazy*` assumptions) are charged to rows 45 and 15, the construct that takes them out, as the convention says. Recount 3 listed 45's input under 47 as well. Counted that way 47 stays partial: **35 of 51, 68.6%**.

## 2. Rows that changed since recount 3

All six moved partial → full. No row moved down. I did not bisect: each "why" is the commit whose subject names the construct, confirmed by the probes below going from not proved to proved.

| # | row | before (recount 3) | now | why |
|---|---|---|---|---|
| 28 | LET | `KindsScopeSame/Reach/Claims` P:1051-1057 and `kinds.txt:3` not proved (same-name LETs of different kinds) | `KindsScope`, `KindsScopeSame`, `KindsScopeOrder`, `KindsScopeReach`, `KindsScopeClaims` (P:1111-1119) proved as written; all 5 `kinds.txt` lines proved | #1904 (definitions renamed apart keep their meaning), `den_uniq` (Uniq:552, Audit:342; commits 4160a4d2, 3e4cb5d8, a0a34b0f, the evaluator half of #1515), 9310fdd3 (a LET operator that is a set has the set kind in a module) |
| 40 | -+-> | W2 Q11 `property Q11 not proved: the temporal operator -+->` | W2 Q11 proved. The remaining not-proved `-+->` lines (W2 Q1-3, 6, 7, 9, 12; `OpenArrow` `Vac`/`NoValF`/`NoValG`; `ArrowCase` `Gap`; `OpenHolds` `Reaches`; `OpenConstraint` `Cut`) all have model answer `unknown` (open) | #1938 (-+-> with a CASE of temporal formulas on its right), 1a3026b6 |
| 43 | operator definition | unnamed `ASSUME F(Nat)` (after `F(S) == 3 \in S`) not proved | `F(Nat)`, `F(Int)`, `F(Nat) /\ TRUE`, `F(Nat \cup {1})`, `F({x \in Nat : x > 2})`, `LET G(S) == 3 \in S IN G(Nat)`, `G(Nat)` with `G(T) == F(T)`, `LET N == Nat IN F(N)`, all unnamed: proved as written (`modassume.sh`) | #1862 (an unnamed ASSUME's own calls give an operator's parameters their kinds); `argsKind?_get` (Decide:516, Audit:576), `EnvRep.zipCall` (Fragment:2169) |
| 44 | higher-order | `Ap(g, 3) = 8` with `g` a recursive operator: `Op(v) is not of the fragment` (also `LetRecursive` 4) | proved as written, as `ASSUME Q == Ap(g, 3) = 8` and unnamed; `LetRecursive` proved. E:63-67 no longer charged here (convention). `F(SUBSET)` (E:59) stays charged to row 13. | #1911 (a recursive operator as an operator argument), 95e3b800 (`OpArgOk`, Fragment:366), #1855 (`HigherOrder2`, `LambdaLet` goldens) |
| 46 | CONSTANT/VARIABLE + cfg | `OpConst` P:124 not proved (the `-.` override); `Forms` `Inv` (`h`) not proved | `OpConst` proved; `Forms` P:72 `Inv`, `Small` proved as written. The one cfg line left, `localstd/LocalStd` `Inv` (`CS is not of the fragment`, P:84), is in a module whose model answer is `unknown: a quantifier or CHOOSE over all values` (open) | ddbe73f0 (#1885, a module's own definition of an operator of the language), 469cbe26, 50fd70e6; #1523's `substsAsDefs` (Check:115) as before |
| 47 | ASSUME | the row 43 input; `LetRecursive` 4 | no ASSUME-specific input is uncovered (see Headline for the soft part) | as rows 43, 44 |

Moved forward, still partial:

| # | what is now proved | citation |
|---|---|---|
| 13 SUBSET | `{SUBSET {n}} = {{{}, {n}}}` (setforms.txt:19); `FragPartFun` `OutsideSeq` (P:1027) | #1884 (`\in Seq(B)` of a set of sets), #1897 (`\cap`, `\` of sets of functions, `=` of sets of sets: `setsRep_eq` Lazy:1909, Audit:572) |
| 15 f[x], DOMAIN | `<<[i \in Nat |-> i]>>[1][n] = n` (setforms.txt:69), `[a |-> [i \in Nat |-> i]].a[n] = n` (:70), `LET F == ... IN F[n][1] = n + 1` (:63); `[i \in Nat |-> [j \in Nat |-> i + j]][1][2] = 3` as an assumption; `FragRecApp`, `FragTupleApp`, `FragPartLazy` | #1883 (functions of functions), #1899 and ea5b0031 (`lazyE?`, LazyRep:806: a record's field and a LET-bound function read lazily) |
| 17, 21 | with a state variable `{[{1} -> {n}]} = {{<<n>>}}` (setforms2.txt:25), `LET S(k) == [{1} -> {k}] IN S(n) = {<<n>>}` (:6), `{[a : {n}]} = {{[a |-> n]}}` (:24), `LET S(k) == [a : {k}] IN S(n) = ...` (:5), `LET Id(S) == S IN Id([a : {n}]) = ...` (:15) | as 13 and 15 |
| 23 \X | `{{1} \X {2}} = {{<<1, 2>>}}` (exprs3.txt:25), `LET P(S) == S \X {2} IN P({n}) = {<<n, 2>>}` (setforms3.txt:15), `LET F(S) == S IN F({1} \X {n}) = ...` (setforms4.txt:15) | #1897 |
| 19 recursive function | `fib[n \in Nat] == IF n < 2 THEN n ELSE fib[n-1] + fib[n-2]` with `ASSUME fib = fib` proved; `Fib` goldens; a recursive function over several bounds | #1948, ac84c230, `natRecK_fix` (Card:255), `natRec_fix` (Card:287), Audit:236 |

No row moved on 33 (ENABLED), 45, 49 (#1533 is groundwork only, as before; #1008's `den_tw` TwinDen:81, Audit:454, `twinReads?_flatOf` FlatCheck:625, Audit:455; `tests/prove` `InstFair*` not run). #1926 (SPECIFICATION split at /\), #1953, #1880 (instance names of standard operators), #1867 (`K!Nope`) changed answers but no row's status.

## 1, 3. Per row: status, theorem, golden; per partial row the smallest uncovered definite input

"Model" is what `manyan-sem model` (or `manyan-sem` on a value) answers; "proof" is the first line of `manyan-sem proof` (or `proof -values`). Probe modules are as in recount 3 (`runinv.sh`, `modassume.sh`, `exprs*.txt` through `manyan-sem` and `manyan-sem proof -values`).

### Partial (10)

| # | row | smallest uncovered definite input | model | proof line | theorem; golden |
|---|---|---|---|---|---|
| 13 | SUBSET | `CASE 1 = 1 -> SUBSET {1} [] OTHER -> {}` (exprs3.txt:47) | `{{}, {1}}` | `not proved: not of the fragment` | `fragmentOf?_sound` (Decide:2341, Audit:334); `FragPartFun` P:1027 (`OutsideDomain`: `<<SUBSET {n}>> is not of the fragment`). Also `[<<SUBSET {1}>> EXCEPT ![1] = {}]` (exprs3.txt:38), `<<SUBSET {1}>> \notin [Nat -> SUBSET {1}]` (:46, `TRUE`), `LET Ap(Op(_), a) == Op(a) IN Ap(SUBSET, {1})` (exprs2.txt:62) and `F(SUBSET)` (E:59); with a state variable `[[a |-> SUBSET {n}] EXCEPT !.a = {}].a = {}` (setforms.txt:18), `(CASE n = 1 -> SUBSET {n} [] OTHER -> {}) = {{}, {1}}` (setforms2.txt:51; model `invariant I 2`) |
| 15 | f[x], DOMAIN | `At(f, k) == f[k]` and `ASSUME At([i \in Nat |-> i], 3) = 3` (a function over Nat passed to an operator) | assumptions hold | `assumption 1 not proved: [i \in Nat |-> i] is not of the fragment` | `lazyE?` (LazyRep:806); goldens `FcnLazyArg` P:1149 (5 assumptions), `FcnLazyArgBad` P:1155 (`assume FALSE`), `FcnLazyEq` P:1157, `FcnLazyEqBad` P:1161, `FcnLazyRcd` P:1165 (6), `FcnLazyRcdBad` P:1172, `FragUnion` P:846 (`Outside`: `UNION {{[i \in Nat |-> i]}} # {}`), `FragMapApp` P:870, `FragPart` P:967 (`OutsideMember`). As a value: `[i \in Nat |-> [j \in Nat |-> i + j]][1][2]` (exprs2.txt:32; `3`, `not of the fragment`) |
| 16 | [x \in S \|-> e] | `[[x \in {1,2} |-> {x} \X {1}] EXCEPT ![1] = {}]` (exprs3.txt:41) | `<<{}, {<<2, 1>>}>>` | `not proved: not of the fragment`. Also `[[x \in {1,2} |-> SUBSET {x}] EXCEPT ![1] = {}]` (:40); with a state variable `[[x \in {1,2} |-> SUBSET {x}] EXCEPT ![1] = {}][2] = {{}, {2}}` (setforms2.txt:46) | `fragmentOf?_sound`; the `FcnLazy*` goldens as row 15 |
| 17 | [S -> T] | `[[a |-> [{1} -> {2}]] EXCEPT !.a = {}]` (exprs3.txt:36) | `[a |-> {}]` | `not proved: not of the fragment`; with a state variable `[[a |-> [{1} -> {n}]] EXCEPT !.a = {}].a = {}` (setforms2.txt:43), model holds | `fragmentOf?_sound`; `setsRep_eq` (Lazy:1909, Audit:572) |
| 19 | recursive function | `MutualFcn` P:1099: `fact1[n \in Nat] == fact[n]` defined before `fact` (`RECURSIVE fact`); `Inv == fact1[x] = fact[x] /\ fact[3] = 6` | deadlock 5 (`Inv` holds) | `not proved: fact1, which mentions fact defined after it is not of the fragment` | `natRec_fix` (Card:287, Audit:236); goldens `Fib*` proved, `FibBadZero/Far/Guard` P:1188-1192 model `unknown` (open) |
| 21 | record sets | `[[a |-> [b : {1}]] EXCEPT !.a = {}]` (exprs3.txt:37) | `[a |-> {}]` | `not proved: not of the fragment`; with a state variable `[[a |-> [b : {n}]] EXCEPT !.a = {}].a = {}` (setforms2.txt:44), holds | `fragmentOf?_sound` |
| 23 | \X | `[<<{1} \X {2}>> EXCEPT ![1] = {}]` (exprs3.txt:35), `[[a |-> {1} \X {2}] EXCEPT !.a = {}]` (:34) | `<<{}>>`, `[a |-> {}]` | `not proved: not of the fragment`; with a state variable `{{x} \X {1} : x \in {n, 2}} # {}` (setforms2.txt:30), `[<<{n} \X {2}>> EXCEPT ![1] = {}][1] = {}` (:40), `[[a |-> {n} \X {2}] EXCEPT !.a = {}].a = {}` (:41), holds | `fragmentOf?_sound` |
| 33 | ENABLED | `PrimedEnabled` P:120: `A == x < 2 /\ x' = x + 1`, `Next == x' = x + 1 /\ (ENABLED A)'` | deadlock 2 | `not proved: ENABLED A in the next-state action is not of the fragment` | `enabled_rep` (EnabledRep:79), `enabled_oracle_rep` (:129), Audit:275. Goldens: `Primed` P:70, `RecActionArg` P:101, `InstEnabled` P:318 (`E`, `EU`, `EA`, `Nested`, `Try`, `EP`, `ES`; model `Direct` violated, `Fair` violated), `InstEnabledAtom` P:823 (`Both`, `NotE`, `Impl`, `Iff`), `BookInstance` P:330 (13 invariants, 13 `Always*`, all hold) |
| 45 | RECURSIVE | `RecursiveUnfixedNot` P:1093: `RECURSIVE R(_)`, `R(n) == {x \in Nat : x = n \/ ~(x \in R(n + 1))}`, `ASSUME 3 \in R(0)` | `assume FALSE` | `assumption 1 not proved: R(n + 1) is not of the fragment` | `OpArgOk` (Fragment:366); `MutualFcn` P:1099 as row 19. `RecLocal` P:842, `RecLocalInst` P:844 answer `unknown: the operator Sum` (open). A recursive operator as an argument is proved (row 44). |
| 49 | INSTANCE | `InstEnabled` P:318 `E == I!E` (the `ENABLED` reading, as row 33) | `E` holds | `invariant E not proved: I!E is not of the fragment` | `den_tw` (TwinDen:81, Audit:454), `twinReads?_flatOf` (FlatCheck:625, Audit:455); `InstEnabledAtom` P:823, `BookInstance` P:330; `InstFair*` in `tests/prove` not run |

### Full (36)

Every `exprs` line not proved is `unknown`/`undefined`, except E:59 (row 13) and E:63, E:66, E:67 (`Permutations`, `SortSeq`: outside the 51; E:64, 65, 68, 69 are `unknown`/`undefined` too). `exprs.proofs.out` regenerates identical.

| # | status | theorem; golden |
|---|---|---|
| 1-3, 5, 7-9, 12, 18, 20, 22, 24-27 | full | `exprs` lines; `fragmentOf?_sound` (Decide:2341, Audit:334). Rows 18, 20, 22 stay full by the charging convention (their uncovered forms are charged to 13, 15-17, 21, 23). |
| 10, 11, 14 | full | exprs2-4.txt, setforms*.txt: no `\cup`/`\cap`/`\`, filter or `UNION` form fails alone; of the 358 probe inputs rerun (exprs2-4, setforms1-4, letop, kinds as invariants, plus exprs2-4, letop as values) the not-proved definite ones are all charged to 13, 15-17, 21, 23 (listed above). |
| 28 | full (moved) | `den_uniq` (Uniq:552, Audit:342), `fragmentOf?_sound`; goldens `KindsScope*` P:1111-1119; `kinds.txt` 5 of 5 proved |
| 29-32 | full | probe Act.tla: 11 of 11 proved |
| 35-39 | full | probe T1.tla and `T1s.cfg`: 24 of 24 proved; T2.tla: 21 of 22 proved (Q8 model `unknown: a temporal formula where a value is needed`, open). `law_tbox` (Laws:447), `law_tdiamond` (:452), `law_tleadsto` (:468), `law_twf` (:478), `law_tsf` (:499), `law_tsf_wf` (:510), Audit:397-399; `box_sat`, `leadsTo_sat` (Liveness:169, 173), `wf_sat` (:188), `sf_sat` (:207), Audit:414; `ev_sat` (ProveFlat:436, Audit:426); `model_property_holds_tsem` (TemporalRun:3416, Audit:299), `..._violated_tsem` (:3491), `..._holds_spec` (:3449, Audit:301), `..._violated_spec` (:3530, Audit:302). Goldens `Live`, `Fair`, `Weak`, `Strong` (P:7-35). `CaseProp` `Two`/`None`, `CaseAgree` `Differ`, `CaseClash`, `CaseGap`, `CaseOp` `PGap`/`PDiffer`: model `unknown` (open). |
| 40 (moved) | full | W2.tla: 5 of 12 proved incl. Q11; the 7 not proved all have model `unknown: -+-> of other than state predicates, []P and [][A]_v`. `OpenArrow` P:732, `ArrowCase` P:745, `OpenHolds` P:771, `OpenConstraint` P:777: every not-proved line has model `unknown` |
| 43, 44, 46, 47 (moved) | full | `argsKind?_get` (Decide:516, Audit:576), `EnvRep.zipCall` (Fragment:2169), `OpArgOk` (Fragment:366), `substsAsDefs` (Check:115); goldens `SetArgs`, `SetArgsBad`, `LetRecursive`, `HigherOrder2`, `LambdaLet`, `OpConst`, `Forms`, `SubstConst`, `OverrideIn`, `CfgReplaceInstance`, `CfgReplaceNamed` |
| 48, 50, 51 | full | goldens as before; `LocalInstHidden`, `InstLocalHidden`, `InstLocalNestHidden`: model `unknown` (open). Least certain rows, as before. |

### Open-only (5)

4, 6: unchanged. 34, 41, 42: Hid.tla `property P unknown: the operator \EE`, proof `[] (h \in {0, 1}) is not of the fragment`; `ActCdot` P:821 model `unknown: a state that leaves x with no value`.

## 4. The second number: definite `proofs.out` claims proved

**724 of 805 = 89.9%** (at `dc9ace02d`: 657 of 731 = 89.9%).

Method (`count4.sh`, the line counts that give 657/731 at `dc9ace02d`, reproduced here first):

- proved = lines of `tests/ref/proofs.out` that contain `proved` and not `not proved` (`proved`, `proved as written`, `proved (tsem)`, `proved (tsem, spec)`).
- not proved = lines that contain `not proved`.
- left out = `not proved` lines that say the model gave no answer: `model says unknown`, `cuts its search short`, `answers no more`. Lines that are not claims (`unknown:`, `undefined:`, `error:`, module names) have no `proved` and are not counted.
- denominator = proved + (not proved − left out).

| | proved | not proved | left out | definite | % |
|---|---|---|---|---|---|
| `dc9ace02d` (1086 lines) | 657 | 88 | 14 | 731 | 89.9 |
| `d6e3fff89` (1193 lines) | **724** | 96 | 15 | **805** | **89.9** |

At `dc9ace02d` that is 745 lines with `proved`, 745 − 88 = 657; 657 + (88 − 14) = 731. At this head: 820 − 96 = 724; 724 + (96 − 15) = 805. The golden `proofs.out` regenerates identical, so the count is of what the built binary prints.

The rate did not move (+67 proved, +74 definite claims since `dc9ace02d`: the new goldens are mostly proved, but the `FcnLazy*` pins, 16 lines, are not proved yet).

This count is by the text of the line. 19 of the 81 not-proved lines it counts as definite have a model answer of `unknown` in the module or for that claim (`strict4.py`: `LocalStd` `Inv`, `CaseProp` `Two`/`None`, `DefWhy`, `LocalInstHidden`, `OpenArrow` `Vac`/`NoValF`/`NoValG`, `ArrowCase` `Gap`, `OpenHolds` `Reaches`, `OpenConstraint` `Cut`, `ActCdot`, `CaseAgree` `Differ`, `RecLocal`, `RecLocalInst`, `FcnLazyEqOpen`, `FibBadZero/Far/Guard`). Left out as well: **724 of 786 = 92.1%**. Not comparable to 657/731 (not computed there); given for the reader who wants the model-definite rate.

## Limits

- Sample, not proof: all 215 `exprs` lines, every not-proved line of `proofs.out` (96) with the model's answer for its module and claim, the 358 probe inputs of recount 3 rerun, plus about 15 new `modassume.sh` modules for rows 15, 19, 43, 44. A "full" row means no uncovered definite answer found.
- Reasons for the six moves are read from commit subjects and the probes' before/after, not bisected.
- Row 47's status depends on the charging choice above.
- `FcnLazyArg` is charged to row 15 (a function over Nat passed as an argument). Its first assumption, `At(Id, 3) = 3` with `Id == [i \in Nat |-> i]`, is not proved while `Id[3] = 3` and `[i \in Nat |-> i][3] = 3` are: the gap is the function as an operator's argument, which row 15 had listed only for nested and tuple forms.
- Not measured: `make test-sem` as a whole, TLC comparison, `make mutants-sem`, `tests/prove`.
- The probe scripts' `S=` path is this machine's `.lake/build/bin/manyan-sem`. `count4.sh` and `strict4.py` run from the repo root.
