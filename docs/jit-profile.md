# Where `-jit` spends its time on the Replication corpus

What `-jit` costs, in instructions, on the six models of the arena's Replication corpus and on `bench/quick.sh`'s specs, split by what the instructions do. Measured on main `a2104e84` (0.40.0) and on main with #2103 (`perf-replication`, `c9466c12`) merged; this page changes no code, so the head of its PR is main. Manyan's API can change before 1.0, and so can these numbers: rerun them before building on them.

## Findings

- **On the Replication models `-jit` saves 0.4 to 1.6% of the instructions on main, and 2 to 5% after #2103.** It saves 18% on LedgerChaining, which has no SYMMETRY.
- **SYMMETRY is the cost, before and after #2103.** On main, SYMMETRY is 85 to 96% of the instructions of the five models that use it. #2103 cuts their total by a factor of 2.9 to 5.9 and leaves 50 to 80% of what remains in the same place.
- **The code `-jit` generates runs 3 to 7% of the instructions** of those models, and what it is handed in `JitApi` 3 to 10% more. The guards and what the interpreter still does are 13 to 29%.
- **Compiling at once is not free in instructions either:** with `MANYAN_JIT_AFTER=0`, four of the 13 quick specs take more instructions with `-jit`, `symmetry` 3 times, `partition` 2.4, `closure` 1.3 and `log` 1.1, because their lowered search on packed states is dearer than the interpreter's.

## Method

- `valgrind` 3.22, `--tool=cachegrind --cache-sim=no` for the totals of the first table (total `I refs`), `--tool=callgrind` for the splits (its total is within 0.5% of cachegrind's). One worker, `-workers 1`, on one x86-64 machine, each run once.
- Both builds: `make manyan PGO_TOOLS= CFLAGS='-O2 -g -std=c11 -Wall -Wextra -Wpedantic'`, so no profile-guided optimization and with symbols.
- `-jit` runs with `MANYAN_JIT_AFTER=0`: the build is made at the first state and waited for, so the count does not depend on how fast the machine is. Without it the build waits until the check has run twice as long as `cc` takes. `cc` runs as a child process that valgrind does not trace, so its instructions are in no figure here; the wall time of a short `-jit` check is above what these counts say (Raft with #2103: 2.7 s without `-jit`, 4.4 s with it).
- Models: `Vanlightly/raft-tlaplus` at `69ad9d6` (`standard-raft/Raft.cfg`, `RaftWithReconfigJointConsensus.cfg`, `pull-raft/PullRaft.cfg`, `PullRaftVariant2.cfg`, `raft-and-fsync/RaftFsync.cfg`) and `Vanlightly/bookkeeper-tlaplus` at `fe199dc` (`LedgerChaining.cfg`, with CommunityModules `202612160103` beside it for `SequencesExt`), the six of tlaplus-arena's `corpora/replication.toml`. The bench specs are staged as `bench/quick.sh` stages them.
- Every run of every model, with and without `-jit`, on main and with #2103, ended with the same verdict and the same states generated and distinct as TLC 1.8.0 (`52a6ba2d8259`, `-workers 1 -fp 0 -seed 0`): the counts in the tables are TLC's.
- **A cap on one model.** Under cachegrind main takes about 35 minutes on the whole of `RaftWithReconfigJointConsensus`, more than the 30 minutes a background job here may run. Its rows marked `MaxReconfigs = 1` are the same model with that one constant changed from 2 to 1 in the `.cfg`, for all four builds alike (TLC: 187081 generated, 75608 distinct, a deadlock at depth 12). The whole model is measured with #2103 only (`sym` columns: 100.55 G without `-jit`, 98.30 G with it, the same counts as TLC's, 280147 generated and 115859 distinct); main's two runs of it are not done yet.

## Instructions, Replication models

Ir is in billions (G). The first ratio divides the instructions of main+#2103 with `-jit` by those of main without it; the second, those of main with `-jit` by main without it. Since this page changes no code, its head's `-jit` is main's `-jit`.

| model | Ir main, interpreter (G) | Ir main `-jit` (G) | Ir main+#2103, interpreter (G) | Ir main+#2103 `-jit` (G) | ratio: main+#2103 `-jit` / main | ratio: main `-jit` / main | states generated / distinct | verdict |
|---|---|---|---|---|---|---|---|---|
| PullRaft | 95.74 | 94.22 | 28.02 | 26.50 | 0.28 | 0.98 | 311817 / 105961 | deadlock |
| PullRaftVariant2 | 135.45 | 133.58 | 38.37 | 36.51 | 0.27 | 0.99 | 344832 / 120527 | deadlock |
| RaftFsync | 161.35 | 159.53 | 50.75 | 48.94 | 0.30 | 0.99 | 498783 / 164265 | deadlock |
| Raft | 92.32 | 91.26 | 32.26 | 31.20 | 0.34 | 0.99 | 244009 / 86097 | deadlock |
| RaftWithReconfigJointConsensus | not run | not run | 100.55 | 98.30 | - | - | 280147 / 115859 | deadlock |
| RaftWithReconfigJointConsensus, `MaxReconfigs = 1` | 415.79 | 414.32 | 71.03 | 69.56 | 0.17 | 1.00 | 187081 / 75608 | deadlock |
| LedgerChaining | 24.08 | 19.86 | 24.08 | 19.86 | 0.82 | 0.82 | 2207914 / 375963 | no error |

## Instructions, `bench/quick.sh`'s specs

| model | Ir main, interpreter (G) | Ir main `-jit` (G) | Ir main+#2103, interpreter (G) | Ir main+#2103 `-jit` (G) | ratio: main+#2103 `-jit` / main | ratio: main `-jit` / main | states generated / distinct | verdict |
|---|---|---|---|---|---|---|---|---|
| closure | 7.30 | 9.76 | 7.30 | 9.76 | 1.34 | 1.34 | 524290 / 65536 | no error |
| counters | 13.93 | 9.09 | 13.93 | 9.09 | 0.65 | 0.65 | 5764802 / 823543 | no error |
| liveness | 3.24 | 3.17 | 3.24 | 3.17 | 0.98 | 0.98 | 116641 / 38880 | no error |
| log | 0.93 | 1.03 | 0.93 | 1.03 | 1.11 | 1.11 | 283223 / 31501 | no error |
| marks | 2.43 | 2.42 | 2.43 | 2.43 | 1.00 | 1.00 | 32401 / 7776 | no error |
| mutex | 0.34 | 0.32 | 0.34 | 0.31 | 0.91 | 0.94 | 33031 / 11365 | no error |
| partition | 3.46 | 8.21 | 3.46 | 8.21 | 2.37 | 2.37 | 703585 / 21147 | no error |
| queue | 2.35 | 2.15 | 2.35 | 2.17 | 0.93 | 0.92 | 367249 / 183680 | no error |
| recursion | 5.90 | 3.04 | 5.90 | 3.04 | 0.52 | 0.52 | 1093751 / 78125 | no error |
| refinement | 0.78 | 0.72 | 0.78 | 0.72 | 0.92 | 0.92 | 104977 / 30618 | no error |
| symmetry | 2.35 | 7.04 | 2.35 | 7.04 | 3.00 | 3.00 | 154057 / 21123 | no error |
| tree | 20.11 | 20.06 | 20.11 | 20.07 | 1.00 | 1.00 | 1200001 / 1200001 | no error |
| walk | 3.84 | 3.85 | 3.84 | 3.85 | 1.00 | 1.00 | 1536 / 768 | no error |

## Where the instructions go

Each instruction is charged to the function that executes it, and the functions to these groups:

| group | functions |
|---|---|
| generated code | functions of the `jit.so` that `cc` built (`j*`, `g*`, `r*`, `AP`, `inv*`) |
| compile | lowering and C emission in process: `ly_lower*`, `ly_fold*`, `ly_comp*`, `ly_infer*`, `ly_shape*`, `jit_compile`, `jit_gen*`, `jit_expr` |
| packed-state engine | the search of lowered actions on packed states: the other `ly_*` (`ly_expand`, `ly_pack`, `ly_emit`, `ly_rank`, ...) |
| guards | `guard_*`, `fast_guards`, `fast_expand`, `fast_emit`, `fast_holds`, `fr_*` run as guards, `fg_plain` |
| fingerprint | `fp_value` and its kin, `value_hash`, `memo_hash`, `ly_hash` |
| seen table | `fp_find`, `fp_probe`, `fp_put`, `fp_insert`, `fp_prefetch`, `fp_run*`, `ly_found`, `ly_slot_find` |
| symmetry | `least_permutation`, `permute_value`, `permute_build`, `symmetry_*` |
| JitApi callbacks | the functions generated code is handed in `JitApi`, as their own instructions: `jit_eq`, `fast_eq`, `fast_in`, `jit_apply`, `apply_node`, `fcn_index`, `fcn_update`, `set_member`, `fg_cont`, `jit_holds`, `jit_formulas`, `jit_quant`, `jit_record`, `jit_elements` |
| interpreter fallback | everything else: `ev_*`, `element_of`, `tuples_cmp`, `encode`, `decode`, `gn_*`, `fr_interp`, ... |

Functions that serve all of them are charged to the group of their callers, in proportion to what each caller spent in a call to them (the call graph, to a fixed point): comparing (`vcmp`, `veq`, `cmp_pair`), sorting (`qsort`, `msort_with_tmp`) and value building (`alloc`, `list_add`, `mk_fcn_from`, `set_normalize`, `mk_*`, `memcpy`, `memset`). So `vcmp` called from `least_permutation` counts as symmetry. The last column, *leaf helpers*, is what those functions spend themselves, whoever called: it is the value allocation, building and free, the comparing and the sorting in the table.

### Main with `-jit`

| model | total Ir (G) | generated code | compile | packed-state engine | guards | fingerprint | seen table | symmetry | JitApi callbacks | interpreter fallback | leaf helpers |
|---|---|---|---|---|---|---|---|---|---|---|---|
| PullRaft | 93.9 | 1.8% | 0.0% | 0.0% | 1.4% | 2.2% | 0.1% | 84.8% | 2.7% | 7.0% | 66.0% |
| PullRaftVariant2 | 133.2 | 1.6% | 0.0% | 0.0% | 1.1% | 2.2% | 0.1% | 86.8% | 2.4% | 5.8% | 66.9% |
| RaftFsync | 159.1 | 1.5% | 0.0% | 0.0% | 1.3% | 1.8% | 0.1% | 87.1% | 1.5% | 6.7% | 67.3% |
| Raft | 91.0 | 1.5% | 0.0% | 0.0% | 1.2% | 1.3% | 0.1% | 86.9% | 1.9% | 7.1% | 67.6% |
| JointCap | 413.2 | 0.5% | 0.0% | 0.0% | 0.4% | 0.6% | 0.0% | 96.2% | 0.4% | 1.9% | 69.6% |
| LedgerChaining | 19.8 | 24.6% | 0.0% | 0.0% | 12.8% | 5.5% | 1.5% | 0.0% | 16.6% | 38.9% | 5.8% |
| closure | 9.8 | 16.6% | 0.1% | 3.7% | 2.7% | 2.0% | 0.7% | 0.0% | 5.7% | 68.5% | 14.4% |
| counters | 9.1 | 9.7% | 0.1% | 57.0% | 0.1% | 8.7% | 11.2% | 0.0% | 0.0% | 13.2% | 5.9% |
| liveness | 3.2 | 1.7% | 0.0% | 0.0% | 5.2% | 2.5% | 0.7% | 0.0% | 1.9% | 88.0% | 9.6% |
| log | 1.0 | 3.7% | 0.6% | 59.1% | 0.5% | 12.8% | 3.7% | 0.0% | 0.3% | 19.5% | 6.9% |
| marks | 2.4 | 0.2% | 0.0% | 0.0% | 0.8% | 0.4% | 0.2% | 0.0% | 3.2% | 95.1% | 16.7% |
| mutex | 0.3 | 9.8% | 1.2% | 64.3% | 0.3% | 2.8% | 4.9% | 0.0% | 0.2% | 16.6% | 5.8% |
| partition | 8.2 | 1.9% | 0.2% | 58.5% | 0.1% | 1.6% | 0.9% | 0.0% | 0.2% | 36.5% | 31.5% |
| queue | 2.1 | 5.4% | 0.3% | 69.5% | 0.1% | 9.6% | 3.5% | 0.0% | 0.0% | 11.5% | 4.4% |
| recursion | 3.0 | 4.4% | 0.0% | 41.8% | 0.0% | 5.2% | 5.0% | 0.0% | 1.0% | 42.4% | 12.5% |
| refinement | 0.7 | 13.0% | 0.0% | 0.0% | 11.8% | 0.9% | 1.9% | 0.0% | 20.9% | 51.4% | 27.1% |
| symmetry | 7.0 | 3.5% | 0.2% | 37.7% | 3.5% | 5.9% | 0.4% | 0.0% | 1.8% | 47.1% | 20.8% |
| tree | 20.0 | 2.6% | 0.0% | 0.0% | 2.8% | 0.5% | 1.7% | 0.0% | 1.3% | 91.0% | 11.6% |
| walk | 3.8 | 0.0% | 0.1% | 0.1% | 1.0% | 0.4% | 0.0% | 0.0% | 2.3% | 96.1% | 19.9% |

### Main with #2103 and `-jit`

| model | total Ir (G) | generated code | compile | packed-state engine | guards | fingerprint | seen table | symmetry | JitApi callbacks | interpreter fallback | leaf helpers |
|---|---|---|---|---|---|---|---|---|---|---|---|
| PullRaft | 26.4 | 6.5% | 0.0% | 0.0% | 4.9% | 4.4% | 0.3% | 50.2% | 9.6% | 24.0% | 38.6% |
| PullRaftVariant2 | 36.4 | 5.8% | 0.0% | 0.0% | 4.1% | 4.4% | 0.2% | 56.1% | 9.0% | 20.5% | 40.3% |
| RaftFsync | 48.8 | 4.8% | 0.0% | 0.0% | 4.3% | 3.9% | 0.3% | 60.6% | 4.8% | 21.2% | 44.1% |
| Raft | 31.1 | 4.4% | 0.0% | 0.0% | 3.5% | 2.6% | 0.2% | 63.4% | 5.6% | 20.3% | 48.4% |
| JointCap | 69.3 | 2.9% | 0.0% | 0.0% | 2.2% | 1.8% | 0.1% | 79.7% | 2.6% | 10.7% | 53.1% |
| RaftWithReconfigJointConsensus | 97.9 | 3.0% | 0.0% | 0.0% | 2.5% | 1.9% | 0.1% | 78.7% | 2.6% | 11.2% | 52.4% |
| LedgerChaining | 19.8 | 24.6% | 0.0% | 0.0% | 12.8% | 5.5% | 1.5% | 0.0% | 16.6% | 38.9% | 5.8% |
| closure | 9.8 | 16.6% | 0.1% | 3.7% | 2.7% | 2.0% | 0.7% | 0.0% | 5.7% | 68.5% | 14.5% |
| counters | 9.1 | 9.7% | 0.1% | 57.2% | 0.0% | 8.7% | 11.2% | 0.0% | 0.0% | 13.0% | 5.8% |
| liveness | 3.2 | 1.7% | 0.0% | 0.0% | 5.2% | 2.5% | 0.7% | 0.0% | 1.9% | 88.1% | 9.7% |
| log | 1.0 | 3.7% | 0.6% | 59.0% | 0.5% | 12.7% | 3.7% | 0.0% | 0.3% | 19.5% | 7.0% |
| marks | 2.4 | 0.2% | 0.0% | 0.0% | 0.8% | 0.4% | 0.2% | 0.0% | 3.2% | 95.1% | 16.7% |
| mutex | 0.3 | 10.8% | 2.3% | 56.8% | 0.9% | 2.7% | 4.7% | 0.0% | 0.5% | 21.1% | 9.2% |
| partition | 8.2 | 1.9% | 0.2% | 58.5% | 0.1% | 1.6% | 0.9% | 0.0% | 0.2% | 36.5% | 31.5% |
| queue | 2.2 | 5.4% | 0.6% | 68.1% | 0.1% | 9.5% | 3.5% | 0.0% | 0.0% | 12.8% | 5.3% |
| recursion | 3.0 | 4.4% | 0.0% | 41.8% | 0.0% | 5.2% | 5.0% | 0.0% | 1.0% | 42.4% | 12.5% |
| refinement | 0.7 | 13.0% | 0.0% | 0.0% | 11.8% | 0.9% | 1.9% | 0.0% | 20.9% | 51.5% | 27.2% |
| symmetry | 7.0 | 3.6% | 0.2% | 37.6% | 3.5% | 5.9% | 0.4% | 0.0% | 1.8% | 47.2% | 20.8% |
| tree | 20.0 | 2.6% | 0.0% | 0.0% | 2.8% | 0.5% | 1.7% | 0.0% | 1.3% | 91.0% | 11.6% |
| walk | 3.8 | 0.0% | 0.1% | 0.1% | 1.0% | 0.4% | 0.0% | 0.0% | 2.3% | 96.1% | 19.9% |

`JointCap` is `RaftWithReconfigJointConsensus` with `MaxReconfigs = 1`; the row of the whole model is in the second table only. None of the Replication models is lowered to packed states, so their *compile* and *packed-state engine* columns are 0; the quick specs that are, lose in those columns what they win in the others.

## The five hotspots of `-jit` after #2103

Self instructions, summed over the six Replication models (231.8 G at main+#2103 with `-jit`; `RaftWithReconfigJointConsensus` with `MaxReconfigs = 1`). The first three are mostly one job, the canonical form of a state under SYMMETRY, as `least_permutation` asks it of `permute_value` and `permute_build` for each permutation, at 59.7% of all instructions with everything it calls.

| # | functions | share of Ir | what it is |
|---|---|---|---|
| 1 | `vcmp`, `msort_with_tmp`, `qsort_r`, `veq`, `cmp_pair` | 25.5% | ordering: each set and function the permutations rebuild is sorted and compared again (`vcmp` 15.0%, `msort_with_tmp` 7.7%, `qsort_r` 1.2%) |
| 2 | `permute_build`, `permute_value` | 23.7% | the rebuild itself, `permute_build` 15.9% and `permute_value` 7.9% |
| 3 | `list_add`, `mk_fcn_from`, `mk_fcn`, `mk_set`, `set_normalize`, `alloc`, `memcpy`, `memset` | 15.7% | building the values the rebuild returns (`list_add` 5.7%, `mk_fcn_from` 2.4%, `alloc` 1.4%) |
| 4 | `value_hash`, `encode`, `decode` | 7.0% | fingerprint of a state, and packing and unpacking its variables (`value_hash` 3.2%, `encode` 2.6%, `decode` 1.0%) |
| 5 | `fast_expand`, and the `JitApi` callbacks it reaches from generated code: `gn_formula`, `fr_interp`, `jit_holds`, `fg_cont`, `jit_apply`, `fr_native`, `fast_in`, `fcn_update` | 24.5% with all it calls; generated code itself 6.2% | the successors: `gn_formula` 9.6%, `fr_interp` 8.6%, `jit_holds` 8.1%, `fg_cont` 7.1% and `jit_apply` 3.7% of all instructions, with what they call (they nest, so they do not add) |

Hotspots 1 to 3 are 64.9% together, and 59.7% is below `least_permutation`; 4 is partly the hash of each image. On main, before #2103, 1 to 3 were 33.4%, 23.9% and 31.8% (`permute_value` alone 23.9%, `msort_with_tmp` 14.0%).

## What is left

- **SYMMETRY first.** 50 to 80% of the five models' instructions after #2103, 63% on Raft. Whatever `-jit` does to the successors is bounded by the remaining 20 to 50%: with every successor free, Raft would still take at least 0.63 of the instructions it takes now. The neighbours are `least_permutation` and `symmetry_tables` (idea 5 of manyan#2101, its second step: a table of the smallest images of the words that recur).
- **Then the calls back.** In the successors, generated code is 3 to 7% and the calls it makes to `gn_formula`, `fr_interp`, `jit_holds` and `fg_cont` are a larger part of the instructions than the code itself. What stays in the engine for a conjunction that is not lowered is what `-jit` has left to move.
- **On models with no SYMMETRY `-jit` does win:** LedgerChaining 0.82, `counters` 0.65, `recursion` 0.52. There the split is generated code 25%, `JitApi` callbacks 17%, guards 13%, fingerprint 6%, interpreter 39% (LedgerChaining).
- **A lowered search can cost more than the interpreter's:** `partition`, `symmetry`, `closure` and `log`. `encode` and `decode`, which move states between packed and boxed form for the parts left to the interpreter, are 18% of `partition` and 19% of `symmetry`.
- **Not measured:** wall time with `cc`'s share (only Raft's, above), the default build threshold (the counts force the build at the first state), more than one worker, and any model but these.
