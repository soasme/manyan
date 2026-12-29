# Design specs

One TLA⁺ spec for each feature, at the level a user sees it: its state, its
steps, the crashes and races between them, and its guarantees as invariants
(and properties where liveness matters). A new feature gets its spec before its
implementation; an implementation PR links it. Specular scans check the code
against it later.

`specs/FEATURE/Module.tla` is a spec. `Module.cfg` is its config, and
`Module_NAME.cfg` any more, each small enough to check in minutes.

```
make test-specs        # every config must pass in ./manyan
make test-specs-tlc    # and TLC (make tla-tools) must print the same report
```

CI (`.github/workflows/specs.yml`) runs both on a change under `specs/`.

| Spec | Guarantees | Configs | CI job |
|---|---|---|---|
| [`comp-parallel/CompParallel.tla`](comp-parallel/CompParallel.tla): `-comp` with `-workers`, the parallel packed search (#1645) | Same counts, verdict and shortest trace as one worker; each batch taken once, each state expanded once; a full claim table or a state outside a layout's bound is left to the search, in order, and never dropped; a dead worker ends the check | `CompParallel`, `_two` (2 workers), `_bad` (an error), `_full` (a table of 2), `_overflow`, `_died`; hunts `_twice` (a state given back is expanded twice), `_ok` | specs / manyan, tlc |
| [`fpstop/Fpstop.tla`](fpstop/Fpstop.tla): `-fpstop`, its checkpoint and `-recover` with more room | The check stops, never takes more than its room, with no verdict and counts never below its checkpoint's; recovered with room for all, it ends with the verdict and counts of a check that never stopped; any room ends | `Fpstop`, `Fpstop_bad` (a violation); hunts `Fpstop_counts` (#1677), `Fpstop_noroom` (#1678), `Fpstop_ok` (the end is reachable) | specs / manyan, tlc |
| [`in-memo/InMemo.tla`](in-memo/InMemo.tla): `x \in S`, S a constant set, kept across states by the address of x | Each answer is the test's own, and each value tested is left in order (`compared`), as without the memo: an answer is kept only for a value the search decoded (ids_arena), by its site, and only in the epoch `ids_drop` moves | `InMemo`; hunts `_noepoch` (an answer kept past `ids_drop`, its address now another value's), `_scratch` (an answer kept for a scratch address), `_onekey` (an answer kept by address only, given to another site's set) | specs / manyan, tlc |
| [`memory/Memory.tla`](memory/Memory.tla): the memory limit (`-memory`, and the Linux default) and exit 125 | At the limit: the counts, no verdict, exit 125, workers ended, files removed; a verdict reached first stands; the kernel does not kill the check while what is allocated between a crossing of the budget and the stop fits in the margin | `Memory`, `Memory_small`; hunts `Memory_burst` (an allocation past the margin is killed with no counts, as the manual says), `Memory_limit` (the limit is reachable) | specs / manyan, tlc |
| [`output/Output.tla`](output/Output.tla): an output that cannot be written, as on a full disk (#1592), and the exit status | No loss is silent: each output that failed is said on standard error, where that works, and the check does not exit 0; the status of an error found stays; a check that lost nothing exits as it did | `Output`, `Output_error`; hunts `Output_unchecked_close` and `Output_unchecked_write` (the code that does not look at a close or a write, as before #1592) | specs / manyan, tlc |
| [`partitions/Partitions.tla`](partitions/Partitions.tla): `-coordinator -partitions N` with `-join`, and `SYMMETRY` | A completed check has one machine's counts; each state is kept by its owner alone; an error comes with a shortest behavior; under `SYMMETRY` a class is found from its least parent whatever the order of messages; a lost worker ends the check | `Partitions`, `Partitions_plain`, `Partitions_bad`; hunts `Partitions_1676` (every joiner refuses: the coordinator waits for ever, a design question: should it give up?), `Partitions_ok` (the end is reachable) | specs / manyan, tlc |
| [`recover/Recover.tla`](recover/Recover.tla): `-checkpoint` and `-recover`, killed at any moment | A check killed and recovered, any number of times, prints the report of an uninterrupted one (verdict, counts, coverage); a checkpoint of another model is refused, and one's own never. | `Recover`; hunts `Recover_1473` (the last liveness check is not kept, open), `Recover_1562` (the coverage count; fixed), `Recover_1636` (a model name with the time in it, open) | specs / manyan, tlc |
| [`seq-layout/SeqLayout.tla`](seq-layout/SeqLayout.tla): `-comp`'s layout of `x \in Seq(S)`, `S` finite: a length and `Cap` cells | What is loaded is what was stored, whatever its length: a sequence longer than `Cap` does not pack and is stored and expanded by the engine; a fingerprint sums only the cells within the length, so the search counts the states the engine does | `SeqLayout`; hunts `_cut` (a longer value packed and cut), `_stale` (the cells past the length in the fingerprint: one value, two states) | specs / manyan, tlc |
| [`tlceval/TlcEval.tla`](tlceval/TlcEval.tla): when `TLCEval` keeps a value (#1331, #1293) | Computed now wherever TLC's context binds something, the value first computed where it binds nothing; the violation a kept value hid is found | `TlcEval`; hunts `TlcEval_reset` and `TlcEval_hidden` (#1331), `TlcEval_letbinds` (#1293) | specs / manyan, tlc |
| [`workers/Workers.tla`](workers/Workers.tla): `-workers` claims, and a worker dying while it holds one | A level is what one process finds: each new state settled once, by the earliest batch to reach it. A worker's death ends the check with "a worker stopped", never a wait for ever. | `Workers`, `Workers_plain`, `Workers_nodeath`; `Workers_before1474` is a hunt: the code before #1474 hangs | specs / manyan, tlc |
