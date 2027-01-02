# Optimizations

What made Manyan fast, what was tried and gave nothing, and how to measure.
Each entry gives wall-clock seconds on the bench specs (arm64, best of 5)
before and after; [benchmark.md](benchmark.md) has the current comparison
with TLC.

## Measuring

- `bench/quick.sh [-workers N] OLD NEW`: the best of 5 runs of each engine
  on each bench spec, side by side. Compare binaries built from two
  commits, at the same time; nothing else may run meanwhile (a stray
  background job once hid a result).
- `sample PID 3 -file out.sample` on a build with `-O2 -g`, run on a model
  big enough to sample (counters with `Max = 8`: 4.78M states). Self
  samples point at the hot function; to split an inlined one, build a copy
  with `__attribute__((noinline))` on its parts.
- To count work instead of time, build a copy that counts `eval` calls by
  kind and arena allocations by caller (`__builtin_return_address`). For
  counters: 148 evaluations and 53 allocations per state expanded.
- `make bench` re-measures [benchmark.md](benchmark.md) against TLC with the
  profile-guided build; do it before a release.

## Kept

In the order they were made.

| change | effect |
|---|---|
| Fingerprints hash values directly, not their encoding; the encoding is made only for new states; a fingerprint slot keeps the state beside it | counters 2.34 → 1.63 |
| Standard-module operators of up to four arguments take them on the stack | (in the above) |
| Workers: forked processes expand wide levels over a shared store; the search merges in order, so output is that of one process | counters 1.62 → 0.58 with 8 |
| `sigsetjmp(.., 0)`: no signal-mask system calls per handler | (in the above) |
| A binding read from the current state keeps its value for the state's expansion | closure 284 → 1.12 |
| Workers claim a new state once: one invariant check per state, not per worker | duplicate work no longer grows with workers |
| Union of sorted sets merges; small sets sort by insertion; arrays the caller fills are not zeroed | closure 1.16 → 0.90, counters 1.66 → 1.48 |
| Workers merge each batch as it is done and find seen states themselves | counters 0.46 → 0.38 with 8 |
| Atoms and tuples compare without the general case | closure 0.86 → 0.83 |
| An argument that is a bound name with a fixed value binds the value, not a thunk; `x \in S` quantifies without a stack | closure 0.83 → 0.70, counters 1.27 → 1.18 |
| Fingerprints: an atom hashes inline | counters 1.18 → 1.15 |
| Fingerprints are sums of element hashes, kept by each set and function, so EXCEPT and Append update them by one term and decoding computes them | counters 1.15 → 1.04 |
| `eval` is an inline lookup in a table of one function per kind, so each call site has its own indirect branch to predict | closure 0.68 → 0.60, counters 1.04 → 0.88 |
| Set membership compares atoms and flat tuples inline in its binary search | closure 0.61 → 0.57 |
| EXCEPT looks its key up once, not three times | counters 0.88 → 0.86 |
| `-workers N` is N processes: the search expands a batch while it waits for one, instead of spinning | counters (4.78M states) 1.65 → 1.55 with 8 |
| Workers take room in the claim table 64 claims at a time, not one atomic add per claim | counters 0.28 → 0.23 with 8 |
| Profile-guided optimization (`make`), trained on the conformance suite (training on the bench specs instead gains about as much, so the suite is a fair profile) | clang: closure 0.55 → 0.48, counters 0.85 → 0.72, queue 0.18 → 0.16; gcc 15: counters 1.00 → 0.82 |
| An instance's substitution of state level, but a variable, is computed once per state, as TLC keeps a LazyValue | refinement with K = 8 2.09 → 1.55, counters (no instance) +1% |
| `<<x, y>> \in S`, of atoms and an enumerated S, probes S with the components, not a tuple made of them | closure 0.48 → 0.46 |
| A stored state's words are zigzag varints, a small number one byte | memory: PaxosCommit 2067 → 1140 MB, counters 188 → 145 MB; time: counters +3%, others under 1% |
| Two enumerated sets or tuples compare their atoms first, before `vcmp`'s checks for other kinds | partition with N = 10 1.25 → 1.15; tuples too: Examples' TLCSailfish1 9.95 → 9.65 |
| A native operator reached through an instance takes its arguments as values, without thunks, as `ev_call` does; a root module's call through instances without parameters keeps its `Inst` chain on the expression | Examples' Huang (1 worker) 66 → 46 → 43 |
| `r.f` keeps on the expression where the field was in the last record, and checks there first | Examples' MCPaxosSmall (1 worker) 20.3 → 18.6, 12% fewer instructions |
| Computing the initial states, the scratch arena takes regions: a quantifier's body and an initial state's invariants drop what they made, as constants do | Examples' MCBakery (655200 initial states) 2.14 → 1.93, 1.2 → 0.4 GB |
| A declaration keeps the index of its substitution by the module last instantiated, not searching the instance's substitutions at each read | instructions: Examples' AllocatorImplementation −3.6%, MCPaxosSmall −1.8% |
| A declaration read outside an instance skips the instance and ENABLED checks (a separate noinline function); a stored word under 64 writes one byte inline; `gen` does not expand a constant call | against 0.6.0's bench regressions: counters 2549 → 2510 M cycles, symmetry 621 → 606, log 173 → 165 |
| Workers compute the initial states: `Init`'s first choices split it into slices, numbered as one process takes them; each worker computes a batch of slices, skipping the others' alternatives, and the search merges them in order through the claims a level uses | Examples' MCBakery (4 workers) 1.33 → 0.73, its initial states 1.06 → 0.42 |
| A temporal property's action atoms are kept for each edge of the state graph, not evaluated again for each tableau node and each pass over the product | Examples' AllocatorImplementation 1.34 → 0.99 (1 worker), 1.11 → 0.76 (4); its atoms were evaluated 32 times an edge |
| With workers, a property's action atoms are evaluated on every edge in parallel before its check; one that fails, prints or draws is left to the check. Not for a property of state atoms alone: forking and decoding each state costs more than the check spends on them | Examples' AllocatorImplementation 0.75 → 0.52 (4 workers), 0.85 → 0.69 (2), and 0.65 (4) before an atom `~A` shared `A`'s value, which it evaluated twice; the quick bench's liveness, ten properties of state atoms, 0.16 → 0.24 before that exception |
| The scratch arena takes regions through the whole search, and a filter's test is one; a region keeps one chunk it drops for the next | Examples' MCInnerSerial: over 4 GB → 0.47 GB, 310 s (TLC 354 s); closure 0.51 → 0.53 s (plain -O2), the rest flat |
| An argument's value is kept while an initial state's invariants are checked, as for any other state: only a read of the initial state being found changes | tests/tla/MCInitSlices with 5552 initial states (a recursive operator passing its accumulator) 24.5 → 0.61; each `force` evaluated its thunk again, and that its argument's, down the recursion |
| A constant operator whose body loops is computed once for each list of arguments of one value each, where computing it had no effect; one whose calls keep taking other values stops trying; Naturals' operators reached through an instance take `ev_call`'s integer path | Examples' Huang (1 worker) 36.2 → 9.1 |
| `vcmp` compares a function's or record's keys and values inline where both are atoms, as it does a tuple's and a set's | Examples' MCInnerSerial 244.9 → 224.4 s, 9% fewer instructions (without PGO) |
| A state's steps kept in their own array, only with a temporal property; a fingerprint slot holds the fingerprint's high half and the state, the record the whole | memory: MCKVSSafetySmall 798 → 694 MB with 1 worker, 1197 → 1009 MB with 4; time unchanged |
| With one worker, the state records are one mapping, reserved, and each fingerprint table its own, unmapped as it grows (macOS's malloc keeps a large block freed) | memory: MCKVSSafetySmall 695 → 511 MB with 1 worker; time unchanged |
| With workers, a new state's encoding goes in the store's other half, not a worker's region the search copies from; a successor found is its action and its state or claim, 8 bytes, the claim keeping a new one's fingerprint | memory: MCKVSSafetySmall's search with 4 workers 1009 → 753 MB (the found successors 229 → 79 MB); time unchanged |
| Each temporal property's product in an arena of its own, dropped with it; the initial predicates' evaluations dropped after each initial state | memory: CoffeeCan3000Beans 5.54 → 4.67 GB, 13.6 → 10.6 s |
| A variable's value of 4 bytes or more interned, as SPIN's collapse compression: a state keeps its id; a variable whose interning costs more than it saves over 16384 values is kept whole | memory: DijkstraMutex Safety-4-processors (33.3M states) 4.39 → 2.08 GB; queue 26 → 16 MB |
| A state's record keeps neither its depth, found from the first state of each level, nor its encoding's length: 32 → 24 bytes | memory: DijkstraMutex Safety-4-processors 2.08 → 1.82 GB; counters 68 → 62 MB |
| A filter over a record set or product makes each element in turn; liveness decodes states into an arena emptied for each check | memory: CoffeeCan at 1500 beans, safety 495 → 205 MB, liveness 1071 → 807 MB |
| Liveness decodes each interned value once for all the states that share it; a product node 56 → 40 bytes | memory: aba_asyn_byz's decoded states 2676 → 242 MB; liveness 51 → 39 MB, 2% fewer instructions |
| A state's steps in one mapped pool; the product's nodes mapped once; a product successor its step's index, the action found from it; an atom cached only where it is evaluated, a state predicate on states and an action on steps | memory: aba_asyn_byz 5.07 → 3.98 GB, 33.2 → 30.7 s |
| Arena memory 8-byte aligned, not 16: a value takes its 72 bytes, not 80; the few `__int128` arrays align themselves. An alignment check on every allocation cost 1-3% | memory: CoffeeCan at 1500, safety 205 → 188 MB |
| A variable with too many values to intern whole has its elements or values of 8 bytes or more interned; a fingerprint slot is the state's index alone, 4 bytes, the record holding the fingerprint. Parts under 8 bytes cost `closure` 2% for little | ElevatorSafetyLarge's store 65.6 → 26.1 bytes a state; counters 62 → 54 MB |
| With one worker the store mapped once, as with several; a state's record packs its store offset, 40 bits, with its action, 24: 20 bytes | ElevatorSafetyLarge (59M states) over 4 GB → 3854 MB, 479 s (TLC 1715 s) |
| Liveness's decoded states dropped once past 32 MB, where no check holds one (between the states the product is built from, and the steps of its components' searches); a state's list of product nodes grows from one, not eight; the successors TLC generates again kept only under symmetry or a view, which use them | memory: 823543 counters (bench/counters.tla with `WF_c(Next)` and `[]<>(\E p \in Procs : c[p] < Max)`) 525 → 343 MB with 1 worker, 547 → 364 MB with 4; time flat (Linux, x86-64, 4 cores) |
| With workers, the `<>[]` conditions of a group of one error model on every edge of the product are evaluated in parallel before its search, past 100000 evaluations, as they were for groups of several; the shared result of their searches is made before the workers fork | the same counters, 4 workers, 3.22 → 2.75 s; AllocatorImplementation and MCLiveWriteThroughCache flat. Every state atom filled first, too, made AllocatorImplementation +25%: most of its 115 fairness conditions are never asked |
| An interned value looked up by the hash its fingerprint keeps on it; a fingerprint slot keeps the fingerprint's top 2 bits beside the state's index; a worker stops interning a variable that does not pay after its share of the window, not the whole of it; a new state's depth its parent's, known | against 0.15.0, plain -O2 cycles: queue +12% → +3%, counters +4% → +0.5%; 8 workers' CPU: recursion 0.47 → 0.45 s (0.15.0 0.45) |
| Symbolic: a word made by + or - keeps its sum of words; a sum's word is the first made for it, and one that cancels or merges is built from its sum, so (a + d) - (b + d) is a - b's literals. Each + and - still asserts it does not overflow | tests/symbolic MC_FoldExcept3 22.1 → 0.7 s; make test-symbolic 27.7 → 19.0 s. Rebuilding every sum, not only those that cancel, made MC_ERC20 18 → 38 s |
| Symbolic: a learned clause minimized recursively, through reasons of reasons, as MiniSat | Paxos at length 7 378G → 203G instructions; MC_ERC20 at 5 +2.9% |
| What TLC evaluates as it expands each state, evaluated after the search (6c39f84) by the workers, each a batch of 1024 states, past 4096 states; the search does it again in order only if one failed. An atom's kept values are found by a hash of what its context binds, not the context's address, so the check after takes them: each check binds `\A x \in S` anew | AllocatorImplementation 1.96 → 0.94 s with 4 workers, 2.97 → 2.37 s with 1 (its check evaluated 549K atoms again); the liveness bench at N = 6 2.86 → 1.93 s with 4 (4-core Linux) |
| TLC's fingerprints of the states, which order a state's successors in the product, computed by the workers past 65536 states, in shared memory; then each expanded state's order of its steps, which the product took again for each node of the state | the liveness bench with one property 7.36 → 6.88 s at N = 7, 0.85 → 0.82 s at N = 6, with 4 workers; both properties at N = 6 1.91 → 1.83 s; with the orders, 7.03 → 6.81 s, 0.86 → 0.80 s and 1.91 → 1.75 s (4-core Linux) |
| Under a VIEW and a SYMMETRY, the least permutation of a state permutes a variable only when a comparison reaches it, and not by the identity; a function over atoms that a permutation maps to themselves keeps its keys, and one over other keys makes its sorted keys from the last one's with most of them; a function's pairs sort by insertion up to 32; the fingerprint of each state the search makes is kept by a hash of its variables, found again where another state makes it | Instructions on the Replication models, with `-jit`, before #2103 and after this (1 worker, valgrind; #2103's own share of Raft is 92.3G → 32.2G): Raft 92.3G → 14.4G, PullRaft 95.7G → 14.5G, PullRaftVariant2 135.4G → 18.5G, RaftFsync 161.3G → 22.0G, RaftWithReconfigJointConsensus (MaxReconfigs 1, MaxValuesPerTerm 0) 172.2G → 11.6G |
| `ENABLED A` and the step atom `<<A>>_v` of a fair call `P(self)`, alone or after state guards (`WF_vars(pc[self] # "ncs" /\ P(self))`), answered from the steps the search recorded: each action keeps the calls it was split out of, each state the actions that found a step to another state, and whether two found one target | dijkstra-mutex LSpec, -jit, one machine, not in CI: 1.24 → 0.52 s, 11.7 → 5.7 G instructions (the default engine the same) |
| A set of more than 32 elements built in order is taken as sorted after one comparison per element, not sorted | MisraReachability/MCReachabilityTestAllGraphs, -jit: 1.456 → 1.213 s |
| A set of function sets a check enumerates more than once (each comparison of sets, as in a UNION of them or a map to them) keeps its elements the first time, as a UNION or a filter does | MisraReachability/MCReachabilityTestAllGraphs, -jit: 1.27 → 1.07 s |
| A call of a constant operator the configuration replaces, or of the root module's made inside an instance, is kept by its arguments as any other; a lazy set it gives (a UNION of function sets) is kept in the permanent arena, with the elements it enumerates, and given as it is | MisraReachability/MCReachabilityTestAllGraphs, -jit: 1.03 → 0.69 s (the ASSUME's Seq <- LimitedSeq was made again at each of 252,624 calls) |
| A group of error models that a check has no counterexample for is found so with the steps of each state in the order the search found them, with no fingerprints of TLC's made for the states and no sort of any state's steps; a group where one is found is checked again in TLC's order, which picks the counterexample | dijkstra-mutex LSpec, -jit: 0.53 → 0.38 s, 5.15 → 4.33 G instructions |

## Tried and dropped

| idea | why not |
|---|---|
| A fast path for `K_DECL` in `eval` | no gain; unsafe for a constant whose `var_index` is 0 |
| Fingerprint table split into fingerprints and states | no gain |
| A wrapper evaluating leaves without the dispatch | slower |
| `-fno-stack-protector` | about 2%, not worth a build flag |
| `veq` comparing two atoms of one kind first, as `vcmp` does | 2% fewer instructions on MCPaxosSmall, but 1% slower with the profile-guided build |
| `eval` as a switch calling one noinline function per kind | 2%; the table above does better |
| A tuple's value array in the same allocation as the tuple | no measurable gain |
| Prefetching fingerprint slots, successors queued 8 deep | none, slightly slower: the out-of-order core already overlaps the miss |
| Interning strings and model values (counters made 5.8M model values) | no gain: arena allocation is a pointer bump, and the scratch arena is reset each state, so it stays in cache |
| `t \in [1..n -> R]` for a tuple `t` checking the domain by the interval's bounds, without enumerating it | 0.25% fewer instructions on Examples' MCBakery, whose TypeOK does it twice per state: the profile's samples there were the members' checks |
| `assignable` with a fast path, an inline front, or a switch | each made partition about 11% slower with the profile-guided build; the loop form stays |
| `ev_call` computing `+ - < <= > >=` of two integers inline, without the native call | none on the quick bench with the profile-guided build (counters 0.78 → 0.77, others equal): the natives are a few instructions already |
| The invariants of a state outside the model, kept by its fingerprint, as TLC checks them each time it finds one | Huang finds each such state once: no hit |
| A state-level value kept under a prime, so MCInnerSerial computes `opId` once for each candidate order, not for each `R` | the next state changes as successors are made, in many places, so a kept value would need the values it read checked (two more words in every binding, and its prints, which TLC repeats); `totalOpOrder` is lazy, so only `opId`, about 15%, is reached |

## Where the time goes now

Counters, one worker: about 60% evaluating (148 tree nodes per state at
about 7 ns each), 35% keeping states (fingerprint lookup 16%, encoding,
records), 6% decoding. Closure: a third in set membership of tuples. Two
workers reach 1.6x one; the parallel path costs about 20% more work (claims,
encoding twice, a second lookup when merging).

The next large step for evaluation is fewer, cheaper nodes: resolving names
to slots, and fusing common shapes (`f[x]` with `f` a variable and `x` a
bound name, comparisons of integers) at resolve time.

## Open: where TLC gains more from workers

Examples' models where Manyan is least ahead of TLC (4 workers each) are
ones with a large serial part, not a slow evaluator.

- **AllocatorImplementation** (TLC 3.44 s, Manyan 1.38 s; Manyan 1.32 s with
  one worker). Its property `SchedAllocator` is checked on the state
  graph after the search, in one process: about half the samples are in
  `scc_search`, evaluating `[Sched!Next]_vars` on each of 64414 edges
  and the fairness `ENABLED`s of `Sched!Liveness` on each state. TLC
  evaluates these as each worker expands a state (`LiveCheck.addNextState`).
  Kept for each edge, the atoms are now evaluated once an edge, not 32
  times (above), and the workers evaluate them before the check, each
  on the edges of its states: 0.75 → 0.52 s with 4 workers. Left in one
  process are the 115 fairness conditions on each state and edge: the
  check makes 570424 `ENABLED` evaluations, 468217 of them distinct, and
  315589 steps, all distinct, of the 2.0 million and 7.4 million there
  are. Evaluating all of them in the workers would be about four times
  the work, so it would take components checked in parallel, not a
  fill.
  `subst_index` (above) took 3.6% off the evaluation itself.
  Since 0.11.0 a property is checked by its possible error models (PEMs),
  searched lazily, one at a time; filling every atom of every step in the
  workers first doubled the time with 4 workers (0.48 → 0.96 s). Instead
  the workers each search error models of the product, filling the shared
  atom cache as they go, and the search goes on in order from what they
  found: 0.48 → 0.24 s with 4 workers, 0.46 → 0.21 s with 8.
  Each search still took the `<>[]` conditions of its error model on
  every edge itself, 60% of its evaluations, and 7 error models make two
  rounds on 4 workers. The workers now evaluate those first, by state:
  0.25 → 0.22 s with 4 workers, 0.22 → 0.20 s with 8. Not where the
  offers (below) took them already, nor for a group of one error model,
  nor of state atoms alone: forking costs more there (EWD840 0.006 → 0.009 s,
  the quick bench's liveness +53% with 8 workers).
- **ReadersWriters, MCLiveWriteThroughCache.** A product of more than 8
  error models first computes what each component offers them, on one
  process: 0.25 s of ReadersWriters' 0.29 s with 4 workers. The
  components are found first, by a search that evaluates nothing, and
  the workers evaluate the offers' conditions in them, by state:
  ReadersWriters 0.25 → 0.12 s, MCLiveWriteThroughCache 0.19 → 0.09 s
  with 4 workers. Only above 100000 evaluations: below, the fork costs
  more (ElevatorLivenessMedium +26%, LiveHourClock +43%).
- **The quick bench's liveness.** 0.17 s with one worker and 0.16 with
  eight: 0.14 s was `Served`, five groups of one error model each, a
  tableau each, checked in turn by one process. The workers now check the
  groups, each in one worker, and the search checks again in order those
  violated or not known: 0.168 → 0.097 s with 8 workers, SimpleAllocator
  0.122 → 0.026, MCAlternatingBit 0.046 → 0.012. Not for two groups,
  which lose the workers' search inside each (TestGraphs +32%, EWD840
  +66%); nor more workers forked than a level has batches, a fork costing
  each (CoffeeCan100Beans +41% with 8 workers, now +9%). Left: groups that
  share their atoms evaluate them in each worker, where in turn the first
  fills them for the rest (CoffeeCan100Beans +9%, MCLiveInternalMemory +8%
  with 4 workers, a few milliseconds); the first group checked first, by
  the search, made those faster and MCAlternatingBit +94%, DijkstraMutex
  +60%.
