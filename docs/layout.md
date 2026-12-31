# Fixed layouts

A design for checking a spec on fixed-size, packed states instead of
boxed values, behind an opt-in option until it has earned the default.
The rule it may not break: a check with it prints what a check without it
prints, states, traces and all.

## Why

On the leaderboard the checkers far ahead of Manyan (WarpSpec 0.8 s on
PaxosCommit to Manyan's 12 s) all do the same thing: they infer a
fixed-width layout for each variable and compile the actions to code on
it. Manyan's own profile of PaxosCommit says where that would pay:
`vcmp` alone takes 12.6% of the samples, and with `fast_in`, `set_member`,
`encode` and `elem_hash` about 35% goes to comparing, hashing and
encoding boxed values. `msgs \in SUBSET Message` compares every message
with the universe; `\E m \in msgs` walks boxed records; `msgs \cup {m}`
copies a sorted array. On a bitset over `Message` those are a bit test,
a loop over set bits and a bit set. `-jit` does not get there: its code
still calls into the boxed values.

## Types and ranks

A layout gives each variable a finite type, inferred from the invariant's
conjuncts of the form `x \in S` (TypeOK) where `S` is a finite set Manyan
can enumerate, and from Init where the invariant says nothing:

- an atom: one of a finite set of values (`{"working", "prepared"}`,
  `Ballot \cup {-1}`, model values);
- a function with a finite domain to a type: one slot per domain element,
  in domain order;
- a record with fixed fields, each of a type;
- a set of elements of a type, as a subset of it: a bitset.

Every type `T` has its universe enumerated once, sorted in Manyan's value
order, and a value of `T` is its rank in it. Because ranks follow the
value order, the bits of a subset taken from low to high are its elements
in the order the boxed set holds them, so `\E`, `CHOOSE` and every other
walk over a set visit elements in the order they do now. That is what
keeps successor order, and with it state numbering and traces, the same.
A union of record sets (`Message`) is one type, its universe their union.
A type whose universe would pass a bound (2^16 elements for an atom; a
bitset's words for a subset) has no layout.

## The packed search

A check runs on layouts only when every variable has one, every action of
Next and every invariant lowers to code on them, and the check needs
nothing the packed search does not do (temporal properties, VIEW,
constraints, simulation, `-dump`, which writes each successor as it was
made, and `-workers` stay with the engine at first).
Otherwise the check runs as now. Under `SYMMETRY` a state's fingerprint is
the least of its permutations', each hashed from the words by tables of
the permuted values (`specs/comp-symmetry`), as the engine's of the values. There is no mixed mode: half
packed, half boxed would pay to convert at every boundary.

The search is the engine's breadth-first search with the state a
fixed-size array of words: the store keeps the words, the fingerprint
hashes them, the actions read and write them. A trace's states are
unpacked to boxed values to print, so they print as now.

The lowering is from the fast tier's trees, the same ones `-jit` compiles,
to C on ranks, compiled with `cc` and loaded as `-jit` loads its code.
An expression lowers when its type is known and its operator has a packed
form: `=` and `#` on ranks, `\in` and `\cup {e}` on bitsets, `f[x]` and
`EXCEPT` on slots, record construction as a table from field ranks to the
record's rank, `\E`/`\A` over a set's bits or a domain's slots, `IF`,
`LET`, the Boolean connectives, and integers in a known range. Anything
else, in any action or invariant, and the check is not packed.

## Correctness

- **Exact representation.** Packing is a bijection on a type's universe:
  each value of the universe has one rank, each rank unpacks to its value.
  A value that falls outside its type's universe (a state that breaks
  TypeOK, an integer past its range) has no rank: it is stored as the
  engine encodes it, and a state holding one is expanded by the engine,
  which reports what it reports as TLC does; a lowered action that would
  write one gives that successor to the engine. Nothing is truncated or
  wrapped, and the fingerprint is the values', packed or not.
- **Same order.** Ranks follow value order, and the lowered code walks
  sets and domains as the engine does, so successors come in the same
  order.
- **Checked against the engine.** A debug mode expands each state both
  ways and compares the successors, unpacked, one for one. The gates run
  with layouts forced on: tests/spec, the tlaplus/Examples diff, `make
  fuzz-model`, and a FuzzTLA leg against TLC.

## Reach

`MANYAN_LAYOUT=print` prints each variable's layout from the invariants
and stops. Of the 161 tlaplus/Examples models the leaderboard runs, 62
have one for every variable (PaxosCommit's is 178 bits: `msgs` a subset
of 144 messages, `rmState` two 2-bit slots, `aState` six 5-bit records;
MCBoulanger, cf1s, MCPaxosSmall and MCKVSSafetySmall are among them), 49
for some, 39 for none, and 11 gave no report in 20 s. The variables
without one mostly have no conjunct `x \in S` in an invariant the
configuration names (160: no TypeOK, PlusCal's `pc`, TypeOK written with
`\A`); then an infinite set (20) and a set that is not a constant (16).

Since a value outside its layout is the engine's, a layout need not be
proved: one read off the values of the first states the engine expands
is as safe, a wrong guess costing the states it sends to the engine and
never a wrong answer. That reaches the variables TypeOK leaves out, as long as
their values keep a fixed shape (not a sequence that grows).

## Representations

A value is more than its TLA⁺ meaning: the store keeps how it is written
(encode's tags: an interval or a set, a tuple, a function of an interval,
another function, a record; a record's field order; an empty interval's
bounds), and TLC's errors and Manyan's output follow it. So a layout packs
the tag with the value (two bits a function, one a set), learns a
function's keys and an empty interval's bounds from the first value it
packs, and refuses a value written otherwise. `MANYAN_LAYOUT=check` packs
every state the search stores, unpacks it, and compares the bytes with
encode's: on the 64 of the 69 fully laid-out models that finish in 120 s
and 1500 MB, 17,574,959 states and 251 variables, none refused and none
unpacked wrong. MCBoulanger needed both the tags (its `unchecked` holds
tuples and functions of `1..3`) and the empty interval (`1..0`).

## Lowering

A lowered action works on a state's packed words and writes its
successors' words, with their fingerprints, without making a boxed value.

- **Values.** A Boolean; an integer, with TLC's overflow checks; an id, a
  value of the one finite universe of every atom's values and every
  constant set an action binds over, each interned once, so that equality
  is `==`, an atom's rank and a record's field are table lookups, and a
  record built from ids is a table lookup too; a packed variable's slots,
  read in place.
- **Fingerprints.** fingerprint's hash is a sum over a set's elements and a
  function's pairs, the same whatever a value's representation, so tables
  of each rank's and each key's hash give a packed state's fingerprint;
  `MANYAN_LAYOUT=check` compares it with the engine's for every state.
- **Order.** It enumerates `\E`, disjunctions and `x' \in S` in the order
  the engine does, so successors come in the same order.
- **All or nothing.** An action lowers only if all of it does. For a state,
  its successors are kept until it ends: if any step could go wrong (a key
  outside a domain, a value with no rank), they are dropped, and the
  engine expands that state's action, reporting what it reports now.
- **Checks.** A conjunct `x \in S` a layout was taken from holds for every
  state that packs. Other invariants, constraints and action properties
  are lowered as actions are, or evaluated on the unpacked state.

## The lowering as built

`MANYAN_LAYOUT=lower` runs it; `MANYAN_LAYOUT=compare` runs each lowered
action and then the engine's generation of it from the same state, and
compares their successors, in order, as encode writes them, and their
fingerprints (a difference is printed); `MANYAN_LAYOUT_STATS` reports, for
each action, whether it lowered, where it did not, and how often a state
gave it back.

- **Statements** follow gen_untracked's cases: conjunctions continue, a
  disjunction and `\E` branch in the engine's order (for_bindings varies
  the first name fastest), `x' = e` assigns an unassigned `x`, and once
  every variable is assigned the rest are formulas, as gen_cont has them.
  LET binds its definitions as let_env does, each call lowered in their
  scope. `\A` over one name takes its bindings as
  gen does, the first, then the others from the last, each a continuation
  its body generates again (gn_forall: a body with `\E` continues once for
  each witness, as TLC counts them); as a formula once all is assigned, in
  for_bindings order. Anything else, and any case the
  engine handles otherwise (`x' \in S`, an assigned `x' = e`, CASE,
  instances), keeps the action the engine's.
- **Expressions** are typed Boolean, integer, id or place. An expression
  that reads no state is the engine's own `eval` over its inputs' ids,
  cached by them; one that computes each argument (a record, a tuple, a
  set, an application, a native operator without effects) is the same over
  its arguments lowered. Any other that reads the state (a filter, `[x \in
  S |-> e]`) is `eval` over the variables it reads, whole, as a state of
  their own, the engine's caches of the state (memo_epoch, fast_stamp)
  moved on before and after; a lazy value it gives is refused, as it would
  be computed later in a state that is gone. So every value an action
  makes is made as the engine makes it, in its representation. `e'`
  lowers `e` on the successor's variables; a parameter bound outside it is
  its argument, primed. `%`, `\div`, `<=>` and `[A]_v`, `<<A>>_v` of
  variables lower too.
- **Places.** `f[k]` of a constant key, and a record's field, are an
  offset from the variable's words, found as it lowers; `f[i]` of a bound
  name finds the slot by the name's class. An integer written to an atom
  of consecutive integers is its rank; a value of a word or less is packed
  once and kept by id; `@ \cup {...}` sets bits in place.
- **First guards.** An action whose first conjunct tests a slot of the
  state at a fixed place by its rank is skipped, before anything else, on
  a state whose rank it is known to fail.
- **Writing.** An atom's rank is packed only if the id's encoding is the
  rank's; any other value packs as ly_pack packs it. `[x EXCEPT ...]` and
  `x \cup {...}` change the copied words in place.
- **Unpacking.** A packed value is unpacked once for its bytes and kept,
  as an interned one is: the search's until ids_arena is let go, liveness's
  until its decoded states are. A variable whose values are seldom found
  again (under one in five, past 1024) is unpacked each time instead.
- **Packing** takes only values of the set a layout came from: a
  function's keys must be that set's domain, in its order, a tuple's
  `1..n`. So the conjunct `x \in S` a layout was taken from lowers to
  TRUE.
- **Checks.** Constraints, then invariants, lower as expressions do, a
  definition without parameters shared and computed once a state, as
  fr_kept does. An `=` or `\in` of an atom slot and a constant is decided
  by the slot's rank, each rank's answer kept once found. `=` of values of
  other kinds is veq's, kept by the pair.
- **Emitting**, as next_emit does. Action properties hold of each step,
  on the state's words and the successor's, or the successor is the
  engine's. A successor whose fingerprint is known is only counted, with
  its edge for temporal properties. A new one whose constraints and invariants hold on its
  words is added as its words. One a constraint is false of is outside the
  model: counted, its invariants checked the first time it is found (kept
  by fingerprint and a hash of its words). Any other is unpacked and given
  to next_emit. `MANYAN_LAYOUT_STATS` counts each kind.
- **Filters.** `\E m \in S : P(m) /\ ...` over a subset, P reading only m,
  remembers for each element of S's universe whether P holds, and skips
  those where it does not: the engine finds P false there and goes on.
  `{m \in S : P(m)}` over a subset is a subset of the same universe, in
  words of its own, which a quantifier, `\in` or a read take as they take
  a variable's.
- **Images, CHOOSE, emptiness.** `{f(m) : m \in S}` over a subset, f an
  atom of m alone, is a subset of f's values over S's universe, computed
  once as it lowers: a table from each element's rank to its value's,
  -1 where f fails (an element without the field: the engine's, to
  report, if S holds it). `CHOOSE m \in S : P` takes the first of S in
  its order that P holds of (none: the engine's error), and `S = {}` of
  a subset reads its bits.
- **\A over a body that assigns nothing.** It continues as many times as
  its body's `\E`s hold, each time with the same successors, which the
  states generated count as TLC's do: the lowering counts the ways, in
  the generator's order, and continues that many times, the code the
  rest of the action (the counting is the checker's, through `count`).
- **Whole definitions by shape.** An operator whose definition is exactly
  the standard Maximum or Minimum of a set (PaxosCommit's: a fold of `>=`,
  `>`, `<=` or `<` over `T \ {n}` from an integer constant c, in a LET's
  recursive function over `SUBSET S`) is one loop over the members of S,
  a subset's words or a set's ids, started at c: c is one of the numbers
  compared. A member that is no integer is the engine's, to report.
  Any other definition is lowered as below
  ([specs/jit-shape](../specs/jit-shape/JitShape.tla)).
- **The engine's parts.** What does not lower is the engine's, with what
  it reads lowered as its inputs: a bound name, a variable read whole, a
  LET's definition without parameters; a call whose body does not lower
  is the engine's body over its arguments lowered, as values (a recursive
  function over the image of a set), else the engine's call.

## Plan

1. **Infer layouts**, and print them with a diagnostic option; count how
   many tlaplus/Examples models get a layout for every variable. This says
   how far the packed search would reach before any of it is built.
2. **Pack states** with the inferred layouts, and check that packing and
   unpacking every reached state gives it back (the debug mode's first
   half).
3. **Lower actions and invariants** for PaxosCommit's operators, and run
   the packed search with the debug comparison on.
4. **Measure**, then widen the operators to the next models the leaderboard
   is slowest on (MCBoulanger, SlushMedium, KVS), and lift the first
   limits (workers, constraints) in the order they cost models.

## Where it stands (0.28.0)

`MANYAN_LAYOUT=lower` checks with one worker, not simulating; it is off by
default. Every staged Examples model it finishes reports what the engine
reports, and `compare` finds no successor that differs. Measured in G
cycles, lower against the engine (`/usr/bin/time -l`, no PGO):
PaxosCommit 38 against 40; MCBakery 5.4 against 4.6; MCBoulanger 90
against 82; MCKVSSafetySmall 69 against 53; cf1s_folklore's search 16.5
against 11.

Left to address, in the order they cost:

1. **Interpretation.** What remains is walking many small Ln nodes: the
   switch in ly_id and ly_b, places found again, continuations. Compiling
   each lowered action and check (by node shape, or as C as `-jit` does)
   is the next step; the cheap ones are taken.
2. **Liveness after a lowered search.** cf1s_folklore's temporal checks
   take about 30G instructions more than the engine's, with the same edges
   and decodes; fp_encoded unpacks a packed state each time it is printed
   or hashed for TLC.
3. **Initial states.** An Init of `x \in S` for each variable and a filter
   after them is counted through packed words under `-jit`
   ([specs/init-enum](../specs/init-enum/InitEnum.tla)): each variable's
   values are listed once, in the order the engine's generator gives them,
   and the filter and the invariants run as lowered code on the words, so no
   candidate is built as values (MCBakery's 655200 states, 27.3 G
   instructions to 9.0 G). Once the unit's code is loaded, `init_enum`
   counts the candidates left: it runs the filters and the invariants on
   the tables' words, folds each passing state's fingerprint from the
   tables' hashes, and hands back its indexes; an Init of 2^20 candidates
   or more waits for the build before the first (cc costs less CPU than
   the trees' count; MCBakery 1.8 s to 1.5 s with cc). Fewer than 65536
   candidates are the engine's.
   At a filter that cannot say, or a state that violates an invariant, none
   is kept and the engine computes Init. Other Inits (a filter between the
   generators, a set that is not constant, constraints, SYMMETRY) are the
   engine's, packed variable by variable with a jump point each.
4. **Reach.** Workers, simulation, and a check's second run in one process
   untested (layout_reset is checked by a driver, not by a test); PGO is
   trained on the engine alone, so the layout code is built cold.
5. **Models not compared to the end**: CoffeeCan3000Beans,
   MCKVSSafetyMedium, ElevatorSafetyLarge and Medium, PConProof run past
   120 s in lower mode.

## What tiger-tla shows (2026-12)

tiger-tla (Zig) checks PaxosCommit in 1.0 s to Manyan's 14.5 s in
tlaplus-arena (one worker, same state counts); TLCSailfish1 1.2 s to 11.1,
MCPaxosSmall 2.0 to 18.9, cf1s_folklore 2.3 to 18.9. Over all 157 models
the geometric mean is 1.12x: the gap is a dozen evaluation-heavy models.
What it does, and what Manyan would take from it:

1. **Native code on packed states**, the step above: it infers each
   variable's finite domain (TypeOK, Init, `v' = e`), lowers actions to
   bit operations, and emits x86-64. A value outside a domain, any TLC
   error, any violation or deadlock discards the run and starts again on
   its general engine, so the fast tier answers only what it is sure of.
   Manyan's tier has the same rule; what it lacks is the compilation.
2. **Reach.** MCPaxosSmall, MCLamportMutex, MCbtree and TLCSailfish1 get
   no layout here: tiger's general tier is a bytecode VM with a JIT
   (packed 64-bit instructions, specialised ops such as `eq_cur_nxt_var`),
   on by default, for what does not pack.
3. **Memos across states**, keyed by the values of the variables a pure
   definition reads. Tiger takes a hit on a 128-bit hash alone; Manyan
   would compare the key exactly.
4. **Quantified invariants re-checked by element**: of `\A i \in S : P(i)`
   only the `i` whose state parts changed (MCBoulanger's IInv costs 29% of
   its run; `check_same` skips only whole conjuncts).

Not to take: tiger orders conjuncts cheapest first, which turns a TLC
error into FALSE or the reverse; and its memo hits trust a hash.

Measured so far: `\A` with a generating body lowers (Decide), and a whole
variable is read once a state: PaxosCommit 17 of 19 actions, lower 37.6G
cycles to the engine's 42.4 (plain -O2). Phase2a's filter given to the
engine as eval cost 60G: a filter over a subset needs its own packed form
(a bitset of the same universe) before it pays. With that form all 19
lower (2026-12-29), at the same time as 17: Phase2a's set read as an id
for `Maximum`, and the fingerprint, are now its cost.

With `Maximum` one loop ([specs/jit-shape](../specs/jit-shape/JitShape.tla),
2026-12-31; callgrind, `-jit -workers 1`, the code built at once), PaxosCommit
takes 81.2 G instructions and then 81.4 G: Phase2a calls `Maximum` too seldom
for it to show. What costs is the trees' walk (`ly_id`, 13%), the count of
`\A`'s witnesses (`ly_count`, `ly_slots_sum`, `ly_bits_sum`, 13%) and the
engine's `eval` of what does not lower (`ly_eval_keyed`, 6%). A model that
calls `Maximum` of a set of 13 numbers in each step goes from 8.7 G to 0.8 G.
