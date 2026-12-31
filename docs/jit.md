# -jit

`manyan -jit` compiles a check as it runs and checks with the compiled
code. Its report is the same as without it: every state count, verdict,
trace, exit code and printed value. It is opt-in, and pre-1.0: what it
compiles, and how, changes from release to release. `-comp`, its old
name, is the same and will go.

## What it does now

- Where every variable has a fixed layout ([layout.md](layout.md)), the
  search keeps packed states and runs the lowered actions and invariants on
  their words, as `MANYAN_LAYOUT=lower` does. A state or action the
  lowered code cannot take is the engine's, which reports what it reports
  without `-jit`. Each action lowers, or none does: a model of which one
  does not runs as the engine with the JIT below.
- The lowered actions are written as C, which cc builds in the background
  once the check has run 0.2 s (a short check builds nothing); each action
  runs as its code once it is loaded, and before that as its tree. A part
  the code does not write itself is the tree's, by a call back.
- What does not lower is the JIT's: once the check has run about twice as
  long as compiling would take, it compiles the checks, guards and actions
  of the engine's trees, the check going on meanwhile, in the workers too.
- One worker only for the packed search; with `-workers`, `-simulate`,
  `-coordinator`, `-partitions` or a temporal property (whose check would
  unpack each state again) the packed search is off, and the JIT runs alone.

manyan-comp.c builds the generated C with the system's C compiler (`cc`, or
`MANYAN_JIT_CC`) and loads it; manyan-comp.h is its interface. Without a
compiler, or where Manyan cannot fork (Windows without Cygwin,
WebAssembly), it warns and checks as without it.

## Testing

`make test-jit` runs the conformance suite with `-jit`, which must report
what the suite expects without it: with `MANYAN_JIT_AFTER=0`, the JIT's
code built at once, and again with `MANYAN_COMP_WAIT=1` as well, the
lowered code built at the first state and waited for, so that a short test
runs it. `tests/lowered.py` fails a test that says its actions lower if
one is given up. `MANYAN_LAYOUT=compare` with `-jit` checks each lowered action's successors against the engine's. Goal and progress:
[#1645](https://github.com/soasme/manyan/issues/1645).

## The whole step as code

Done so far ([specs/jit-step](../specs/jit-step)): once the code is loaded,
a successor's constraints and invariants run as one function (`chk_step`,
over its words, no array made at run time), and its fingerprint as one
(`fp_step`), where each variable is an atom or a function of atoms (the
other layouts' hashes are still the checker's). A batch of successors takes
one jump point, not one for each check, and one found before costs no jump
point. Measured on MCBakery, PaxosCommit and cf1s_folklore, this is no
faster: PaxosCommit's variables are subsets and nested functions, which
`fp_step` leaves to the checker, and MCBakery's step is a small part of its
run. What is left is below.

## Next: the rest of the step as code

Today the code is the action alone: each successor's words go back to
`ly_expand`, which fingerprints them (`ly_fp`, walking each layout),
looks them up (`fp_find`), checks the lowered invariants and constraints
by walking their trees (`ly_checks`), and adds them (`ly_add`). That part
costs about what the action does, so a model gains little unless its
actions are heavy (PaxosCommit: 13 s to 7 s; most others about even).

The step to come writes all of it per model, in order:

1. **Invariants and constraints as code**, as the actions are: one
   function each over the successor's words.
2. **The fingerprint as code**: per variable, its layout's hash unrolled
   with the tables it reads (`eh`, `ph`, `kh`) given to the code, and the
   variables the action leaves alone hashed once per state. It must equal
   `fingerprint` of the values, as `ly_fp` does, so that a state packed
   and the same state boxed are one state.
3. **The successor's end as code**: each action's successor, once
   written, is fingerprinted, checked and handed on in the same function.

The interface between the code and the checker is one call for a
successor, `found(words, fp)`, whose answer says it was seen, new, or
the engine's (not packed, outside the constraints, or a step the engine
must take), and one for what the code cannot do. The code never touches
the seen-set or the queue, so a worker of the parallel search
([specs/comp-parallel](../specs/comp-parallel)) runs the same code with
its own `found`, which claims the state in the shared table.

The generated C is safe-c checkable from this step on: the state's words
and the tables come in one struct of counted arrays, and `make test-jit`
runs safecc on the code made for PaxosCommit and a few arena models.
