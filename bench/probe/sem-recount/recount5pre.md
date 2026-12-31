# recount-5-pre: STOPPED at the Lean conflict (no counts taken)

Brief: integrate lean-fast + #2045 (e1b7c6a69) + #2035 (737b800d2) + #2051 (d927a919b) + #2046 (d69350d1c), in that order, then rerun the recount-4 probes.

## Result
- lean-fast (origin, 272 commits ahead of main) + #2045: clean.
- + #2035 (737b800d2): clean (ancestor of the live #2035 head a1d49a3b; I used the pinned sha).
- + #2051 (d927a919b): **Lean conflict**. Per the brief I stopped here. #2046 was not merged, nothing was built, and no probe was run. So there are no per-row, claims or proofs.out numbers in this report.

## Conflicting Lean files (#2051 merge)
Hunks per file: Complete 2, Correct 2, Decide 2, Fragment 3, LazyRep 4 (all under lean/Manyanlib/Ref/Spec/). Also conflicting, but not Lean: tests/ref/exprs, exprs.out, exprs.proofs.out (1 hunk each). The brief only tells me to resolve proofs.out and ref_mutants.py.

## Where the conflict comes from
`git merge-tree` of #2051 against each base:
- lean-fast alone: conflicts in Complete, Correct, Decide, Fragment, LazyRep. #2051's merge base is 55030d1da, which is already in lean-fast. So #2051 is stale against current lean-fast by itself, and #2045 is not the cause.
- lean-fast+#2045 gives the same 5 files.
- #2035 (737b800d2) alone: Complete, Correct, Decide, Fragment conflict. #2035 touches the same files, but the lean-fast conflict exists without it.

## What unblocks the recount
#2051 (EXCEPT of a tuple, record or function of set expressions) needs a rebase or merge of lean-fast into its branch, with the 5 Spec files resolved by its author. I did not resolve them by hand: the brief says to report any Lean conflict and stop. Once that is done, rerun recount-5-pre on the new head (probes are unchanged from recount-4).

## Environment note
The cloud container had no Lean. I installed v4.34.0 from the GitHub release tarball (release.lean-lang.org is blocked for elan). It is built nowhere yet, because no integration tree reached a state worth building.
