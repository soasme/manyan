# sem7-c (fcn-order): stopped, no proofs.out line moved

Lean 4.34.0 toolchain set up and `lake build Manyanlib.Ref.Audit manyan-sem` started; no source change made.

## The unit's premise does not hold

The reorder already exists. `moduleOf?`/`fragmentWhy` (lean/Manyanlib/Ref/Spec/Decide.lean) put the definitions in
`topo` order (a definition after those it mentions, operators that apply each other kept together)
and `reorder` them; `modOk?` is checked on that order. A "check in dependency order" change would move nothing:

* MutualFcn: `fact1[n] == fact[n]` and `fact[n] == IF n = 0 THEN 1 ELSE n * fact1[n-1]` are a
  real cycle fact1 <-> fact, not a mis-ordering. `topo` cannot place them; `spanOk?` (the `later` message
  "fact1, which mentions fact defined after it") accepts a cycle only through operators with
  parameters that `cyclic?`, and these are functions (no parameters).
* fib: not an order problem either. `defOk?` has no case for it: `natRecOk?` demands the exact shape
  `f[x \in Nat] == IF x = 0 THEN a ELSE b` with `f` applied in `b` only at `x - 1` (`NatRecOk`,
  `PredOnly`, Fragment.lean:606, Local.lean:110). `IF n < 2 ... fib[n-1] + fib[n-2]` is outside it.

## Missing lemmas (exact)

Both need a new fragment case, i.e. a generalisation of `natRec_fix`/`natRec_rep`/`den_pred`
(Fragment.lean ~2985-3100, LazyRep.lean:472,556) plus a `defOk?` case and a `ModOk` disjunct
(Module.lean:601, :763). No trusted file is touched.

1. fib (strong recursion), file Fragment.lean beside `natRec_fix`. For `c ≥ 1`:
   `f[x \in Nat] == IF x < c THEN a ELSE b`, `f` not in `a`, in `b` only as `f[x - j]`, `1 ≤ j ≤ c`:
   ```
   theorem natRecK_fix (c : Nat) (A : U → U) (B : (U → U) → U → U)
       (hB : ∀ F₀ F₁ u, (∀ j, 1 ≤ j → j ≤ c → ∀ v, u = v + j → F₀ v = F₁ v) → B F₀ u = B F₁ u) :
       ∃! F : Nat → U, ∀ n, F n = if n < c then A n else B (fun m => F m) n   -- over M.numeral
   ```
   with `PredOnly` generalised to `PredOnlyK f x c k e` (calls `app f (x - j)`, `j ∈ [1,c]`, only
   where the guard is false), its `den_pred` congruence, and `natRecK_rep` as `natRec_rep`.
   The guard `x < c` is what makes `x - j ≥ 0` in the ELSE branch: the lemma needs `Nat` subtraction
   facts the current `x = 0` shape gets for free.
2. MutualFcn (mutual recursion), same file: a group `f_1..f_m`, each `f_i[x \in Nat] == body_i`, where
   `body_i` applies `f_j` at `x` only for `j < i` and at `x - 1` for any `j`, the `x - 1` calls only in the ELSE
   of an `IF x = 0`. The fixpoint: `∃! F : List (Nat → U)` satisfying all `m` equations (induction
   on `(n, i)` lexicographically), a `NatMutOk` structure in Fragment.lean, `natMutOk?` in Decide.lean,
   and the group in `ModOk` (the `spanOk?` span for functions).

Each is thousands of lines of proof against the Choice-based `Fcn` model; not a 2-hour task here.

## Next run

Do 1 first (it also covers row 19's fib probe; `NatRecOk` is the c = 1 case, so
`natRec_rep` should become a corollary, which tests the generalisation against the existing proofs).
Then 2. Only then regenerate `tests/ref/proofs.out` lines (MutualFcn P:1039). Not run here: `lake build` finished
only partly, `make test-sem`, `leanchecker`, mutants, TLC jar.
