# sem7-e: op-arg-recursive (rows 44, 45) — stopped, one lemma missing

Targets (not moved): tests/ref/proofs.out `LetRecursive` assumption 4 (`Op(v)` is not of the fragment),
and the module form `Ap(Op(_), v) == Op(v)`, `RECURSIVE g(_)`, `ASSUME Ap(g, 3) = 8`.

## Done (WIP.diff, applied to lean/Manyanlib/Ref/Spec/{Fragment,Decide}.lean; `git apply WIP.diff`)
- `OpArgOk` / `opArgOk?` no longer refuse a recursive operator's name (`θ.recs g = false` dropped); Kinds doc updated.
- `OpMeans` loses its name argument. Its recursive disjunct reads `∃ y, θ.recs y = true ∧ cyclic? Δ y = true`
  (the parameter `p` bound to `g` is not itself recursive) and `G a.1 a.2 = H (i, a)` only for `Fits ks a.1`
  (the composed `G` of `arg_name_op` is `G' ∘ (map exp ∘ map toExp)`, equal to `G'` on expressions only).
- `EnvRep.zipCall`, name case: keeps `hG'` whole; the right disjunct gives `.inr` for the parameter.
- `EnvRep.callBound`: same `∃ y` and the `Fits` side goal (`fits_denArgs`).
- `DefsRep → OpBound` in `EnvRep.lookup` adapted.
With this, Fragment.lean builds except two sites (below). Decide.lean, Correct.lean, Complete.lean untouched
(they discard the recursion facts).

## Missing lemma (the only error left: Fragment.lean `const_den`, `Unknown identifier hc`, two sites,
`Model.const_den` `.call` case and its twin ~l.2664)
`const_den` shows a call of constant level has one value at every moment. For a recursive `o` it used
`cyclic? Δ o` to make `Ctx.constLevel` false (`Sem.lean:951`, `!cyclic? c.w.defs o`). For the parameter `p`
bound to recursive `g`'s closure, `cyclic? defs p` is false, so `constLevel (.op p args)` reduces to
`constLevel n (ps.zip .. ++ []) d` of `g`'s body `d` — and nothing says that is false. Needed, in Spec/Fragment.lean
(or Ref/Const.lean) before `const_den`:

    theorem constLevel_body_cyclic {c : Ctx} {y ps d n ρ}
        (hy : c.w.defs.lookup y = some (.op ps d [])) (hc : cyclic? c.w.defs y = true) :
        c.constLevel n ρ d = false

(false for every environment ρ, which makes `p`'s call false). Obstacles: `cyclic?` is `reaches` (a 32-step
BFS over `namesIn`, over `w.defs` only), `constLevel` is fuel-bounded and looks names up in the local `ρ`
first, so a parameter named like a def shadows it; the proof needs `constLevel true → every name in the body
resolves to a non-cyclic def` by induction on the fuel and on the `reaches` depth, with a no-shadowing side
condition (`ps ∩ defs names = ∅`, which `DefsRep` may already give via `x ∉ OD`).
Alternative: make `Ctx.constLevel` (Sem.lean, not a trusted file) refuse a call whose body names a cyclic
operator (`!(namesIn d).any (cyclic? c.w.defs)`); then `const_den` is direct, but every `Const.lean` /
`tie_const` proof and the fuzzers must be re-run (no answer may become unknown).

## Next run
1. `git apply WIP.diff`, `lake build Manyanlib.Ref.Spec.Fragment` (1 min): the two `hc` errors.
2. Prove the lemma (or the Sem.lean variant) above; then `lake build Manyanlib.Ref.Audit manyan-sem` (7 min cold).
3. Check `manyan-sem proof LetRecursive.tla LetRecursive.cfg` assumption 4 says "proved"; update proofs.out only then;
   add the module form (`Ap(g, 3) = 8`) to tests/ref with its golden in the same commit.
Not run here: TLC jar, `make test-sem` end to end, mutants (nothing was committed to lean/).
