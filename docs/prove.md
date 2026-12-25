# manyan-sem prove

`manyan-sem prove M.tla` writes a Lean file that states the theorems of a
TLA⁺ module and proves what it can of them. It is experimental: what it
reads, the Lean it writes and the names in it may change in any release.

## A first proof

Save this as `P.tla`:

```tla
---- MODULE P ----
EXTENDS Naturals
THEOREM T == \A n \in Nat : n + 0 = n
  OBVIOUS
====
```

`manyan-sem` comes with each
[release](https://github.com/soasme/manyan/releases) for Linux (x86-64) and
macOS (arm64):

```sh
manyan-sem prove P.tla > P.lean
```

The file is checked by Lean, in a project that requires
[Manyanlib](manyanlib.md) at the release's tag. In an empty folder, save this
as `lakefile.toml`:

```toml
name = "try"

[[require]]
name = "manyanlib"
git = "https://github.com/soasme/manyan"
rev = "v0.36.0"
```

Copy that tag's `lean-toolchain` beside it, then build what `P.lean` imports
and check it:

```sh
lake build Manyanlib.Ref.Spec.ProveFlat Manyanlib.Ref.Spec.Induction \
  Manyanlib.Ref.Spec.Tla Manyanlib.Ref.Spec.Liveness
lake env lean P.lean
```

Lean prints nothing when every goal of `P.lean` is proved.

## What it writes

A goal for each step of each `THEOREM`, in every model of TLAPS's axioms. A
step it cannot prove is left `sorry`, which Lean reports as a warning. A
theorem with no step left open is proved of the module as written.

## What it reads

The proof language's steps, `BY`, `DEF`, `OBVIOUS`, `OMITTED`, `USE`, `HIDE`
and `QED`, among others. A temporal claim is stated only in some forms. The
full list, and what it does not read yet, is in
[lean/README.md](../lean/README.md#a-modules-own-theorems-manyan-sem-prove).

## TLAPS-Bench

[`bench/tlapsbench`](../bench/tlapsbench/tlapsbench.py) runs `manyan-sem prove`
over the modules of TLAPS-Bench and counts, per module, the theorems proved
whole: those whose proof rests on no axiom beyond Lean's trusted ones.
