# warpspec: search tlasm_modules/ for EXTENDS modules

tlasm is the package manager for TLA+ modules in [Manyan](https://github.com/soasme/manyan). `manyan -add URL` installs a package such as CommunityModules into a `tlasm_modules/` directory beside the spec, and records it in `tlasm.json` and `tlasm.lock`. If warpspec looked in that directory, a user could run it directly on a project with installed packages, without Manyan. That is level 1 of [docs/tlasm-for-checkers.md](https://github.com/soasme/manyan/blob/main/docs/tlasm-for-checkers.md), and it is the only level I am asking about.

## How warpspec finds modules today

It takes `--lib DIR`, repeatable ([`src/main.rs:267-269`](https://github.com/praveenperera/warpspec/blob/67b6b00dcc2d50fd059a29d8ca277471787706e9/src/main.rs#L267-L269)). `Spec::find_unit` ([`crates/syntax/src/sema/load.rs:448-490`](https://github.com/praveenperera/warpspec/blob/67b6b00dcc2d50fd059a29d8ca277471787706e9/crates/syntax/src/sema/load.rs#L448-L490)) tries each directory of the spec's search list in order, then the in-memory library modules, then the standard modules built into the crate, then a module found in the root file's own text. For `check`, the list is the spec's directory, then the `--lib` directories, then the bundled directory ([`src/generator.rs:1341-1343`](https://github.com/praveenperera/warpspec/blob/67b6b00dcc2d50fd059a29d8ca277471787706e9/src/generator.rs#L1341-L1343)).

This is from the source at 0.4.0, commit 67b6b00dc, which is the build Manyan's registry serves.

## The change

Search `tlasm_modules/` of the spec's project. That is the directory at or above the spec's that holds a `tlasm.json`. It goes after a module beside the spec and after any library directory the user gives, and before the standard modules. The checker only looks for the file `tlasm.json` to find the project root. It does not read it, and it runs no `git`, because the files in `tlasm_modules/` are already fetched.

In `crates/syntax/src/sema/load.rs`, add the `tlasm_modules/` directory of the spec's project to the directory list where it is built ([`crates/syntax/src/sema/load.rs:205-212`](https://github.com/praveenperera/warpspec/blob/67b6b00dcc2d50fd059a29d8ca277471787706e9/crates/syntax/src/sema/load.rs#L205-L212), [`crates/syntax/src/sema/load.rs:152`](https://github.com/praveenperera/warpspec/blob/67b6b00dcc2d50fd059a29d8ca277471787706e9/crates/syntax/src/sema/load.rs#L152)), after the `--lib` directories. The root file's directory is in scope there. Two things make it more than a line. The generator runs as a separate process and its cache key reads every search directory ([`src/generator.rs:1445-1470`](https://github.com/praveenperera/warpspec/blob/67b6b00dcc2d50fd059a29d8ca277471787706e9/src/generator.rs#L1445-L1470)), so the new directory has to be in the key. And on the `check` path the bundled directory is the last `--lib` entry ([`src/generator.rs:1341-1343`](https://github.com/praveenperera/warpspec/blob/67b6b00dcc2d50fd059a29d8ca277471787706e9/src/generator.rs#L1341-L1343)), so the order there needs a look.

## Try it

```sh
pip install 'manyan>=0.39.3'
mkdir demo && cd demo
manyan -add https://github.com/tlaplus/CommunityModules@202612160103
manyan -add https://github.com/soasme/React.tla@v0.4.0
cat > Spec.tla <<'EOF'
---- MODULE Spec ----
EXTENDS Naturals, Quorum, ReactElements
VARIABLE
  \* @type: Int;
  n
Init == n = 0
Next == n' = (n + 1) % 3
Inv == n \in 0..2 /\ {{1, 2}} \in QuorumSystem({1, 2}) /\ Memo(Hole).memo
====
EOF
cat > Spec.cfg <<'EOF'
INIT Init
NEXT Next
INVARIANT Inv
EOF
manyan -backend warpspec Spec
```

I ran this with a `manyan` built from the branch of soasme/manyan#2086, which prints `manyan version 0.39.1`, and warpspec 0.4.0 from registry release 20261231.3. Manyan exited 0 and warpspec printed `Model checking completed. No error has been found.`. With `tlasm_modules/` removed, the same command exits 150 and warpspec prints `warpspec: interpreter declined: load error in module Spec: cannot find source file for module ReactElements imported in module Spec`. Manyan passes `--lib DIR`. The change asked for would make the last line work as `warpspec ... Spec` with no option. warpspec bundles the CommunityModules, so a spec that extends only `Quorum` passes without `tlasm_modules/`. `ReactElements` from React.tla is not bundled, which is why the spec extends it too.

## Links

- [tests/tlasm-conformance/](https://github.com/soasme/manyan/tree/main/tests/tlasm-conformance), the conformance suite. Level 1 needs none of it.
- [specs/backend-library/](https://github.com/soasme/manyan/tree/main/specs/backend-library), the design spec of how Manyan hands `tlasm_modules/` to a checker.
- [docs/tlasm-for-checkers.md](https://github.com/soasme/manyan/blob/main/docs/tlasm-for-checkers.md)
