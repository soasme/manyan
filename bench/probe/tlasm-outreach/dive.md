# dive: search tlasm_modules/ when loading EXTENDS modules

tlasm is the package manager for TLA+ modules in [Manyan](https://github.com/soasme/manyan). `manyan -add URL` installs a package such as CommunityModules into a `tlasm_modules/` directory beside the spec, and records it in `tlasm.json` and `tlasm.lock`. If dive looked in that directory, a user could run it directly on a project with installed packages, without Manyan. That is level 1 of [docs/tlasm-for-checkers.md](https://github.com/soasme/manyan/blob/main/docs/tlasm-for-checkers.md), and it is the only level I am asking about.

## How dive finds modules today

It takes `--library-path DIR` ([`crates/dive-cli/src/lib.rs:295-305`](https://github.com/jeffreykentjr/dive/blob/7cf66ed850ed232f4a463154eb576db7186a2326/crates/dive-cli/src/lib.rs#L295-L305)), and `--module-path DIR` for directories searched after the standard modules. The lookup is `Loader::locate` ([`crates/dive-sema/src/loader.rs:304-360`](https://github.com/jeffreykentjr/dive/blob/7cf66ed850ed232f4a463154eb576db7186a2326/crates/dive-sema/src/loader.rs#L304-L360)). It tries the root file's directory, then the `--library-path` directories ([`crates/dive-sema/src/loader.rs:321-325`](https://github.com/jeffreykentjr/dive/blob/7cf66ed850ed232f4a463154eb576db7186a2326/crates/dive-sema/src/loader.rs#L321-L325)), then the embedded standard modules ([`crates/dive-sema/src/loader.rs:326-333`](https://github.com/jeffreykentjr/dive/blob/7cf66ed850ed232f4a463154eb576db7186a2326/crates/dive-sema/src/loader.rs#L326-L333)), then the `--module-path` directories, then a module found inside the root file's own text, and last the bundled CommunityModules and TLAPS ([`crates/dive-sema/src/loader.rs:349-355`](https://github.com/jeffreykentjr/dive/blob/7cf66ed850ed232f4a463154eb576db7186a2326/crates/dive-sema/src/loader.rs#L349-L355)).

This is from the source at 0.2.1, commit 7cf66ed85, which is the build Manyan's registry serves.

## The change

Search `tlasm_modules/` of the spec's project. That is the directory at or above the spec's that holds a `tlasm.json`. It goes after a module beside the spec and after any library directory the user gives, and before the standard modules. The checker only looks for the file `tlasm.json` to find the project root. It does not read it, and it runs no `git`, because the files in `tlasm_modules/` are already fetched.

In `Loader::locate`, between the `--library-path` loop and the standard-module check ([`crates/dive-sema/src/loader.rs:321-325`](https://github.com/jeffreykentjr/dive/blob/7cf66ed850ed232f4a463154eb576db7186a2326/crates/dive-sema/src/loader.rs#L321-L325), [`crates/dive-sema/src/loader.rs:326-333`](https://github.com/jeffreykentjr/dive/blob/7cf66ed850ed232f4a463154eb576db7186a2326/crates/dive-sema/src/loader.rs#L326-L333)), try `<project>/tlasm_modules/<Name>.tla`, with the project found by walking up from the root file's directory to the one that holds `tlasm.json`. That covers the three places that build a search path, since they all call `locate`. Placing it before the standard modules matches the order in docs/tlasm-for-checkers.md.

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
manyan -backend dive Spec
```

I ran this with a `manyan` built from the branch of soasme/manyan#2086, which prints `manyan version 0.39.1`, and dive 0.2.1 from registry release 20261231.3. Manyan exited 0 and dive printed `Model checking completed. No error has been found.`. With `tlasm_modules/` removed, the same command exits 150 and dive prints `` Spec.tla:1:1: error[DIVE-E0001] (SANY 4220): cannot find module `ReactElements`, which module `Spec` extends or instantiates ``. Manyan passes `--library-path DIR`. The change asked for would make the last line work as `dive ... Spec` with no option. dive bundles the CommunityModules, so a spec that extends only `Quorum` passes without `tlasm_modules/`. `ReactElements` from React.tla is not bundled, which is why the spec extends it too.

## Links

- [tests/tlasm-conformance/](https://github.com/soasme/manyan/tree/main/tests/tlasm-conformance), the conformance suite. Level 1 needs none of it.
- [specs/backend-library/](https://github.com/soasme/manyan/tree/main/specs/backend-library), the design spec of how Manyan hands `tlasm_modules/` to a checker.
- [docs/tlasm-for-checkers.md](https://github.com/soasme/manyan/blob/main/docs/tlasm-for-checkers.md)
