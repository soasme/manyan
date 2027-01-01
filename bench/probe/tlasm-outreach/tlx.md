# tlx: search tlasm_modules/ when resolving EXTENDS

tlasm is the package manager for TLA+ modules in [Manyan](https://github.com/soasme/manyan). `manyan -add URL` installs a package such as CommunityModules into a `tlasm_modules/` directory beside the spec, and records it in `tlasm.json` and `tlasm.lock`. If tlx looked in that directory, a user could run it directly on a project with installed packages, without Manyan. That is level 1 of [docs/tlasm-for-checkers.md](https://github.com/soasme/manyan/blob/main/docs/tlasm-for-checkers.md), and it is the only level I am asking about.

## How tlx finds modules today

It takes `-I DIR`, repeatable, and the variable `TLX_PATH`, a path list ([`crates/tlx-cli/src/args.rs:366`](https://github.com/tlaplus-x/tlx/blob/c5732bd6bb58a7d462e80a40364c5da4b97dc1e1/crates/tlx-cli/src/args.rs#L366), [`crates/tlx-cli/src/settings.rs:216-217`](https://github.com/tlaplus-x/tlx/blob/c5732bd6bb58a7d462e80a40364c5da4b97dc1e1/crates/tlx-cli/src/settings.rs#L216-L217); the order is documented at [`docs/usage.md:1235-1264`](https://github.com/tlaplus-x/tlx/blob/c5732bd6bb58a7d462e80a40364c5da4b97dc1e1/docs/usage.md#L1235-L1264)). `Program::find_module` ([`crates/tlx-sema/src/resolve/modules.rs:97-120`](https://github.com/tlaplus-x/tlx/blob/c5732bd6bb58a7d462e80a40364c5da4b97dc1e1/crates/tlx-sema/src/resolve/modules.rs#L97-L120)) tries the modules already loaded, then the search paths, then the bundled standard and community modules, then `TLX_CLASSPATH`. The search paths are the root module's directory, then the `-I` directories, then `TLX_PATH` ([`crates/tlx-sema/src/resolve/mod.rs:454-458`](https://github.com/tlaplus-x/tlx/blob/c5732bd6bb58a7d462e80a40364c5da4b97dc1e1/crates/tlx-sema/src/resolve/mod.rs#L454-L458)).

This is from the source at 0.4.1, commit c5732bd6b, which is the build Manyan's registry serves.

## The change

Search `tlasm_modules/` of the spec's project. That is the directory at or above the spec's that holds a `tlasm.json`. It goes after a module beside the spec and after any library directory the user gives, and before the standard modules. The checker only looks for the file `tlasm.json` to find the project root. It does not read it, and it runs no `git`, because the files in `tlasm_modules/` are already fetched.

In `Program::load_with_extends`, push the `tlasm_modules/` directory of the spec's project onto the search paths right after the `-I` and `TLX_PATH` directories are added ([`crates/tlx-sema/src/resolve/mod.rs:454-458`](https://github.com/tlaplus-x/tlx/blob/c5732bd6bb58a7d462e80a40364c5da4b97dc1e1/crates/tlx-sema/src/resolve/mod.rs#L454-L458)). The project is found by walking up from the spec's path, which is already in hand there. That places it before the bundled modules, as asked.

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
manyan -backend tlx Spec
```

I ran this with a `manyan` built from the branch of soasme/manyan#2086, which prints `manyan version 0.39.1`, and tlx 0.4.1 from registry release 20261231.3. Manyan exited 0 and tlx printed `Model checking completed. No error has been found.`. With `tlasm_modules/` removed, the same command exits 150 and tlx prints `Spec.tla:2:27: cannot find module ReactElements`. Manyan passes `-I DIR`. The change asked for would make the last line work as `tlx ... Spec` with no option. tlx bundles the CommunityModules, so a spec that extends only `Quorum` passes without `tlasm_modules/`. `ReactElements` from React.tla is not bundled, which is why the spec extends it too.

## Links

- [tests/tlasm-conformance/](https://github.com/soasme/manyan/tree/main/tests/tlasm-conformance), the conformance suite. Level 1 needs none of it.
- [specs/backend-library/](https://github.com/soasme/manyan/tree/main/specs/backend-library), the design spec of how Manyan hands `tlasm_modules/` to a checker.
- [docs/tlasm-for-checkers.md](https://github.com/soasme/manyan/blob/main/docs/tlasm-for-checkers.md)
