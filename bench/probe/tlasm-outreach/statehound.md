# statehound: let the engine find modules in tlasm_modules/

tlasm is the package manager for TLA+ modules in [Manyan](https://github.com/soasme/manyan). `manyan -add URL` installs a package such as CommunityModules into a `tlasm_modules/` directory beside the spec, and records it in `tlasm.json` and `tlasm.lock`. If statehound looked in that directory, a user could run it directly on a project with installed packages, without Manyan. That is level 1 of [docs/tlasm-for-checkers.md](https://github.com/soasme/manyan/blob/main/docs/tlasm-for-checkers.md), and it is the only level I am asking about.

## How statehound finds modules today

statehound has no module lookup of its own. It records `-I DIR` ([`crates/statehound/src/args.rs:73`](https://github.com/allthingssecurity/statehound/blob/ace09df51c9ea572ecae7872123df71475c44ef4/crates/statehound/src/args.rs#L73)) and passes it on to the engine ([`crates/statehound/src/main.rs:193-197`](https://github.com/allthingssecurity/statehound/blob/ace09df51c9ea572ecae7872123df71475c44ef4/crates/statehound/src/main.rs#L193-L197)). The engine is everystate, which `scripts/install.sh` pins at commit 28fd7c5 ([`scripts/install.sh:16-17`](https://github.com/allthingssecurity/statehound/blob/ace09df51c9ea572ecae7872123df71475c44ef4/scripts/install.sh#L16-L17)); I did not read that commit. When I ran statehound 0.4.2 directly as `statehound -I tlasm_modules Spec.tla -config Spec.cfg`, it printed `Error: more than one input files: tlasm_modules and Spec.tla` and did not check anything. So there is no way today to give the engine a library directory through statehound.

This is from the source at 0.4.2, commit ace09df51, which is the build Manyan's registry serves.

## The change

Search `tlasm_modules/` of the spec's project. That is the directory at or above the spec's that holds a `tlasm.json`. It goes after a module beside the spec and after any library directory the user gives, and before the standard modules. The checker only looks for the file `tlasm.json` to find the project root. It does not read it, and it runs no `git`, because the files in `tlasm_modules/` are already fetched.

Either of these would do it. statehound could find the project's `tlasm_modules/` itself, walking up from the spec to the directory that holds `tlasm.json`, and give the engine a library directory by whatever spelling the pinned engine accepts, where `es_args` and the hunter arguments are built ([`crates/statehound/src/main.rs:156`](https://github.com/allthingssecurity/statehound/blob/ace09df51c9ea572ecae7872123df71475c44ef4/crates/statehound/src/main.rs#L156), [`crates/statehound/src/main.rs:193-197`](https://github.com/allthingssecurity/statehound/blob/ace09df51c9ea572ecae7872123df71475c44ef4/crates/statehound/src/main.rs#L193-L197)). Or the engine could search `tlasm_modules/` after the spec's directory and before its bundled modules, and statehound would only need to bump the pin. I do not know which suits you. Whichever it is, the directory should go into the result-cache key, or a changed module could give a stale cached result.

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
manyan -backend statehound Spec
```

I ran this with a `manyan` built from the branch of soasme/manyan#2086, which prints `manyan version 0.39.1`, and statehound 0.4.2 from registry release 20261231.3. Manyan says on standard error that the modules of `tlasm_modules/` are not visible to statehound, and runs it anyway. It exited 150 and statehound printed `Cannot find source file for module ReactElements imported in module Spec.`. That is the case this issue is about. With `tlasm_modules/` removed it exits 150 with `Cannot find source file for module ReactElements imported in module Spec.`. The engine of statehound bundles the CommunityModules, so a spec that extends only `Quorum` passes without `tlasm_modules/`. `ReactElements` from React.tla is not bundled, which is why the spec extends it too.

## Links

- [tests/tlasm-conformance/](https://github.com/soasme/manyan/tree/main/tests/tlasm-conformance), the conformance suite. Level 1 needs none of it.
- [specs/backend-library/](https://github.com/soasme/manyan/tree/main/specs/backend-library), the design spec of how Manyan hands `tlasm_modules/` to a checker.
- [docs/tlasm-for-checkers.md](https://github.com/soasme/manyan/blob/main/docs/tlasm-for-checkers.md)
