# tla-rs: search tlasm_modules/ for imported modules

tlasm is the package manager for TLA+ modules in [Manyan](https://github.com/soasme/manyan). `manyan -add URL` installs a package such as CommunityModules into a `tlasm_modules/` directory beside the spec, and records it in `tlasm.json` and `tlasm.lock`. If tla-rs looked in that directory, a user could run it directly on a project with installed packages, without Manyan. That is level 1 of [docs/tlasm-for-checkers.md](https://github.com/soasme/manyan/blob/main/docs/tlasm-for-checkers.md), and it is the only level I am asking about.

## How tla-rs finds modules today

It has no option and no variable. `ModuleRegistry::find_module` ([`src/modules.rs:106-122`](https://github.com/fabracht/tla-rs/blob/4bc7c52f9dd5fd5910e2e899f4e505f808f78f0a/src/modules.rs#L106-L122)) looks for `<Name>.tla` in the directory of the root spec and then in `search_paths`. `add_search_path` exists ([`src/modules.rs:57-59`](https://github.com/fabracht/tla-rs/blob/4bc7c52f9dd5fd5910e2e899f4e505f808f78f0a/src/modules.rs#L57-L59)) but nothing calls it outside a test ([`src/modules.rs:1092`](https://github.com/fabracht/tla-rs/blob/4bc7c52f9dd5fd5910e2e899f4e505f808f78f0a/src/modules.rs#L1092)). The standard modules never reach the file search ([`src/stdlib.rs:14-19`](https://github.com/fabracht/tla-rs/blob/4bc7c52f9dd5fd5910e2e899f4e505f808f78f0a/src/stdlib.rs#L14-L19)). Manyan works around this today by making a scratch directory with a link to each module.

This is from the source at 0.24.12, commit 4bc7c52f9, which is the build Manyan's registry serves.

## The change

Search `tlasm_modules/` of the spec's project. That is the directory at or above the spec's that holds a `tlasm.json`. It goes after a module beside the spec and after any library directory the user gives, and before the standard modules. The checker only looks for the file `tlasm.json` to find the project root. It does not read it, and it runs no `git`, because the files in `tlasm_modules/` are already fetched.

In `find_module`, after the `search_paths` loop and before it returns `NotFound` ([`src/modules.rs:106-122`](https://github.com/fabracht/tla-rs/blob/4bc7c52f9dd5fd5910e2e899f4e505f808f78f0a/src/modules.rs#L106-L122)), try `<project>/tlasm_modules/<Name>.tla`. `base_path` there is the root spec, so the project is found by walking up from its directory to the one that holds `tlasm.json`, with no new argument. Giving the CLI a library option that calls `add_search_path` would also help users, but it is not what I am asking for.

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
manyan -backend tla-rs Spec
```

I ran this with a `manyan` built from the branch of soasme/manyan#2086, which prints `manyan version 0.39.1`, and tla-rs 0.24.12 from registry release 20261231.3. Manyan exited 0 and tla-rs printed `Model checking complete. No errors found.`. With `tlasm_modules/` removed, the same command exits 1 and tla-rs prints `error: module Quorum not found (no file Quorum.tla in spec directory)`. Manyan runs it in a scratch directory that holds links to the spec's files and to the modules of `tlasm_modules/`. The change asked for would make the last line work as `tla-rs ... Spec` with no option.

## Links

- [tests/tlasm-conformance/](https://github.com/soasme/manyan/tree/main/tests/tlasm-conformance), the conformance suite. Level 1 needs none of it.
- [specs/backend-library/](https://github.com/soasme/manyan/tree/main/specs/backend-library), the design spec of how Manyan hands `tlasm_modules/` to a checker.
- [docs/tlasm-for-checkers.md](https://github.com/soasme/manyan/blob/main/docs/tlasm-for-checkers.md)
