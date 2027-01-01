# tlaplusplus: search tlasm_modules/ for EXTENDS modules

tlasm is the package manager for TLA+ modules in [Manyan](https://github.com/soasme/manyan). `manyan -add URL` installs a package such as CommunityModules into a `tlasm_modules/` directory beside the spec, and records it in `tlasm.json` and `tlasm.lock`. If tlaplusplus looked in that directory, a user could run it directly on a project with installed packages, without Manyan. That is level 1 of [docs/tlasm-for-checkers.md](https://github.com/soasme/manyan/blob/main/docs/tlasm-for-checkers.md), and it is the only level I am asking about.

## How tlaplusplus finds modules today

It takes the variable `TLA_LIBRARY_PATH`, a path list, and it has no flag ([`src/tla/module.rs:148-166`](https://github.com/zoratu/tlaplusplus/blob/ff7ce8f247a6a660fe746108c84b45b673fad3fd/src/tla/module.rs#L148-L166)). `resolve_module_path` ([`src/tla/module.rs:168-190`](https://github.com/zoratu/tlaplusplus/blob/ff7ce8f247a6a660fe746108c84b45b673fad3fd/src/tla/module.rs#L168-L190)) tries the importing module's directory, then those directories, then a few guesses under `$HOME`, then a search of the whole tree under the nearest ancestor that holds `.git`, which it accepts only if exactly one file has the name ([`src/tla/module.rs:192-224`](https://github.com/zoratu/tlaplusplus/blob/ff7ce8f247a6a660fe746108c84b45b673fad3fd/src/tla/module.rs#L192-L224)). Built-in module names are never looked up on disk ([`src/tla/module.rs:345`](https://github.com/zoratu/tlaplusplus/blob/ff7ce8f247a6a660fe746108c84b45b673fad3fd/src/tla/module.rs#L345)).

This is from the source at 1.2.34, commit ff7ce8f24, which is the build Manyan's registry serves.

## The change

Search `tlasm_modules/` of the spec's project. That is the directory at or above the spec's that holds a `tlasm.json`. It goes after a module beside the spec and after any library directory the user gives, and before the standard modules. The checker only looks for the file `tlasm.json` to find the project root. It does not read it, and it runs no `git`, because the files in `tlasm_modules/` are already fetched.

In `resolve_module_path`, add the `tlasm_modules/` directory of the spec's project to the roots from `library_search_roots` ([`src/tla/module.rs:168-190`](https://github.com/zoratu/tlaplusplus/blob/ff7ce8f247a6a660fe746108c84b45b673fad3fd/src/tla/module.rs#L168-L190)), after the importing module's directory and the `TLA_LIBRARY_PATH` directories. The project is found as described above, from the importing module's directory. `library_search_roots` takes no path today, so adding it in the caller is the smaller change.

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
manyan -backend tlaplusplus Spec
```

I ran this with a `manyan` built from the branch of soasme/manyan#2086, which prints `manyan version 0.39.1`, and tlaplusplus 1.2.34 from registry release 20261231.3. Manyan exited 0 and tlaplusplus printed `Model checking completed successfully!`. With `tlasm_modules/` removed, the same command exits 1 and tlaplusplus prints `Warning: Extended module 'Quorum' not found at Quorum.tla`. Manyan sets `TLA_LIBRARY_PATH` to the directory. The change asked for would make the last line work as `tlaplusplus ... Spec` with no option.

## Links

- [tests/tlasm-conformance/](https://github.com/soasme/manyan/tree/main/tests/tlasm-conformance), the conformance suite. Level 1 needs none of it.
- [specs/backend-library/](https://github.com/soasme/manyan/tree/main/specs/backend-library), the design spec of how Manyan hands `tlasm_modules/` to a checker.
- [docs/tlasm-for-checkers.md](https://github.com/soasme/manyan/blob/main/docs/tlasm-for-checkers.md)
