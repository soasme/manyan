# Apalache: search tlasm_modules/ for imported TLA+ modules

tlasm is the package manager for TLA+ modules in [Manyan](https://github.com/soasme/manyan). `manyan -add URL` installs a package such as CommunityModules into a `tlasm_modules/` directory beside the spec, and records it in `tlasm.json` and `tlasm.lock`. If Apalache looked in that directory, a user could run it directly on a project with installed packages, without Manyan. That is level 1 of [docs/tlasm-for-checkers.md](https://github.com/soasme/manyan/blob/main/docs/tlasm-for-checkers.md), and it is the only level I am asking about.

## How Apalache finds modules today

There is no option or variable for a library directory. `SanyImporter.loadFromFile` ([`tla-parser/src/main/scala/at/forsyte/apalache/tla/imp/SanyImporter.scala:97`](https://github.com/apalache-mc/apalache/blob/67b8ec69d8b3d702ed9afcf6a4a086fe0ab3cb5f/tla-parser/src/main/scala/at/forsyte/apalache/tla/imp/SanyImporter.scala#L97)) builds the list of directories SANY searches as the spec's parent directory plus the standard library path ([`tla-parser/src/main/scala/at/forsyte/apalache/tla/imp/SanyImporter.scala:111-114`](https://github.com/apalache-mc/apalache/blob/67b8ec69d8b3d702ed9afcf6a4a086fe0ab3cb5f/tla-parser/src/main/scala/at/forsyte/apalache/tla/imp/SanyImporter.scala#L111-L114), [`tla-parser/src/main/scala/at/forsyte/apalache/tla/imp/SanyImporter.scala:138`](https://github.com/apalache-mc/apalache/blob/67b8ec69d8b3d702ed9afcf6a4a086fe0ab3cb5f/tla-parser/src/main/scala/at/forsyte/apalache/tla/imp/SanyImporter.scala#L138)), and gives it to SANY through `SanyNameToStream` ([`tla-parser/src/main/scala/at/forsyte/apalache/tla/imp/SanyNameToStream.scala:32`](https://github.com/apalache-mc/apalache/blob/67b8ec69d8b3d702ed9afcf6a4a086fe0ab3cb5f/tla-parser/src/main/scala/at/forsyte/apalache/tla/imp/SanyNameToStream.scala#L32)). The order is documented in [`docs/src/apalache/running.md:283-295`](https://github.com/apalache-mc/apalache/blob/67b8ec69d8b3d702ed9afcf6a4a086fe0ab3cb5f/docs/src/apalache/running.md#L283-L295). So a module that is not beside the spec is not found, unless it sits in `$APALACHE_HOME/src/tla`. Manyan works around this today by making a scratch directory with a link to each module.

This is from the source at 0.63.0, commit 67b8ec69d, which is the build Manyan's registry serves.

## The change

Search `tlasm_modules/` of the spec's project. That is the directory at or above the spec's that holds a `tlasm.json`. It goes after a module beside the spec and after any library directory the user gives, and before the standard modules. The checker only looks for the file `tlasm.json` to find the project root. It does not read it, and it runs no `git`, because the files in `tlasm_modules/` are already fetched.

In `SanyImporter.loadFromFile`, extend `libraryPaths` ([`tla-parser/src/main/scala/at/forsyte/apalache/tla/imp/SanyImporter.scala:138`](https://github.com/apalache-mc/apalache/blob/67b8ec69d8b3d702ed9afcf6a4a086fe0ab3cb5f/tla-parser/src/main/scala/at/forsyte/apalache/tla/imp/SanyImporter.scala#L138)) with the `tlasm_modules/` directory of the spec's project, between the spec's directory and the standard library path. The project root would come from the spec file's location, as `parentDirPath` does. `loadFromSource` ([`tla-parser/src/main/scala/at/forsyte/apalache/tla/imp/SanyImporter.scala:178-195`](https://github.com/apalache-mc/apalache/blob/67b8ec69d8b3d702ed9afcf6a4a086fe0ab3cb5f/tla-parser/src/main/scala/at/forsyte/apalache/tla/imp/SanyImporter.scala#L178-L195)) writes sources to a temporary directory, so on that path the project root would have to be passed in. I have not looked at how the JSON-RPC server sets that up.

## Try it

```sh
pip install 'manyan>=0.39.3'
mkdir demo && cd demo
manyan -add https://github.com/tlaplus/CommunityModules@202612160103
manyan -add https://github.com/soasme/React.tla@v0.4.0
cat > Spec.tla <<'EOF'
---- MODULE Spec ----
EXTENDS Naturals, Quorum
VARIABLE
  \* @type: Int;
  n
Init == n = 0
Next == n' = (n + 1) % 3
Inv == n \in 0..2 /\ {{1, 2}} \in QuorumSystem({1, 2})
====
EOF
cat > Spec.cfg <<'EOF'
INIT Init
NEXT Next
INVARIANT Inv
EOF
manyan -backend apalache Spec
```

I ran this with a `manyan` built from the branch of soasme/manyan#2086, which prints `manyan version 0.39.1`, and apalache 0.63.0 from registry release 20261231.3. Manyan exited 0 and apalache printed `The outcome is: NoError`. With `tlasm_modules/` removed, the same command exits 255 and apalache prints `Cannot find source file for module Quorum imported in module Spec.`. Manyan runs it in a scratch directory that holds links to the spec's files and to the modules of `tlasm_modules/`. The change asked for would make the last line work as `apalache ... Spec` with no option. The Apalache spec extends Quorum only, because `ReactElements` has operators that need type annotations, which has nothing to do with where modules are found.

## Links

- [tests/tlasm-conformance/](https://github.com/soasme/manyan/tree/main/tests/tlasm-conformance), the conformance suite. Level 1 needs none of it.
- [specs/backend-library/](https://github.com/soasme/manyan/tree/main/specs/backend-library), the design spec of how Manyan hands `tlasm_modules/` to a checker.
- [docs/tlasm-for-checkers.md](https://github.com/soasme/manyan/blob/main/docs/tlasm-for-checkers.md)
