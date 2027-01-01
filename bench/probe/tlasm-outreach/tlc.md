# TLC: search tlasm_modules/ for EXTENDS modules

tlasm is the package manager for TLA+ modules in [Manyan](https://github.com/soasme/manyan). `manyan -add URL` installs a package such as CommunityModules into a `tlasm_modules/` directory beside the spec, and records it in `tlasm.json` and `tlasm.lock`. If TLC looked in that directory, a user could run it directly on a project with installed packages, without Manyan. That is level 1 of [docs/tlasm-for-checkers.md](https://github.com/soasme/manyan/blob/main/docs/tlasm-for-checkers.md), and it is the only level I am asking about.

## How TLC finds modules today

TLC takes the system property `-DTLA-Library=dir1:dir2` ([`tlatools/org.lamport.tlatools/src/util/SimpleFilenameToStream.java:37`](https://github.com/tlaplus/tlaplus/blob/26dcc43cbc0e548681f88be15b128929cda2c706/tlatools/org.lamport.tlatools/src/util/SimpleFilenameToStream.java#L37)). The constructor of `SimpleFilenameToStream` reads it only when it is given no array ([`tlatools/org.lamport.tlatools/src/util/SimpleFilenameToStream.java:73-81`](https://github.com/tlaplus/tlaplus/blob/26dcc43cbc0e548681f88be15b128929cda2c706/tlatools/org.lamport.tlatools/src/util/SimpleFilenameToStream.java#L73-L81)). The search order is the user directory or the working directory, then the library directories, then the standard modules. When the spec path has a directory part, `TLC.java` builds the resolver from that directory alone ([`tlatools/org.lamport.tlatools/src/tlc2/TLC.java:341-353`](https://github.com/tlaplus/tlaplus/blob/26dcc43cbc0e548681f88be15b128929cda2c706/tlatools/org.lamport.tlatools/src/tlc2/TLC.java#L341-L353)), so the property is not read for it. Manyan handles that by running TLC in the spec's directory.

This is from the source at 1.8.0-pre+26dcc43, commit 26dcc43cb, which is the build Manyan's registry serves.

## The change

Search `tlasm_modules/` of the spec's project. That is the directory at or above the spec's that holds a `tlasm.json`. It goes after a module beside the spec and after any library directory the user gives, and before the standard modules. The checker only looks for the file `tlasm.json` to find the project root. It does not read it, and it runs no `git`, because the files in `tlasm_modules/` are already fetched.

In the `SimpleFilenameToStream` constructor, add one more `FilesystemResourceLocator` to the list after `searchFilesystemPaths(anLibraryPaths)` ([`tlatools/org.lamport.tlatools/src/util/SimpleFilenameToStream.java:73-81`](https://github.com/tlaplus/tlaplus/blob/26dcc43cbc0e548681f88be15b128929cda2c706/tlatools/org.lamport.tlatools/src/util/SimpleFilenameToStream.java#L73-L81)), for the `tlasm_modules/` directory of the spec's project. The standard modules are a separate locator, so it lands between the library directories and them. The constructor does not know the spec's path, so the directory has to be passed in from `TLC.java` where the spec's directory is already computed ([`tlatools/org.lamport.tlatools/src/tlc2/TLC.java:341-353`](https://github.com/tlaplus/tlaplus/blob/26dcc43cbc0e548681f88be15b128929cda2c706/tlatools/org.lamport.tlatools/src/tlc2/TLC.java#L341-L353)), or found by walking up from the user directory. Files found there would count as user modules, not standard ones, which is what is wanted.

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
manyan -backend tlc Spec
```

I ran this with a `manyan` built from the branch of soasme/manyan#2086, which prints `manyan version 0.39.1`, and tlc 1.8.0-pre+26dcc43 from registry release 20261231.3. Manyan exited 0 and tlc printed `Model checking completed. No error has been found.`. With `tlasm_modules/` removed, the same command exits 150 and tlc prints `Cannot find source file for module Quorum imported in module Spec.`. With a spec given as `Spec`, Manyan passes `-DTLA-Library=` with the directory. The change asked for would make the last line work as `tlc ... Spec` with no option.

## Links

- [tests/tlasm-conformance/](https://github.com/soasme/manyan/tree/main/tests/tlasm-conformance), the conformance suite. Level 1 needs none of it.
- [specs/backend-library/](https://github.com/soasme/manyan/tree/main/specs/backend-library), the design spec of how Manyan hands `tlasm_modules/` to a checker.
- [docs/tlasm-for-checkers.md](https://github.com/soasme/manyan/blob/main/docs/tlasm-for-checkers.md)
