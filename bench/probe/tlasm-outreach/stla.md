# sTLA+: search tlasm_modules/ for EXTENDS modules

tlasm is the package manager for TLA+ modules in [Manyan](https://github.com/soasme/manyan). `manyan -add URL` installs a package such as CommunityModules into a `tlasm_modules/` directory beside the spec, and records it in `tlasm.json` and `tlasm.lock`. If sTLA+ looked in that directory, a user could run it directly on a project with installed packages, without Manyan. That is level 1 of [docs/tlasm-for-checkers.md](https://github.com/soasme/manyan/blob/main/docs/tlasm-for-checkers.md), and it is the only level I am asking about.

## How sTLA+ finds modules today

It takes `-DTLA-Library=`, the same property as TLC. The lookup code is a translation of the Java classes, so `src/util/SimpleFilenameToStream.blood` reads the property in `init_Strs` ([`src/util/SimpleFilenameToStream.blood:72-83`](https://github.com/vjeux/stlaplus/blob/4fbb22af392027b7428ff708d613865314e7efa1/src/util/SimpleFilenameToStream.blood#L72-L83)) and searches the user directory, the library directories and then the standard modules, as TLC does. The README says `src/` is generated from a tlaplus checkout by `translator/` ([`README.md:100-113`](https://github.com/vjeux/stlaplus/blob/4fbb22af392027b7428ff708d613865314e7efa1/README.md#L100-L113)). As in TLC, the resolver is built from the spec's directory alone when the spec path has a directory part ([`src/tlc2/TLC.blood:254-262`](https://github.com/vjeux/stlaplus/blob/4fbb22af392027b7428ff708d613865314e7efa1/src/tlc2/TLC.blood#L254-L262)).

This is from the source at 1.37.0, commit 4fbb22af3, which is the build Manyan's registry serves.

## The change

Search `tlasm_modules/` of the spec's project. That is the directory at or above the spec's that holds a `tlasm.json`. It goes after a module beside the spec and after any library directory the user gives, and before the standard modules. The checker only looks for the file `tlasm.json` to find the project root. It does not read it, and it runs no `git`, because the files in `tlasm_modules/` are already fetched.

I expect the change belongs in the translator or upstream, since `src/` is regenerated. If TLC gains a `tlasm_modules/` locator, as I am asking of TLC itself, a regeneration would bring it here. If you would rather carry it yourself, the place is the locator list in `init_Strs` ([`src/util/SimpleFilenameToStream.blood:72-83`](https://github.com/vjeux/stlaplus/blob/4fbb22af392027b7428ff708d613865314e7efa1/src/util/SimpleFilenameToStream.blood#L72-L83)). I did not look at how `translator/` takes a patch.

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
manyan -backend stla Spec
```

I ran this with a `manyan` built from the branch of soasme/manyan#2086, which prints `manyan version 0.39.1`, and stla 1.37.0 from registry release 20261231.3. Manyan exited 0 and stla printed `Model checking completed. No error has been found.`. With `tlasm_modules/` removed, the same command exits 150 and stla prints `Cannot find source file for module Quorum imported in module Spec.`. Manyan passes `-DTLA-Library=` with the directory. The change asked for would make the last line work as `stla ... Spec` with no option.

## Links

- [tests/tlasm-conformance/](https://github.com/soasme/manyan/tree/main/tests/tlasm-conformance), the conformance suite. Level 1 needs none of it.
- [specs/backend-library/](https://github.com/soasme/manyan/tree/main/specs/backend-library), the design spec of how Manyan hands `tlasm_modules/` to a checker.
- [docs/tlasm-for-checkers.md](https://github.com/soasme/manyan/blob/main/docs/tlasm-for-checkers.md)
