# tlago: search tlasm_modules/ for EXTENDS modules

tlasm is the package manager for TLA+ modules in [Manyan](https://github.com/soasme/manyan). `manyan -add URL` installs a package such as CommunityModules into a `tlasm_modules/` directory beside the spec, and records it in `tlasm.json` and `tlasm.lock`. If tlago looked in that directory, a user could run it directly on a project with installed packages, without Manyan. That is level 1 of [docs/tlasm-for-checkers.md](https://github.com/soasme/manyan/blob/main/docs/tlasm-for-checkers.md), and it is the only level I am asking about.

## How tlago finds modules today

It takes `-I DIR`, repeatable, with `-include`, `--include` and `--library-path` as other spellings ([`cli.go:361-400`](https://github.com/glycerine/tlago/blob/9af20734093aae455bae6fb24e5355682fc3d103/cli.go#L361-L400)). The `TLA-Library` property is also read when no directories are given. The two entry points differ. `modelcheck` builds a `SimpleFilenameToStream` ([`cli.go:550`](https://github.com/glycerine/tlago/blob/9af20734093aae455bae6fb24e5355682fc3d103/cli.go#L550)), and `Resolve` ([`tlc/simple_filename_to_stream.go:142-193`](https://github.com/glycerine/tlago/blob/9af20734093aae455bae6fb24e5355682fc3d103/tlc/simple_filename_to_stream.go#L142-L193)) tries the user directories, which are the spec's directory and then the `-I` directories ([`tlc/simple_filename_to_stream.go:162-167`](https://github.com/glycerine/tlago/blob/9af20734093aae455bae6fb24e5355682fc3d103/tlc/simple_filename_to_stream.go#L162-L167)), before the standard modules ([`tlc/simple_filename_to_stream.go:168`](https://github.com/glycerine/tlago/blob/9af20734093aae455bae6fb24e5355682fc3d103/tlc/simple_filename_to_stream.go#L168)). `check` and `parse` go through `loadLibraryModule` ([`sany_translate.go:279-290`](https://github.com/glycerine/tlago/blob/9af20734093aae455bae6fb24e5355682fc3d103/sany_translate.go#L279-L290)), and there the embedded standard modules come first unless `--prefer-library-modules` is given ([`sany_translate.go:245-266`](https://github.com/glycerine/tlago/blob/9af20734093aae455bae6fb24e5355682fc3d103/sany_translate.go#L245-L266)).

This is from the source at 0.2.4, commit 9af207340, which is the build Manyan's registry serves.

## The change

Search `tlasm_modules/` of the spec's project. That is the directory at or above the spec's that holds a `tlasm.json`. It goes after a module beside the spec and after any library directory the user gives, and before the standard modules. The checker only looks for the file `tlasm.json` to find the project root. It does not read it, and it runs no `git`, because the files in `tlasm_modules/` are already fetched.

Two places, one for each path. In `Resolve`, after the `userPaths` loop and before the standard-module loop ([`tlc/simple_filename_to_stream.go:162-167`](https://github.com/glycerine/tlago/blob/9af20734093aae455bae6fb24e5355682fc3d103/tlc/simple_filename_to_stream.go#L162-L167), [`tlc/simple_filename_to_stream.go:168`](https://github.com/glycerine/tlago/blob/9af20734093aae455bae6fb24e5355682fc3d103/tlc/simple_filename_to_stream.go#L168)), try `<project>/tlasm_modules/<Name>.tla`. In `loadLibraryModule` ([`sany_translate.go:279-290`](https://github.com/glycerine/tlago/blob/9af20734093aae455bae6fb24e5355682fc3d103/sany_translate.go#L279-L290)), do the same after the `-I` directories. `Resolve` is also used for the spec and config files, so you may prefer to add the directory to the user paths when the resolver is built instead.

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
manyan -backend tlago Spec
```

I ran this with a `manyan` built from the branch of soasme/manyan#2086, which prints `manyan version 0.39.1`, and tlago 0.2.4 from registry release 20261231.3. Manyan exited 0 and tlago printed `Model checking completed. No error has been found.`. With `tlasm_modules/` removed, the same command exits 150 and tlago prints `Cannot find source file for module Quorum imported in module Spec.`. Manyan passes `-I DIR`. The change asked for would make the last line work as `tlago ... Spec` with no option.

## Links

- [tests/tlasm-conformance/](https://github.com/soasme/manyan/tree/main/tests/tlasm-conformance), the conformance suite. Level 1 needs none of it.
- [specs/backend-library/](https://github.com/soasme/manyan/tree/main/specs/backend-library), the design spec of how Manyan hands `tlasm_modules/` to a checker.
- [docs/tlasm-for-checkers.md](https://github.com/soasme/manyan/blob/main/docs/tlasm-for-checkers.md)
