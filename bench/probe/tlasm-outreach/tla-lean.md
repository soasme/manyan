# tla-lean: search tlasm_modules/ for EXTENDS modules

tlasm is the package manager for TLA+ modules in [Manyan](https://github.com/soasme/manyan). `manyan -add URL` installs a package such as CommunityModules into a `tlasm_modules/` directory beside the spec, and records it in `tlasm.json` and `tlasm.lock`. If tla-lean looked in that directory, a user could run it directly on a project with installed packages, without Manyan. That is level 1 of [docs/tlasm-for-checkers.md](https://github.com/soasme/manyan/blob/main/docs/tlasm-for-checkers.md), and it is the only level I am asking about.

## How tla-lean finds modules today

It takes `-I DIR`, repeatable, and `-DTLA-Library=a:b` ([`Tla/Cli.lean:367-368`](https://github.com/alok/tla-lean/blob/8500497f764b05c36fa4624c634e671b7adcd7e9/Tla/Cli.lean#L367-L368), [`Tla/Cli.lean:563-565`](https://github.com/alok/tla-lean/blob/8500497f764b05c36fa4624c634e671b7adcd7e9/Tla/Cli.lean#L563-L565)). `Main.lean` builds the search paths as the spec's parent directory, then the library paths, then `.` ([`Main.lean:288-290`](https://github.com/alok/tla-lean/blob/8500497f764b05c36fa4624c634e671b7adcd7e9/Main.lean#L288-L290)). `findModuleFileIO` ([`Tla/Core/Env.lean:118-125`](https://github.com/alok/tla-lean/blob/8500497f764b05c36fa4624c634e671b7adcd7e9/Tla/Core/Env.lean#L118-L125)) returns the first `<dir>/<Name>.tla` that exists. Standard modules are skipped before any file search ([`Tla/Core/Env.lean:138-140`](https://github.com/alok/tla-lean/blob/8500497f764b05c36fa4624c634e671b7adcd7e9/Tla/Core/Env.lean#L138-L140)).

This is from the source at 0.1.0, commit 8500497f7, which is the build Manyan's registry serves.

## The change

Search `tlasm_modules/` of the spec's project. That is the directory at or above the spec's that holds a `tlasm.json`. It goes after a module beside the spec and after any library directory the user gives, and before the standard modules. The checker only looks for the file `tlasm.json` to find the project root. It does not read it, and it runs no `git`, because the files in `tlasm_modules/` are already fetched.

In `Main.lean`, insert the `tlasm_modules/` directory of the spec's project into `searchPaths` between the library paths and `.` ([`Main.lean:288-290`](https://github.com/alok/tla-lean/blob/8500497f764b05c36fa4624c634e671b7adcd7e9/Main.lean#L288-L290)). The `--emit-veil` branch builds the same array ([`Main.lean:267-269`](https://github.com/alok/tla-lean/blob/8500497f764b05c36fa4624c634e671b7adcd7e9/Main.lean#L267-L269)) and needs the same change.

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
manyan -backend tla-lean Spec
```

I ran this with a `manyan` built from the branch of soasme/manyan#2086, which prints `manyan version 0.39.1`, and tla-lean 0.1.0 from registry release 20261231.3. Manyan exited 0 and tla-lean printed `Model checking completed. No error has been found.`. With `tlasm_modules/` removed, the same command exits 150 and tla-lean prints `Cannot find module 'Quorum.tla' in search paths.`. Manyan passes `-I DIR`. The change asked for would make the last line work as `tla-lean ... Spec` with no option.

## Links

- [tests/tlasm-conformance/](https://github.com/soasme/manyan/tree/main/tests/tlasm-conformance), the conformance suite. Level 1 needs none of it.
- [specs/backend-library/](https://github.com/soasme/manyan/tree/main/specs/backend-library), the design spec of how Manyan hands `tlasm_modules/` to a checker.
- [docs/tlasm-for-checkers.md](https://github.com/soasme/manyan/blob/main/docs/tlasm-for-checkers.md)
