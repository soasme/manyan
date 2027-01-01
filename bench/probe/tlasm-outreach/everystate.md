# everystate: search tlasm_modules/ when resolving EXTENDS

tlasm is the package manager for TLA+ modules in [Manyan](https://github.com/soasme/manyan). `manyan -add URL` installs a package such as CommunityModules into a `tlasm_modules/` directory beside the spec, and records it in `tlasm.json` and `tlasm.lock`. If everystate looked in that directory, a user could run it directly on a project with installed packages, without Manyan. That is level 1 of [docs/tlasm-for-checkers.md](https://github.com/soasme/manyan/blob/main/docs/tlasm-for-checkers.md), and it is the only level I am asking about.

## How everystate finds modules today

It takes `-DTLA-Library=DIR[:DIR...]`, on its own command line and in its `java` emulation ([`src/cli.rs:648-662`](https://github.com/mattzcarey/everystate/blob/2ac4793c49a5c90adf77b3951b0ef61733040488/src/cli.rs#L648-L662), [`src/cli.rs:1796-1797`](https://github.com/mattzcarey/everystate/blob/2ac4793c49a5c90adf77b3951b0ef61733040488/src/cli.rs#L1796-L1797)). `file_resolver` ([`src/cli.rs:627-640`](https://github.com/mattzcarey/everystate/blob/2ac4793c49a5c90adf77b3951b0ef61733040488/src/cli.rs#L627-L640)) tries each directory in order and then the bundled library table. For a normal check the directories are the spec's directory followed by the ones given ([`src/cli.rs:922-924`](https://github.com/mattzcarey/everystate/blob/2ac4793c49a5c90adf77b3951b0ef61733040488/src/cli.rs#L922-L924)).

This is from the source at 0.4.14, commit 2ac4793c4, which is the build Manyan's registry serves.

## The change

Search `tlasm_modules/` of the spec's project. That is the directory at or above the spec's that holds a `tlasm.json`. It goes after a module beside the spec and after any library directory the user gives, and before the standard modules. The checker only looks for the file `tlasm.json` to find the project root. It does not read it, and it runs no `git`, because the files in `tlasm_modules/` are already fetched.

Where that list is built ([`src/cli.rs:922-924`](https://github.com/mattzcarey/everystate/blob/2ac4793c49a5c90adf77b3951b0ef61733040488/src/cli.rs#L922-L924)), add the `tlasm_modules/` directory of the spec's project after the user's directories. The bundled table is consulted last inside `file_resolver`, so the order asked for holds. The XML export path builds the same list ([`src/cli.rs:1716-1719`](https://github.com/mattzcarey/everystate/blob/2ac4793c49a5c90adf77b3951b0ef61733040488/src/cli.rs#L1716-L1719)) and would take the same line.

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
manyan -backend everystate Spec
```

I ran this with a `manyan` built from the branch of soasme/manyan#2086, which prints `manyan version 0.39.1`, and everystate 0.4.14 from registry release 20261231.3. Manyan exited 0 and everystate printed `Model checking completed. No error has been found.`. With `tlasm_modules/` removed, the same command exits 150 and everystate prints `Cannot find source file for module ReactElements imported in module Spec.`. Manyan passes `-DTLA-Library=` with the directory. The change asked for would make the last line work as `everystate ... Spec` with no option. everystate bundles the CommunityModules, so a spec that extends only `Quorum` passes without `tlasm_modules/`. `ReactElements` from React.tla is not bundled, which is why the spec extends it too.

## Links

- [tests/tlasm-conformance/](https://github.com/soasme/manyan/tree/main/tests/tlasm-conformance), the conformance suite. Level 1 needs none of it.
- [specs/backend-library/](https://github.com/soasme/manyan/tree/main/specs/backend-library), the design spec of how Manyan hands `tlasm_modules/` to a checker.
- [docs/tlasm-for-checkers.md](https://github.com/soasme/manyan/blob/main/docs/tlasm-for-checkers.md)
