# fasttlc: search tlasm_modules/ when resolving EXTENDS

tlasm is the package manager for TLA+ modules in [Manyan](https://github.com/soasme/manyan). `manyan -add URL` installs a package such as CommunityModules into a `tlasm_modules/` directory beside the spec, and records it in `tlasm.json` and `tlasm.lock`. If fasttlc looked in that directory, a user could run it directly on a project with installed packages, without Manyan. That is level 1 of [docs/tlasm-for-checkers.md](https://github.com/soasme/manyan/blob/main/docs/tlasm-for-checkers.md), and it is the only level I am asking about.

## How fasttlc finds modules today

In its own mode fasttlc has no library option and no variable. `-DTLA-Library=` is read only when it runs as `fasttlc java ...` ([`src/cli.rs:1857-1866`](https://github.com/danialhasan/fasttlc/blob/cf4fed28ab6d737cb3133576352219f4a1b85a98/src/cli.rs#L1857-L1866)), and that path hands the directories to `run_cli_with_props` ([`src/cli.rs:1890-1893`](https://github.com/danialhasan/fasttlc/blob/cf4fed28ab6d737cb3133576352219f4a1b85a98/src/cli.rs#L1890-L1893)). The native entry point passes an empty list ([`src/main.rs:30-33`](https://github.com/danialhasan/fasttlc/blob/cf4fed28ab6d737cb3133576352219f4a1b85a98/src/main.rs#L30-L33)). The search order is the spec's directory, then those library paths, then the bundled CommunityModules table ([`src/cli.rs:1165-1183`](https://github.com/danialhasan/fasttlc/blob/cf4fed28ab6d737cb3133576352219f4a1b85a98/src/cli.rs#L1165-L1183), resolver at [`src/cli.rs:1071-1111`](https://github.com/danialhasan/fasttlc/blob/cf4fed28ab6d737cb3133576352219f4a1b85a98/src/cli.rs#L1071-L1111)). So a module that is neither beside the spec nor bundled is not found.

This is from the source at 0.7.0, commit cf4fed28a, which is the build Manyan's registry serves.

## The change

Search `tlasm_modules/` of the spec's project. That is the directory at or above the spec's that holds a `tlasm.json`. It goes after a module beside the spec and after any library directory the user gives, and before the standard modules. The checker only looks for the file `tlasm.json` to find the project root. It does not read it, and it runs no `git`, because the files in `tlasm_modules/` are already fetched.

In `run_cli_with_props`, where `libs` is built from the spec's directory and `library_paths` ([`src/cli.rs:1165-1183`](https://github.com/danialhasan/fasttlc/blob/cf4fed28ab6d737cb3133576352219f4a1b85a98/src/cli.rs#L1165-L1183)), add the `tlasm_modules/` directory of the spec's project after `library_paths`. The bundled table is consulted after the directories ([`src/cli.rs:1105-1111`](https://github.com/danialhasan/fasttlc/blob/cf4fed28ab6d737cb3133576352219f4a1b85a98/src/cli.rs#L1105-L1111)), so the order you already have stays as it is. The XML export path builds its own list and would need the same line if you want it to agree.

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
manyan -backend fasttlc Spec
```

I ran this with a `manyan` built from the branch of soasme/manyan#2086, which prints `manyan version 0.39.1`, and fasttlc 0.7.0 from registry release 20261231.3. Manyan says on standard error that the modules of `tlasm_modules/` are not visible to fasttlc, and runs it anyway. It exited 150 and fasttlc printed `Cannot find source file for module ReactElements imported in module Spec.`. That is the case this issue is about. With `tlasm_modules/` removed it exits 150 with `Cannot find source file for module ReactElements imported in module Spec.`. fasttlc bundles the CommunityModules, so a spec that extends only `Quorum` passes without `tlasm_modules/`. `ReactElements` from React.tla is not bundled, which is why the spec extends it too.

## Links

- [tests/tlasm-conformance/](https://github.com/soasme/manyan/tree/main/tests/tlasm-conformance), the conformance suite. Level 1 needs none of it.
- [specs/backend-library/](https://github.com/soasme/manyan/tree/main/specs/backend-library), the design spec of how Manyan hands `tlasm_modules/` to a checker.
- [docs/tlasm-for-checkers.md](https://github.com/soasme/manyan/blob/main/docs/tlasm-for-checkers.md)
