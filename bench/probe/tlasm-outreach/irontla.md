# irontla: search tlasm_modules/ for EXTENDS modules

tlasm is the package manager for TLA+ modules in [Manyan](https://github.com/soasme/manyan). `manyan -add URL` installs a package such as CommunityModules into a `tlasm_modules/` directory beside the spec, and records it in `tlasm.json` and `tlasm.lock`. If irontla looked in that directory, a user could run it directly on a project with installed packages, without Manyan. That is level 1 of [docs/tlasm-for-checkers.md](https://github.com/soasme/manyan/blob/main/docs/tlasm-for-checkers.md), and it is the only level I am asking about.

## How irontla finds modules today

It takes `-TLA-Library DIR`, a colon-separated list, and the variable `TLA_LIBRARY` ([`src/main.ll:469-473`](https://github.com/miolini/irontla/blob/1193e721ad3c70204bdfa1f80d36f35a36612196/src/main.ll#L469-L473), [`src/main.ll:1538`](https://github.com/miolini/irontla/blob/1193e721ad3c70204bdfa1f80d36f35a36612196/src/main.ll#L1538), [`src/main.ll:2750-2763`](https://github.com/miolini/irontla/blob/1193e721ad3c70204bdfa1f80d36f35a36612196/src/main.ll#L2750-L2763); documented at [`research/cli_spec.md:187`](https://github.com/miolini/irontla/blob/1193e721ad3c70204bdfa1f80d36f35a36612196/research/cli_spec.md#L187)). `@load_sub_file` ([`src/main.ll:1027-1144`](https://github.com/miolini/irontla/blob/1193e721ad3c70204bdfa1f80d36f35a36612196/src/main.ll#L1027-L1144)) reads `<spec dir>/<Name>.tla` first, then the `-TLA-Library` directories, then the `TLA_LIBRARY` directories ([`src/main.ll:1051-1055`](https://github.com/miolini/irontla/blob/1193e721ad3c70204bdfa1f80d36f35a36612196/src/main.ll#L1051-L1055)), and only then falls back to the built-in standard modules ([`src/main.ll:1057`](https://github.com/miolini/irontla/blob/1193e721ad3c70204bdfa1f80d36f35a36612196/src/main.ll#L1057)).

This is from the source at 1.6.2, commit 1193e721a, which is the build Manyan's registry serves.

## The change

Search `tlasm_modules/` of the spec's project. That is the directory at or above the spec's that holds a `tlasm.json`. It goes after a module beside the spec and after any library directory the user gives, and before the standard modules. The checker only looks for the file `tlasm.json` to find the project root. It does not read it, and it runs no `git`, because the files in `tlasm_modules/` are already fetched.

In `@load_sub_file`, add one block between the `TLA_LIBRARY` lookup and the standard-module fallback ([`src/main.ll:1051-1055`](https://github.com/miolini/irontla/blob/1193e721ad3c70204bdfa1f80d36f35a36612196/src/main.ll#L1051-L1055), [`src/main.ll:1057`](https://github.com/miolini/irontla/blob/1193e721ad3c70204bdfa1f80d36f35a36612196/src/main.ll#L1057)) that reads `<project>/tlasm_modules/<Name>.tla`. I know the source is LLVM IR, so this is not a one-line change. It needs the project directory found by walking up from the spec's directory, and the phi node at the join updated. If it is easier, filling `@g_tla_lib_env` from the project directory when the variable is unset would have the same effect.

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
manyan -backend irontla Spec
```

I ran this with a `manyan` built from the branch of soasme/manyan#2086, which prints `manyan version 0.39.1`, and irontla 1.6.2 from registry release 20261231.3. Manyan exited 0 and irontla printed `Model checking completed. No error has been found.`. With `tlasm_modules/` removed, the same command exits 150 and irontla prints `Error: Cannot read spec file: Quorum.tla`. Manyan passes `-TLA-Library DIR`. The change asked for would make the last line work as `irontla ... Spec` with no option.

## Links

- [tests/tlasm-conformance/](https://github.com/soasme/manyan/tree/main/tests/tlasm-conformance), the conformance suite. Level 1 needs none of it.
- [specs/backend-library/](https://github.com/soasme/manyan/tree/main/specs/backend-library), the design spec of how Manyan hands `tlasm_modules/` to a checker.
- [docs/tlasm-for-checkers.md](https://github.com/soasme/manyan/blob/main/docs/tlasm-for-checkers.md)
