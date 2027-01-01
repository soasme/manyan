# diodor: search tlasm_modules/ for EXTENDS modules

tlasm is the package manager for TLA+ modules in [Manyan](https://github.com/soasme/manyan). `manyan -add URL` installs a package such as CommunityModules into a `tlasm_modules/` directory beside the spec, and records it in `tlasm.json` and `tlasm.lock`. If diodor looked in that directory, a user could run it directly on a project with installed packages, without Manyan. That is level 1 of [docs/tlasm-for-checkers.md](https://github.com/soasme/manyan/blob/main/docs/tlasm-for-checkers.md), and it is the only level I am asking about.

## How diodor finds modules today

It takes `--library DIR` or `-I DIR`, repeatable ([`crates/diodor/src/args.rs:455-457`](https://github.com/enode/diodor/blob/e72270a545b855e9b7d2470213d0ae876e054e14/crates/diodor/src/args.rs#L455-L457)). Every route ends in `SourceSet::load_path_with_dirs` ([`crates/diodor-syntax/src/module/sources.rs:138-162`](https://github.com/enode/diodor/blob/e72270a545b855e9b7d2470213d0ae876e054e14/crates/diodor-syntax/src/module/sources.rs#L138-L162)). `Loader::resolve_module_path` ([`crates/diodor-syntax/src/module/sources.rs:321-334`](https://github.com/enode/diodor/blob/e72270a545b855e9b7d2470213d0ae876e054e14/crates/diodor-syntax/src/module/sources.rs#L321-L334)) tries the root file's directory first and then each extra directory in the order given. A module name that is a standard module and also has a local file is reported as an ambiguous module ([`crates/diodor-syntax/src/module/sources.rs:367-394`](https://github.com/enode/diodor/blob/e72270a545b855e9b7d2470213d0ae876e054e14/crates/diodor-syntax/src/module/sources.rs#L367-L394)).

This is from the source at 0.2.2, commit e72270a54, which is the build Manyan's registry serves.

## The change

Search `tlasm_modules/` of the spec's project. That is the directory at or above the spec's that holds a `tlasm.json`. It goes after a module beside the spec and after any library directory the user gives, and before the standard modules. The checker only looks for the file `tlasm.json` to find the project root. It does not read it, and it runs no `git`, because the files in `tlasm_modules/` are already fetched.

In `SourceSet::load_path_with_dirs` ([`crates/diodor-syntax/src/module/sources.rs:138-162`](https://github.com/enode/diodor/blob/e72270a545b855e9b7d2470213d0ae876e054e14/crates/diodor-syntax/src/module/sources.rs#L138-L162)), add the `tlasm_modules/` directory of the spec's project to the extra directories it passes to the `Loader`, after the ones the user gave. All three callers then get it without changes. A `tlasm_modules/` file named like a standard module would hit the ambiguity error, which seems right to me.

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
manyan -backend diodor Spec
```

I ran this with a `manyan` built from the branch of soasme/manyan#2086, which prints `manyan version 0.39.1`, and diodor 0.2.2 from registry release 20261231.3. Manyan exited 0 and diodor printed `Model checking completed. No error has been found.`. With `tlasm_modules/` removed, the same command exits 150 and diodor prints `Error: ./Spec.tla:2:19: missing local module "Quorum"`. Manyan passes `--library DIR`. The change asked for would make the last line work as `diodor ... Spec` with no option.

## Links

- [tests/tlasm-conformance/](https://github.com/soasme/manyan/tree/main/tests/tlasm-conformance), the conformance suite. Level 1 needs none of it.
- [specs/backend-library/](https://github.com/soasme/manyan/tree/main/specs/backend-library), the design spec of how Manyan hands `tlasm_modules/` to a checker.
- [docs/tlasm-for-checkers.md](https://github.com/soasme/manyan/blob/main/docs/tlasm-for-checkers.md)
