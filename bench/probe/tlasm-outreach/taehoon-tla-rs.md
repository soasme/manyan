# tla-rs: search tlasm_modules/ when locating modules

tlasm is the package manager for TLA+ modules in [Manyan](https://github.com/soasme/manyan). `manyan -add URL` installs a package such as CommunityModules into a `tlasm_modules/` directory beside the spec, and records it in `tlasm.json` and `tlasm.lock`. If tla-rs looked in that directory, a user could run it directly on a project with installed packages, without Manyan. That is level 1 of [docs/tlasm-for-checkers.md](https://github.com/soasme/manyan/blob/main/docs/tlasm-for-checkers.md), and it is the only level I am asking about.

## How tla-rs finds modules today

It takes `--lib DIR`, repeatable, and it has to come before the subcommand ([`crates/tlc-cli/src/main.rs:96-101`](https://github.com/taehoon1lee/tla-rs/blob/5c63f22276672d87decebd23770592e9306fad9f/crates/tlc-cli/src/main.rs#L96-L101)). `Resolver::locate` ([`crates/tla-sany/src/resolve.rs:55-78`](https://github.com/taehoon1lee/tla-rs/blob/5c63f22276672d87decebd23770592e9306fad9f/crates/tla-sany/src/resolve.rs#L55-L78)) tries the spec's directory, then the embedded standard modules, and then the `--lib` directories ([`crates/tla-sany/src/resolve.rs:66-76`](https://github.com/taehoon1lee/tla-rs/blob/5c63f22276672d87decebd23770592e9306fad9f/crates/tla-sany/src/resolve.rs#L66-L76)). So a `--lib` directory is searched after the standard modules. The `tla_library` field is always empty ([`crates/tla-sany/src/resolve.rs:45-51`](https://github.com/taehoon1lee/tla-rs/blob/5c63f22276672d87decebd23770592e9306fad9f/crates/tla-sany/src/resolve.rs#L45-L51)).

This is from the source at 0.0.2, commit 5c63f2227, which is the build Manyan's registry serves.

## The change

Search `tlasm_modules/` of the spec's project. That is the directory at or above the spec's that holds a `tlasm.json`. It goes after a module beside the spec and after any library directory the user gives, and before the standard modules. The checker only looks for the file `tlasm.json` to find the project root. It does not read it, and it runs no `git`, because the files in `tlasm_modules/` are already fetched.

In `Resolver::locate`, add a step between the library field and the standard modules ([`crates/tla-sany/src/resolve.rs:66-76`](https://github.com/taehoon1lee/tla-rs/blob/5c63f22276672d87decebd23770592e9306fad9f/crates/tla-sany/src/resolve.rs#L66-L76)) that tries `<project>/tlasm_modules/<Name>.tla`, with the project found by walking up from the spec's directory to the one that holds `tlasm.json`. It would return the same origin as a module beside the spec. Nothing else in the file needs to change.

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
manyan -backend taehoon-tla-rs Spec
```

I ran this with a `manyan` built from the branch of soasme/manyan#2086, which prints `manyan version 0.39.1`, and taehoon-tla-rs 0.0.2 from registry release 20261231.3. Manyan exited 0 and taehoon-tla-rs printed `Model checking completed. No error has been found.`. With `tlasm_modules/` removed, the same command exits 150 and taehoon-tla-rs prints `Cannot find source file for module Quorum imported in module Spec.`. Manyan passes `--lib DIR`. The change asked for would make the last line work as `taehoon-tla-rs ... Spec` with no option.

## Links

- [tests/tlasm-conformance/](https://github.com/soasme/manyan/tree/main/tests/tlasm-conformance), the conformance suite. Level 1 needs none of it.
- [specs/backend-library/](https://github.com/soasme/manyan/tree/main/specs/backend-library), the design spec of how Manyan hands `tlasm_modules/` to a checker.
- [docs/tlasm-for-checkers.md](https://github.com/soasme/manyan/blob/main/docs/tlasm-for-checkers.md)
