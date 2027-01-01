# tlc-static: carry the tlasm_modules/ change from TLC into the build

tlasm is the package manager for TLA+ modules in [Manyan](https://github.com/soasme/manyan). `manyan -add URL` installs a package such as CommunityModules into a `tlasm_modules/` directory beside the spec, and records it in `tlasm.json` and `tlasm.lock`. If tlc-static looked in that directory, a user could run it directly on a project with installed packages, without Manyan. That is level 1 of [docs/tlasm-for-checkers.md](https://github.com/soasme/manyan/blob/main/docs/tlasm-for-checkers.md), and it is the only level I am asking about.

## How tlc-static finds modules today

The repository has no module lookup code of its own. It builds TLC at the `TLA_REV` in the Dockerfile ([`Dockerfile:7`](https://github.com/yashikota/tlc-static/blob/64195d291497e81aec7b6d53f7dd34946e78a2b3/Dockerfile#L7)) with ant ([`ci/build.py:87-91`](https://github.com/yashikota/tlc-static/blob/64195d291497e81aec7b6d53f7dd34946e78a2b3/ci/build.py#L87-L91)) and turns the jar into a native image with entry point `tlc2.TLC` ([`ci/build.py:97-99`](https://github.com/yashikota/tlc-static/blob/64195d291497e81aec7b6d53f7dd34946e78a2b3/ci/build.py#L97-L99)). The README says the standard modules are built in and that CommunityModules jars are not supported ([`README.md:40-41`](https://github.com/yashikota/tlc-static/blob/64195d291497e81aec7b6d53f7dd34946e78a2b3/README.md#L40-L41)). So the lookup is the one in upstream TLC, the `SimpleFilenameToStream` class. In the Try-it below, Manyan passes `-DTLA-Library=` to the native binary and it finds the modules.

This is from the source at 2026.12.24.195643, commit 64195d291, which is the build Manyan's registry serves.

## The change

Nothing to change in this repository for now. If TLC itself gains a `tlasm_modules/` locator, as I am asking of TLC itself, the next `TLA_REV` bump brings it in. If that takes long, a patch applied to the checkout before the ant step in `ci/build.py` would be the other way. I would like to know which you prefer.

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
manyan -backend tlc-static Spec
```

I ran this with a `manyan` built from the branch of soasme/manyan#2086, which prints `manyan version 0.39.1`, and tlc-static 2026.12.24.195643 from registry release 20261231.3. Manyan exited 0 and tlc-static printed `Model checking completed. No error has been found.`. With `tlasm_modules/` removed, the same command exits 150 and tlc-static prints `Cannot find source file for module Quorum imported in module Spec.`. Manyan passes `-DTLA-Library=` with the directory. The change asked for would make the last line work as `tlc-static ... Spec` with no option.

## Links

- [tests/tlasm-conformance/](https://github.com/soasme/manyan/tree/main/tests/tlasm-conformance), the conformance suite. Level 1 needs none of it.
- [specs/backend-library/](https://github.com/soasme/manyan/tree/main/specs/backend-library), the design spec of how Manyan hands `tlasm_modules/` to a checker.
- [docs/tlasm-for-checkers.md](https://github.com/soasme/manyan/blob/main/docs/tlasm-for-checkers.md)
