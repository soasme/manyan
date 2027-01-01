# tla-rs: search tlasm_modules/ for EXTENDS modules

tlasm is the package manager for TLA+ modules in [Manyan](https://github.com/soasme/manyan). `manyan -add URL` installs a package such as CommunityModules into a `tlasm_modules/` directory beside the spec, and records it in `tlasm.json` and `tlasm.lock`. If tla-rs looked in that directory, a user could run it directly on a project with installed packages, without Manyan. That is level 1 of [docs/tlasm-for-checkers.md](https://github.com/soasme/manyan/blob/main/docs/tlasm-for-checkers.md), and it is the only level I am asking about.

## How tla-rs finds modules today

It takes `--library DIR`, repeatable, and `-DTLA-Library=a:b` ([`crates/tla-tools/src/args.rs:48`](https://github.com/bbcvc/tla-rs/blob/eeb29b6e7cf195013e6b4ef19a3a083e58daac65/crates/tla-tools/src/args.rs#L48), [`crates/tla-tools/src/args.rs:134-139`](https://github.com/bbcvc/tla-rs/blob/eeb29b6e7cf195013e6b4ef19a3a083e58daac65/crates/tla-tools/src/args.rs#L134-L139)). `run.rs` builds one `Library` from those directories ([`crates/tla-tools/src/run.rs:146`](https://github.com/bbcvc/tla-rs/blob/eeb29b6e7cf195013e6b4ef19a3a083e58daac65/crates/tla-tools/src/run.rs#L146)). `Library::new` walks each directory recursively and maps file names to paths, first one wins, leaving out standard module names ([`crates/tla-tools-checker/src/load.rs:21-56`](https://github.com/bbcvc/tla-rs/blob/eeb29b6e7cf195013e6b4ef19a3a083e58daac65/crates/tla-tools-checker/src/load.rs#L21-L56)). The loader looks beside the spec first and then in that library ([`crates/tla-tools-checker/src/load.rs:161-166`](https://github.com/bbcvc/tla-rs/blob/eeb29b6e7cf195013e6b4ef19a3a083e58daac65/crates/tla-tools-checker/src/load.rs#L161-L166)). So the order is the spec's directory, then the user's library directories, then the standard modules.

This is from the source at 0.3.0, commit eeb29b6e7, which is the build Manyan's registry serves.

## The change

Search `tlasm_modules/` of the spec's project. That is the directory at or above the spec's that holds a `tlasm.json`. It goes after a module beside the spec and after any library directory the user gives, and before the standard modules. The checker only looks for the file `tlasm.json` to find the project root. It does not read it, and it runs no `git`, because the files in `tlasm_modules/` are already fetched.

At [`crates/tla-tools/src/run.rs:146`](https://github.com/bbcvc/tla-rs/blob/eeb29b6e7cf195013e6b4ef19a3a083e58daac65/crates/tla-tools/src/run.rs#L146), pass the `tlasm_modules/` directory of the spec's project as one more entry after `args.library`. Because the beside-the-spec lookup is separate and the library is first-wins, that gives the order asked for with no other change. The XML export path builds its own `Library` and would need the same line. One thing to be aware of is that the recursive walk reads the whole directory on every run.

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
manyan -backend bbcvc-tla-rs Spec
```

I ran this with a `manyan` built from the branch of soasme/manyan#2086, which prints `manyan version 0.39.1`, and bbcvc-tla-rs 0.3.0 from registry release 20261231.3. Manyan exited 0 and bbcvc-tla-rs printed `Model checking completed. No error has been found.`. With `tlasm_modules/` removed, the same command exits 150 and bbcvc-tla-rs prints `Cannot find source file for module Quorum imported in module Spec.`. Manyan passes `--library DIR`. The change asked for would make the last line work as `bbcvc-tla-rs ... Spec` with no option.

## Links

- [tests/tlasm-conformance/](https://github.com/soasme/manyan/tree/main/tests/tlasm-conformance), the conformance suite. Level 1 needs none of it.
- [specs/backend-library/](https://github.com/soasme/manyan/tree/main/specs/backend-library), the design spec of how Manyan hands `tlasm_modules/` to a checker.
- [docs/tlasm-for-checkers.md](https://github.com/soasme/manyan/blob/main/docs/tlasm-for-checkers.md)
