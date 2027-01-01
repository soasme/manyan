# tlc-rs: search tlasm_modules/ for EXTENDS modules

tlasm is the package manager for TLA+ modules in [Manyan](https://github.com/soasme/manyan). `manyan -add URL` installs a package such as CommunityModules into a `tlasm_modules/` directory beside the spec, and records it in `tlasm.json` and `tlasm.lock`. If tlc-rs looked in that directory, a user could run it directly on a project with installed packages, without Manyan. That is level 1 of [docs/tlasm-for-checkers.md](https://github.com/soasme/manyan/blob/main/docs/tlasm-for-checkers.md), and it is the only level I am asking about.

## How tlc-rs finds modules today

It takes the variable `TLA_LIBRARY`, a path list, and the options `-I`, `--lib` and `-DTLA-Library=` ([`tla-cli/src/options/library.rs:3-16`](https://github.com/samuraisatoshi/tlc-rs/blob/140c07d165c4c4279c2a70f3eafc8505c2cc16c9/tla-cli/src/options/library.rs#L3-L16), [`tla-cli/src/options/library.rs:18-54`](https://github.com/samuraisatoshi/tlc-rs/blob/140c07d165c4c4279c2a70f3eafc8505c2cc16c9/tla-cli/src/options/library.rs#L18-L54)). The lookup is `Spec::create_named_input_stream` ([`tla-sema/src/spec/resolve.rs:22-100`](https://github.com/samuraisatoshi/tlc-rs/blob/140c07d165c4c4279c2a70f3eafc8505c2cc16c9/tla-sema/src/spec/resolve.rs#L22-L100)). It tries the root spec's directory, then the library directories ([`tla-sema/src/spec/resolve.rs:53-67`](https://github.com/samuraisatoshi/tlc-rs/blob/140c07d165c4c4279c2a70f3eafc8505c2cc16c9/tla-sema/src/spec/resolve.rs#L53-L67)), then the embedded standard modules ([`tla-sema/src/spec/resolve.rs:68-79`](https://github.com/samuraisatoshi/tlc-rs/blob/140c07d165c4c4279c2a70f3eafc8505c2cc16c9/tla-sema/src/spec/resolve.rs#L68-L79)), then a module extracted from the root file's own text.

This is from the source at 0.9.1, commit 140c07d16, which is the build Manyan's registry serves.

## The change

Search `tlasm_modules/` of the spec's project. That is the directory at or above the spec's that holds a `tlasm.json`. It goes after a module beside the spec and after any library directory the user gives, and before the standard modules. The checker only looks for the file `tlasm.json` to find the project root. It does not read it, and it runs no `git`, because the files in `tlasm_modules/` are already fetched.

In `create_named_input_stream`, add a step between the library loop and the standard-module step ([`tla-sema/src/spec/resolve.rs:53-67`](https://github.com/samuraisatoshi/tlc-rs/blob/140c07d165c4c4279c2a70f3eafc8505c2cc16c9/tla-sema/src/spec/resolve.rs#L53-L67), [`tla-sema/src/spec/resolve.rs:68-79`](https://github.com/samuraisatoshi/tlc-rs/blob/140c07d165c4c4279c2a70f3eafc8505c2cc16c9/tla-sema/src/spec/resolve.rs#L68-L79)) that tries `<project>/tlasm_modules/<Name>.tla`. The project is found by walking up from `config.user_dir` to the directory that holds `tlasm.json`. The TLC path and the SANY path both end in this function, so one change covers both.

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
manyan -backend tlc-rs Spec
```

I ran this with a `manyan` built from the branch of soasme/manyan#2086, which prints `manyan version 0.39.1`, and tlc-rs 0.9.1 from registry release 20261231.3. Manyan exited 0 and tlc-rs printed `Model checking completed. No error has been found.`. With `tlasm_modules/` removed, the same command exits 150 and tlc-rs prints `Cannot find source file for module Quorum imported in module Spec.`. Manyan sets `TLA_LIBRARY` to the directory. The change asked for would make the last line work as `tlc-rs ... Spec` with no option.

## Links

- [tests/tlasm-conformance/](https://github.com/soasme/manyan/tree/main/tests/tlasm-conformance), the conformance suite. Level 1 needs none of it.
- [specs/backend-library/](https://github.com/soasme/manyan/tree/main/specs/backend-library), the design spec of how Manyan hands `tlasm_modules/` to a checker.
- [docs/tlasm-for-checkers.md](https://github.com/soasme/manyan/blob/main/docs/tlasm-for-checkers.md)
