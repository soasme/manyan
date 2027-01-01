# tla-ts: search tlasm_modules/ when resolving EXTENDS

tlasm is the package manager for TLA+ modules in [Manyan](https://github.com/soasme/manyan). `manyan -add URL` installs a package such as CommunityModules into a `tlasm_modules/` directory beside the spec, and records it in `tlasm.json` and `tlasm.lock`. If tla-ts looked in that directory, a user could run it directly on a project with installed packages, without Manyan. That is level 1 of [docs/tlasm-for-checkers.md](https://github.com/soasme/manyan/blob/main/docs/tlasm-for-checkers.md), and it is the only level I am asking about.

## How tla-ts finds modules today

It has no flag of its own. `-DTLA-Library=a:b` is read when the command line has the `java ... tlc2.TLC` form ([`packages/tla-ts/src/cli/java-launch.ts:23-24`](https://github.com/aidenybai/tla-ts/blob/633b68c5d81229291b8bdc3a789d69e9afbbefa4/packages/tla-ts/src/cli/java-launch.ts#L23-L24)). `tlc.ts` builds the directory list from the user directory, the spec's own directory for a relative path, and those libraries ([`packages/tla-ts/src/cli/tlc.ts:374-379`](https://github.com/aidenybai/tla-ts/blob/633b68c5d81229291b8bdc3a789d69e9afbbefa4/packages/tla-ts/src/cli/tlc.ts#L374-L379)). `findModule` ([`packages/tla-ts/src/cli/shared.ts:104-112`](https://github.com/aidenybai/tla-ts/blob/633b68c5d81229291b8bdc3a789d69e9afbbefa4/packages/tla-ts/src/cli/shared.ts#L104-L112)) returns the first `<dir>/<Name>.tla` that exists, and only then falls back to the standard modules.

This is from the source at 0.0.37, commit 633b68c5d, which is the build Manyan's registry serves.

## The change

Search `tlasm_modules/` of the spec's project. That is the directory at or above the spec's that holds a `tlasm.json`. It goes after a module beside the spec and after any library directory the user gives, and before the standard modules. The checker only looks for the file `tlasm.json` to find the project root. It does not read it, and it runs no `git`, because the files in `tlasm_modules/` are already fetched.

In `tlc.ts`, append the `tlasm_modules/` directory of the spec's project to `libraries` after `...java.libraries` ([`packages/tla-ts/src/cli/tlc.ts:374-379`](https://github.com/aidenybai/tla-ts/blob/633b68c5d81229291b8bdc3a789d69e9afbbefa4/packages/tla-ts/src/cli/tlc.ts#L374-L379)). The standard-module fallback is inside `findModule`, so it stays last. The XML exporter builds its own list ([`packages/tla-ts/src/cli/xml-exporter.ts:134`](https://github.com/aidenybai/tla-ts/blob/633b68c5d81229291b8bdc3a789d69e9afbbefa4/packages/tla-ts/src/cli/xml-exporter.ts#L134)) and would need the same line.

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
manyan -backend tla-ts Spec
```

I ran this with a `manyan` built from the branch of soasme/manyan#2086, which prints `manyan version 0.39.1`, and tla-ts 0.0.37 from registry release 20261231.3. Manyan exited 0 and tla-ts printed `Model checking completed. No error has been found.`. With `tlasm_modules/` removed, the same command exits 150 and tla-ts prints `Cannot find source file for module Quorum imported in module Spec.`. Manyan passes `-DTLA-Library=` with the directory. The change asked for would make the last line work as `tla-ts ... Spec` with no option.

## Links

- [tests/tlasm-conformance/](https://github.com/soasme/manyan/tree/main/tests/tlasm-conformance), the conformance suite. Level 1 needs none of it.
- [specs/backend-library/](https://github.com/soasme/manyan/tree/main/specs/backend-library), the design spec of how Manyan hands `tlasm_modules/` to a checker.
- [docs/tlasm-for-checkers.md](https://github.com/soasme/manyan/blob/main/docs/tlasm-for-checkers.md)
