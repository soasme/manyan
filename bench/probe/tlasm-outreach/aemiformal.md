# aemiformal: read modules named in EXTENDS, from tlasm_modules/

tlasm is the package manager for TLA+ modules in [Manyan](https://github.com/soasme/manyan). `manyan -add URL` installs a package such as CommunityModules into a `tlasm_modules/` directory beside the spec, and records it in `tlasm.json` and `tlasm.lock`. If aemiformal looked in that directory, a user could run it directly on a project with installed packages, without Manyan. That is level 1 of [docs/tlasm-for-checkers.md](https://github.com/soasme/manyan/blob/main/docs/tlasm-for-checkers.md), and it is the only level I am asking about.

## How aemiformal finds modules today

It has no library option and no environment variable. `runTLC` takes the spec and the config and nothing else ([`Sources/aformal/AFormalCLI.swift:125-140`](https://github.com/g-cqd/AemiFormal/blob/8978c397418524adfe257e10501c4616738dc58e/Sources/aformal/AFormalCLI.swift#L125-L140), arguments read at [`Sources/aformal/AFormalCLI.swift:133-134`](https://github.com/g-cqd/AemiFormal/blob/8978c397418524adfe257e10501c4616738dc58e/Sources/aformal/AFormalCLI.swift#L133-L134)). The parser accepts `EXTENDS`, but it parses the list of names and throws it away ([`Sources/TLACore/TLAParser.swift:62-64`](https://github.com/g-cqd/AemiFormal/blob/8978c397418524adfe257e10501c4616738dc58e/Sources/TLACore/TLAParser.swift#L62-L64)), so no module is ever read from disk, from any directory.

This is from the source at 1.2.0, commit 8978c3974, which is the build Manyan's registry serves.

## The change

Search `tlasm_modules/` of the spec's project. That is the directory at or above the spec's that holds a `tlasm.json`. It goes after a module beside the spec and after any library directory the user gives, and before the standard modules. The checker only looks for the file `tlasm.json` to find the project root. It does not read it, and it runs no `git`, because the files in `tlasm_modules/` are already fetched.

I know this is bigger than a search-path change, because no code maps a module name to a file today. The first step would be to keep the list at [`Sources/TLACore/TLAParser.swift:62-64`](https://github.com/g-cqd/AemiFormal/blob/8978c397418524adfe257e10501c4616738dc58e/Sources/TLACore/TLAParser.swift#L62-L64) instead of dropping it. Then `<Name>.tla` would be read for each name that is not a module aemiformal already provides, in this order: beside the spec, then `tlasm_modules/` of the project, and the result merged into the `TLAModule` being checked. If you would rather not take on module loading, I would still like to know that, so the docs on my side say so.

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
manyan -backend aemiformal Spec
```

I ran this with a `manyan` built from the branch of soasme/manyan#2086, which prints `manyan version 0.39.1`, and aemiformal 1.2.0 from registry release 20261231.3. Manyan says on standard error that the modules of `tlasm_modules/` are not visible to aemiformal, and runs it anyway. It exited 1 and aemiformal printed `` aformal: evaluation error: undefined identifier `Hole` ``. That is the case this issue is about. With `tlasm_modules/` removed it exits 1 with `` aformal: evaluation error: undefined identifier `Hole` ``.

## Links

- [tests/tlasm-conformance/](https://github.com/soasme/manyan/tree/main/tests/tlasm-conformance), the conformance suite. Level 1 needs none of it.
- [specs/backend-library/](https://github.com/soasme/manyan/tree/main/specs/backend-library), the design spec of how Manyan hands `tlasm_modules/` to a checker.
- [docs/tlasm-for-checkers.md](https://github.com/soasme/manyan/blob/main/docs/tlasm-for-checkers.md)
