# tlac: search tlasm_modules/ for EXTENDS modules

tlasm is the package manager for TLA+ modules in [Manyan](https://github.com/soasme/manyan). `manyan -add URL` installs a package such as CommunityModules into a `tlasm_modules/` directory beside the spec, and records it in `tlasm.json` and `tlasm.lock`. If tlac looked in that directory, a user could run it directly on a project with installed packages, without Manyan. That is level 1 of [docs/tlasm-for-checkers.md](https://github.com/soasme/manyan/blob/main/docs/tlasm-for-checkers.md), and it is the only level I am asking about.

## How tlac finds modules today

It takes the variable `TLA_LIBRARY`, a path list, and no flag. `tlac.sh` turns it into `-DTLA-Library=` for the Java process ([`tlac.sh:468`](https://github.com/sedited/tlac/blob/32678ceabf143a139000216c48bd2a28e99dd7fd/tlac.sh#L468)), and `Tlac.main` reads the property first and the variable second ([`Tlac.java:1314-1315`](https://github.com/sedited/tlac/blob/32678ceabf143a139000216c48bd2a28e99dd7fd/Tlac.java#L1314-L1315)). The C client reads the variable itself for the daemon path ([`tlac_client.c:1474-1545`](https://github.com/sedited/tlac/blob/32678ceabf143a139000216c48bd2a28e99dd7fd/tlac_client.c#L1474-L1545)). `Tlac.resolver` ([`Tlac.java:900-912`](https://github.com/sedited/tlac/blob/32678ceabf143a139000216c48bd2a28e99dd7fd/Tlac.java#L900-L912)) builds the directory list as the spec's directory, then the library directories, then the standard directory.

This is from the source at 20261228-g32678ce, commit 32678ceab, which is the build Manyan's registry serves.

## The change

Search `tlasm_modules/` of the spec's project. That is the directory at or above the spec's that holds a `tlasm.json`. It goes after a module beside the spec and after any library directory the user gives, and before the standard modules. The checker only looks for the file `tlasm.json` to find the project root. It does not read it, and it runs no `git`, because the files in `tlasm_modules/` are already fetched.

In `Tlac.resolver`, add the `tlasm_modules/` directory of the spec's project after the library directories and before the standard directory ([`Tlac.java:900-912`](https://github.com/sedited/tlac/blob/32678ceabf143a139000216c48bd2a28e99dd7fd/Tlac.java#L900-L912)). The C client hashes the `TLA_LIBRARY` directories into the build-cache key ([`tlac_client.c:1474-1545`](https://github.com/sedited/tlac/blob/32678ceabf143a139000216c48bd2a28e99dd7fd/tlac_client.c#L1474-L1545)) and passes them to the daemon ([`tlac_client.c:1771-1776`](https://github.com/sedited/tlac/blob/32678ceabf143a139000216c48bd2a28e99dd7fd/tlac_client.c#L1771-L1776)). A directory added only in `Tlac.resolver` would not be in the key, and a changed module could give a stale cached build. So the client needs the directory too, in the list it builds there.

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
manyan -backend tlac Spec
```

I ran this with a `manyan` built from the branch of soasme/manyan#2086, which prints `manyan version 0.39.1`, and tlac 20261228-g32678ce from registry release 20261231.3. Manyan exited 0 and tlac printed `Model checking completed. No error has been found.`. With `tlasm_modules/` removed, the same command exits 255 and tlac prints `Spec | refused | failed: util.Assert$TLCRuntimeException: Parsing or semantic analysis failed. | ? | trace 0 states`. Manyan sets `TLA_LIBRARY` to the directory. The change asked for would make the last line work as `tlac ... Spec` with no option.

## Links

- [tests/tlasm-conformance/](https://github.com/soasme/manyan/tree/main/tests/tlasm-conformance), the conformance suite. Level 1 needs none of it.
- [specs/backend-library/](https://github.com/soasme/manyan/tree/main/specs/backend-library), the design spec of how Manyan hands `tlasm_modules/` to a checker.
- [docs/tlasm-for-checkers.md](https://github.com/soasme/manyan/blob/main/docs/tlasm-for-checkers.md)
