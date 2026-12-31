# tlasm for checker authors

`manyan -add` puts the modules a spec needs in `tlasm_modules/` beside it.
A checker works with that directory at three levels. The first is all that
`manyan -add` and `manyan -backend X` need. Each level below has a project to
try it on.

## Level 1 (required): search `tlasm_modules/`

When the checker resolves a module name `M`, it looks for `M.tla` in this
order ([tlasm.md](tlasm.md#the-directory)):

1. beside the module that names it;
2. the library directories the user gives it;
3. `tlasm_modules/` of the spec's project: the directory at or above the
   spec's that holds `tlasm.json`;
4. its standard modules.

Nothing else is needed. The checker reads no `tlasm.json` or `tlasm.lock` and
runs no `git`: the files in the directory are the user's, already fetched and
checked.

**Try it.** The package lives in a git repository, here a local one:

```sh
set -e
base=$(mktemp -d) && cd "$base"
git init -q seqs && cd seqs
printf -- '---- MODULE Pairs ----\nPair(a, b) == <<a, b>>\n====\n' > Pairs.tla
git add . && git -c user.name=t -c user.email=t@t commit -qm v1 && git tag v1.0.0
cd .. && mkdir demo && cd demo
cat > Main.tla <<'TLA'
---- MODULE Main ----
EXTENDS Pairs
VARIABLE x
Init == x = Pair(1, 2)
Next == x' = x
Spec == Init /\ [][Next]_x
====
TLA
printf 'SPECIFICATION Spec\n' > Main.cfg
manyan -add "file://$base/seqs"
```

This leaves `tlasm.json`, `tlasm.lock` and `tlasm_modules/Pairs.tla`. Then,
in `demo/`, run the checker on `Main`, from this directory and from another
one (`cd ..; X demo/Main`):

```sh
X Main            # resolves Pairs from tlasm_modules/; no error
mv tlasm_modules tlasm_modules.off
X Main            # must now fail: Pairs not found
```

The same project, after `mv tlasm_modules.off tlasm_modules`, checks with
`manyan -backend X Main` and with `manyan -backend X@VERSION Main`.

## Level 2 (optional): a library-path option

A checker with an option for a library directory (TLC's `-DTLA-Library`, TLAPS's
`-I`) lets a user, or `manyan -backend`, say where the modules are without the
project layout. If the checker has none, level 1 is enough. The option takes a
directory, searched after the module's own and before the standard modules
(order 2 above).

**Try it.** Take the spec and the module out of the project, into a directory
that has no `tlasm.json` above it:

```sh
cd "$base" && mkdir -p other/lib
cp demo/Main.tla demo/Main.cfg other/ && cp demo/tlasm_modules/Pairs.tla other/lib/
X OPTION="$PWD/other/lib" other/Main   # OPTION as the checker spells it
```

must find `Pairs` and report no error; without the option it must fail. Which
option Manyan passes for a checker is in [backends.md](backends.md).

## Level 3 (optional): implement tlasm

A checker that implements `add`, `remove`, `lock` and `sync` reads and writes the
same `tlasm.json`, `tlasm.lock` and `tlasm_modules/` as Manyan, so a project
moves between them. The format is [tlasm-format.md](tlasm-format.md);
each requirement is numbered `[F1]`…. The suite is `tests/tlasm-conformance`
(#1786): `tests/tlasm-conformance/run.sh CLIENT` runs a client against the
cases, with no network, and prints `pass` or `FAIL` for each. Its README says
how to write the `CLIENT` adapter.

## Having the checker listed

`manyan -backend X` installs a checker from a registry. The default is
[tlaplus-mc-standalone](https://github.com/soasme/tlaplus-mc-standalone), which
lists a build for each system with its SHA-256; `-backend X@VERSION` takes
one version. Anyone can serve another registry:
[backend-registry.md](backend-registry.md) is the contract.
