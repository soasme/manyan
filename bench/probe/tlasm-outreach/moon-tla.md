# moon-tla: search tlasm_modules/ for EXTENDS modules

tlasm is the package manager for TLA+ modules in [Manyan](https://github.com/soasme/manyan). `manyan -add URL` installs a package such as CommunityModules into a `tlasm_modules/` directory beside the spec, and records it in `tlasm.json` and `tlasm.lock`. If moon-tla looked in that directory, a user could run it directly on a project with installed packages, without Manyan. That is level 1 of [docs/tlasm-for-checkers.md](https://github.com/soasme/manyan/blob/main/docs/tlasm-for-checkers.md), and it is the only level I am asking about.

## How moon-tla finds modules today

It has no option and no variable. `load_module_dependencies` ([`cmd/main/main.mbt:82-120`](https://github.com/Sam-Hui-dot/moon-tla/blob/cb194a4ab6ab29e92c92d428e4050ab94264dc77/cmd/main/main.mbt#L82-L120)) takes the directory of the root spec ([`cmd/main/main.mbt:101`](https://github.com/Sam-Hui-dot/moon-tla/blob/cb194a4ab6ab29e92c92d428e4050ab94264dc77/cmd/main/main.mbt#L101)), builds `<dir><Name>.tla` and reads it ([`cmd/main/main.mbt:109-113`](https://github.com/Sam-Hui-dot/moon-tla/blob/cb194a4ab6ab29e92c92d428e4050ab94264dc77/cmd/main/main.mbt#L109-L113)). Nothing else is searched. Standard modules are built in. Manyan works around this today by making a scratch directory with a link to each module.

This is from the source at 20261228-gcb194a4, commit cb194a4ab, which is the build Manyan's registry serves.

## The change

Search `tlasm_modules/` of the spec's project. That is the directory at or above the spec's that holds a `tlasm.json`. It goes after a module beside the spec and after any library directory the user gives, and before the standard modules. The checker only looks for the file `tlasm.json` to find the project root. It does not read it, and it runs no `git`, because the files in `tlasm_modules/` are already fetched.

In `load_module_dependencies`, try `<project>/tlasm_modules/<Name>.tla` when the file beside the spec does not exist ([`cmd/main/main.mbt:109-113`](https://github.com/Sam-Hui-dot/moon-tla/blob/cb194a4ab6ab29e92c92d428e4050ab94264dc77/cmd/main/main.mbt#L109-L113)), with the project found by walking up from the spec's directory to the one that holds `tlasm.json`. The lint command calls the same function ([`cmd/main/main.mbt:356`](https://github.com/Sam-Hui-dot/moon-tla/blob/cb194a4ab6ab29e92c92d428e4050ab94264dc77/cmd/main/main.mbt#L356)), so it gets the change too. The file reads there take a path and work on every target, so one edit should do.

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
manyan -backend moon-tla Spec
```

I ran this with a `manyan` built from the branch of soasme/manyan#2086, which prints `manyan version 0.39.1`, and moon-tla 20261228-gcb194a4 from registry release 20261231.3. Manyan exited 0 and moon-tla printed `Status: No errors found (all invariants and properties satisfied)`. With `tlasm_modules/` removed, the same command exits 255 and moon-tla prints `cannot load module 'Quorum' from 'Quorum.tla': OSError("@fs.open(): \"Quorum.tla\": No such file or directory")`. Manyan runs it in a scratch directory that holds links to the spec's files and to the modules of `tlasm_modules/`. The change asked for would make the last line work as `moon-tla ... Spec` with no option.

## Links

- [tests/tlasm-conformance/](https://github.com/soasme/manyan/tree/main/tests/tlasm-conformance), the conformance suite. Level 1 needs none of it.
- [specs/backend-library/](https://github.com/soasme/manyan/tree/main/specs/backend-library), the design spec of how Manyan hands `tlasm_modules/` to a checker.
- [docs/tlasm-for-checkers.md](https://github.com/soasme/manyan/blob/main/docs/tlasm-for-checkers.md)
