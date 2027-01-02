# Manyan

<p align="center"><img src="docs/logo.jpg" alt="Manyan logo: a dragon and a koi in a circle" width="240"></p>

A TLA⁺ toolchain with a fast model checker at its core, compatible with TLC
and Apalache.

- **Check specs** as TLC does, with TLC's output and exit statuses, without a
  JVM. With `-strict`, get TLA⁺'s answer where TLC's differs.
- **Run other checkers** with `manyan -backend`: TLC, Apalache and others,
  pinned per project.
- **Share modules** as packages with tlasm.
- **Prove** with `manyan-sem`, a semantics of TLA⁺ in Lean 4.
- **Embed** it from C, Python, Rust or JavaScript, or try it in the
  [playground](https://manyan.julin.ai/playground/).

The website is [manyan.julin.ai](https://manyan.julin.ai). Manyan is before
1.0, so its commands and APIs can change.

## Install

```sh
curl -fsSL https://manyan.julin.ai/install.sh | sh   # the binary, to ~/.local/bin
pip install manyan            # or: uv tool install manyan
npx @soasme/manyan-cli DieHard  # the binary, through npm (from 0.38.0; only your platform's)
npm install @soasme/manyan    # WebAssembly, for a web page or Node.js
cargo install manyan-cli      # the binary, through cargo (from 0.38.0)
cargo add manyan              # Rust, in process
```

Each [release](https://github.com/soasme/manyan/releases) also has `manyan`
built for macOS, Linux and Windows. To build from source:

```sh
make                          # builds ./manyan; needs a C11 compiler
sudo make install             # the command, the C library and its headers, under /usr/local
# or: make install PREFIX=~/.local
```

## A first check

[`examples/DieHard.tla`](examples/DieHard.tla) asks how to measure 4 gallons
with a 3 gallon jug and a 5 gallon jug. Its invariant `NotSolved` says it
cannot be done, so the counterexample is a solution. In a clone of this
repository, or with that file and
[`DieHard.cfg`](examples/DieHard.cfg) saved in an `examples` folder:

```sh
$ manyan examples/DieHard
manyan version 0.40.3
Finished computing initial states: 1 distinct state generated.
Error: Invariant NotSolved is violated.
Error: The behavior up to this point is:
State 1: <Initial predicate>
/\ big = 0
/\ small = 0

State 2: <Next line 9, col 12 to line 9, col 37 of module DieHard>
/\ big = 5
/\ small = 0
...
```

The exit status is 12, an invariant is violated, as TLC's.

## Pick a path

### Check specs

Manyan reads TLC's modules and `.cfg` files. It checks invariants, action
properties, deadlock and temporal properties under fairness, and it
simulates. Symbolic checking (`-symbolic`) and type checking (`-typecheck`)
follow Apalache and are experimental. [`-lint` and `-fmt`](docs/lint-fmt.md)
check and format a module.

```sh
manyan -workers auto examples/DieHard   # one worker per core
manyan -strict examples/DieHard         # TLA⁺'s answer where TLC's differs
```

Read [the manual](docs/manual.md), [TLA⁺ or TLC](docs/strict.md) for
`-strict`, and [limitations](docs/manual.md#limitations) for what is left out
of TLC.

### Manage checkers

```sh
manyan -backend tlc Spec.tla      # installs the latest TLC on first use
manyan -backend-pin apalache      # writes the version into tlasm.json
```

[Other checkers](docs/backends.md) says which checkers there are, how
versions are chosen and how Manyan's options translate.

### Packages

```sh
manyan -add https://github.com/tlaplus/CommunityModules   # its latest version tag
manyan -sync                                              # install what tlasm.lock pins
```

tlasm takes TLA⁺ modules from git repositories into a project's
`tlasm_modules/`. See [the manual](docs/manual.md#packages-tlasm) and [the
tlasm standard](docs/tlasm.md).

### Proofs

`manyan-sem` is a reference semantics of TLA⁺ written in Lean 4. It follows
*Specifying Systems*, and its evaluation is proved sound against TLAPS's
object logic. Manyan's `-strict` answers as it does. It comes with each
release for Linux (x86-64) and macOS (arm64), or build it with
[elan](https://github.com/leanprover/elan):

```sh
$ lake build                    # .lake/build/bin/manyan-sem, and the proofs
$ echo '{x \in 1..5 : x % 2 = 1}' | .lake/build/bin/manyan-sem
{1, 3, 5}
```

- [Checking a model checker](docs/reference.md) with `manyan-sem`, whether it
  is TLC, Apalache or your own.
- [Manyanlib](docs/manyanlib.md), the same code as a Lean library.
- [`manyan-sem prove`](docs/prove.md),
  experimental, writes a module's theorems and proofs as Lean.

### Python and embedding

```python
import manyan

run = manyan.run(["DieHard"], cwd="examples")
run.status           # 12: an invariant is violated
run.result.violated  # ['NotSolved']
```

- [Python](python/README.md): `run`, `check` in process, and model-based
  tests with `manyan.mbt`.
- [pyspec](examples/pyspec/README.md): an experimental spec language in
  Python syntax, run from a checkout.
- [The C API](docs/manual.md#library), the [Rust crate](crates/manyan/README.md)
  and [JavaScript](javascript/README.md).
- [Writing a frontend](docs/frontend.md): build a model in memory and check
  it with no TLA⁺ text.
- `manyan -mcp` serves the [Model Context Protocol](docs/manual.md#mcp) to an
  agent.

### Playground

[The playground](https://manyan.julin.ai/playground/) checks a spec in your
browser. Nothing to install.

## How it is tested

TLC 1.8.0 and Apalache 0.63.0 are the oracles: the tests' expected outputs
come from them, or say why they differ. `make test` needs Python 3.12 or later.
See
[testing](docs/manual.md#testing), [the standard](docs/standards/tla2.md) that
`manyan` follows, and [the benchmark](docs/benchmark.md) against TLC.

See also [who uses Manyan](docs/users.md) and the [roadmap](docs/roadmap.md).

## The name

Manyan (曼衍, *màn yǎn*, said "mahn-yen") comes from Zhuangzi's Qi Wu Lun
(齐物论): “和之以天倪，因之以曼衍.” It evokes continuous unfolding and
transformation, as of the states of a system.

## Layout

```
manyan.c, manyan.h          the checker library and its C API
manyan-cli.c                the manyan command
manyan-std.c, manyan-std.h  the operators TLC computes in Java, on that API
crates/                     Rust crates (`manyan` and `manyan-sys`) on crates.io
lean/, lakefile.toml        manyan-sem and Manyanlib: TLA⁺'s semantics in Lean 4, with proofs
docs/standards/             the standards Manyan conforms to: the language, its output, type annotations, and the trace event schema
docs/manual.md              how to use Manyan
docs/lint-fmt.md            -lint and -fmt
docs/prove.md               manyan-sem prove: a module's theorems in Lean
docs/backends.md            manyan -backend: other checkers, installed and pinned
docs/manyanlib.md           Manyanlib, the Lean library: using it from a Lean project
docs/reference.md           checking a model checker's output with manyan-sem
docs/std.md                 the standard modules, and writing an operator in C
docs/benchmark.md           Manyan against TLC
docs/fullbench.md           tlaplus/Examples, Manyan against TLC
docs/symbolic-bench.md      tlaplus/Examples, -symbolic against Apalache
docs/apalache-gaps.md       what -symbolic does not do yet that Apalache does
docs/quint-gaps.md          what quint verify and quint run do through TLC or Apalache that Manyan does not yet do
docs/etcd.md                etcd's trace validation, Manyan against TLC
docs/traces.md              checking a running system's traces: emit, validate, run in CI
docs/optimizations.md       what made Manyan fast, and what did not
docs/roadmap.md             where Manyan is going
tests/spec/                 conformance tests, by chapter of the standard
tests/ref/                  manyan-sem's tests
tests/symbolic/, typecheck/ -symbolic's and -typecheck's tests, against Apalache
tests/tla/                  TLA⁺ models of Manyan's algorithms
examples/                   a spec and its configuration to try Manyan on
bench/                      benchmark specs, compare.py (against TLC), quick.sh (two builds)
CHANGELOG.md                what each release changed; releasing is tagging vX.Y.Z
```

## Community

Thanks to everyone who has contributed to Manyan.

<p align="center">
  <a href="https://github.com/soasme/manyan/graphs/contributors">
    <img src="https://contrib.rocks/image?repo=soasme/manyan" alt="Manyan contributors">
  </a>
</p>

<p align="center">
  <a href="https://www.star-history.com/#soasme/manyan&amp;Date">
    <picture>
      <source media="(prefers-color-scheme: dark)" srcset="https://api.star-history.com/svg?repos=soasme/manyan&amp;type=Date&amp;theme=dark">
      <img src="https://api.star-history.com/svg?repos=soasme/manyan&amp;type=Date" alt="Manyan’s GitHub stars over time" width="600">
    </picture>
  </a>
</p>

## License

MIT; see [LICENSE](LICENSE). The Windows build ships Cygwin's
`cygwin1.dll`, which is LGPLv3.
