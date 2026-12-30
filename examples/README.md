# Manyan examples

[Install Manyan](../README.md#install) and run the commands from the repository root.

## Find a solution by breaking an invariant

Can you measure four gallons with a three-gallon jug and a five-gallon jug?
[DieHard.tla](DieHard.tla) defines how to fill, empty and pour.
[DieHard.cfg](DieHard.cfg) asks Manyan to check `NotSolved`, which says
the big jug never holds four gallons.

```sh
manyan examples/DieHard
```

Expect exit status 12. Read the counterexample as instructions for solving
the puzzle. The last state has `big = 4`.

| Try this | Command |
| --- | --- |
| Save the solution as JSON | `manyan -dumpTrace json solution.json examples/DieHard` |
| Try three short random walks | `manyan -simulate num=3 -depth 3 -seed 1 examples/DieHard` |
| Search with two workers | `manyan -workers 2 examples/DieHard` |
| Check with [strict semantics](../docs/strict.md) | `manyan -strict examples/DieHard` |
| Run TLC on the same model (downloads TLC on first use) | `manyan -backend tlc examples/DieHard.tla` |

## Check a recorded trace

Suppose you logged only the big jug. Could it have held 0, then 5, then 2
gallons? [jugs.ndjson](trace/jugs.ndjson) records one observation per line.
Manyan fills in the missing value of `small` at each step.

```sh
manyan -validateTrace examples/trace/jugs.ndjson examples/DieHard
manyan -validateTrace examples/trace/impossible.ndjson -validateReport report.json examples/DieHard
```

The first trace passes. The [second](trace/impossible.ndjson) ends in 3.
With a full big jug and an empty small one, a single pour leaves 2 gallons.
Look for `"stopped_at":3` in `report.json`. The command exits with status 12.

For event logs, see [the lock example](trace/README.md). It maps
OpenTelemetry spans to lock and unlock events, then checks them against a
TLA⁺ spec. The [trace validation guide](../docs/trace-validation.md)
covers both approaches.

## Compare bounded and exhaustive checks

[Counter.tla](Counter.tla) starts at zero and increments by one.
[Counter.cfg](Counter.cfg) asks whether `x < 3` always holds.

```sh
manyan -typecheck examples/Counter
manyan -symbolic -length 2 examples/Counter
manyan -symbolic -length 3 examples/Counter
manyan -dump dot counter examples/Counter
```

The experimental type checker accepts the annotated variable. The symbolic
check passes at two steps and finds `0 → 1 → 2 → 3` at three. The last
command uses the explicit-state checker and writes the graph to
`counter.dot`. Both checks that reach 3 exit with status 12.

## Install a package with tlasm

[React.tla](https://github.com/soasme/React.tla) models React's render,
commit and effect phases. Try its [Toggle component](https://github.com/soasme/React.tla/blob/main/tests/models/Toggle.tla)
in a fresh directory. You need Git and curl.

```sh
(
  cd "$(mktemp -d)" || exit 1
  manyan -add https://github.com/soasme/React.tla
  models=https://raw.githubusercontent.com/soasme/React.tla/main/tests/models
  curl -fsSLO "$models/Toggle.tla"
  curl -fsSLO "$models/Toggle.cfg"
  manyan Toggle.tla
)
```

`Toggle` imports `React` from `tlasm_modules/`. The check passes. Once
effects settle, each mounted child has one live subscription.
In your own project, commit `tlasm.json` and `tlasm.lock`. After cloning,
run `manyan -sync -locked` to restore the [packages](../docs/tlasm.md).

## Build a model in memory

Compare [Counter.tla](Counter.tla) with the same model built through
Manyan's intermediate representation (IR) in [C](ir/counter.c),
[Python](ir/counter.py), [JavaScript](ir/counter.mjs) and
[Rust](../crates/manyan/examples/ir_counter.rs). Each builds the model
directly and finds the same four states.

```sh
python3 -m pip install manyan
python3 examples/ir/counter.py
python3 examples/ir/guards.py
```

[Guards](ir/guards.py) translates a small language of guarded rules to
IR and reports each step against the original source lines.
[pyspec](pyspec/README.md) takes this further. It parses Python syntax
and gives it TLA⁺ semantics. Compare its [jug puzzle](pyspec/specs/diehard.py)
with [DieHard.tla](DieHard.tla). See [Writing a frontend](../docs/frontend.md)
to build your own.

## Step through a model from Python

With the Python package installed, use [model-based testing](../docs/manual.md#model-based-testing)
to see what the jugs can do from the initial state.

```python
from manyan import mbt

model = mbt.Model("examples/DieHard")
[start] = model.initial()
for step in model.next(start):
    print(step.action, step.state)
```

## Projects that embed Manyan

- [Tanny](https://github.com/soasme/tanny) checks Temporal Typing annotations
  in Python. Its [Rust checker](https://github.com/soasme/tanny/blob/main/crates/tanny/src/check.rs)
  turns a trace into source locations.
- [Temporal Game Studio](https://github.com/soasme/TemporalGameStudio)
  builds a game's root module with the [C IR API](https://github.com/soasme/TemporalGameStudio/blob/main/src/engine.c).
  Watch the checker [solve Sokoban](https://temporalgamestudio.julin.ai/sokoban/).
- [Temporal Beat Studio](https://github.com/soasme/TemporalBeatStudio)
  uses the [JavaScript Model API](https://github.com/soasme/TemporalBeatStudio/blob/main/src/song.js)
  to choose a successor state and evaluate what to play at each step.

For an agent, [configure Manyan's MCP server](../docs/manual.md#mcp)
and ask it to generate a shortest test reaching `big = 4` in
`examples/DieHard`. For a proof in Lean, start with
[the first theorem in the proof guide](../docs/prove.md#a-first-proof).
