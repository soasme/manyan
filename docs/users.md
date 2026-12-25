# Who uses Manyan

Projects that run Manyan, and how. Each entry says only what its own
repository shows.

## Specular

[Specular](https://github.com/specular-org/Specular) finds bugs in
concurrent and distributed system code. It uses coding agents to write TLA⁺
specs of the target system and model-checks them
([README](https://github.com/specular-org/Specular#readme)). Specular can
check with Manyan: `specular run mysys --artifact=/path/to/repo
--checker=manyan`, and it installs Manyan as a dependency
([Usage](https://github.com/specular-org/Specular/blob/main/docs/Usage.md#manyan)).

## tla-py

[tla-py](https://github.com/theexperiencecompany/tla-py) checks Python
models by translating them to TLA⁺. TLC checks the translation by default.
Manyan checks it where there is no Java, and `--engine manyan` picks it where
there is. Install it with `pip install "tla-python[manyan]"`
([CLI options](https://github.com/theexperiencecompany/tla-py/blob/main/docs/cli.md)).

## Tanny

[Tanny](https://github.com/soasme/tanny) checks Python's temporal typing. It
reads the declarations in Python source, translates each model to TLA⁺, and
checks it with Manyan in its own process, through the `manyan` crate. It maps
Manyan's result back to a trace in Python names
([architecture](https://github.com/soasme/tanny/blob/main/docs/architecture.md)).

## Temporal Typing

[Temporal Typing](https://github.com/soasme/temporal-typing) writes the
verdict semantics of its declarations as a TLA⁺ spec, and its test suite has
Manyan check that spec (`make tla`). Its declarations are checked by Tanny,
which is built on Manyan.

## FuzzTLA

[FuzzTLA](https://github.com/tlaplus/model-checker-hardening) fuzzes TLA⁺
model checkers against TLC and keeps a record of what it finds in each one.
Manyan is one of the checkers it runs, and its findings are in
[findings/manyan](https://github.com/tlaplus/model-checker-hardening/tree/main/findings/manyan).
A line for the CI test.
