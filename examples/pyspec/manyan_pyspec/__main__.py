"""manyan-pyspec SPEC.py: check a spec and print the result in its own names."""

import os
import subprocess
import sys
from pathlib import Path

import manyan

from manyan_pyspec import SpecError, check, model_of
from manyan_pyspec.binary import executable, program


def show(value) -> str:
    """A TLA+ value in the spec's syntax."""
    if isinstance(value, frozenset):
        return "{" + ", ".join(sorted(map(show, value))) + "}" if value else "set()"
    if isinstance(value, tuple):
        return "(" + ", ".join(map(show, value)) + ("," if len(value) == 1 else "") + ")"
    if isinstance(value, dict):
        return "{" + ", ".join(f"{show(k)}: {show(v)}" for k, v in value.items()) + "}"
    if isinstance(value, str):
        return f'"{value}"'
    return str(value)


def report(path: str, run: manyan.Run) -> str:
    result = run.result
    first = "No error." if run.status == 0 else (run.error or run.output).strip()
    if run.at:
        first = f"{path}:{run.at[1]}:{run.at[2]}: {first}"
    out = [first]
    if result is None:
        return first
    for n, (state, action) in enumerate(zip(result.states, result.actions), 1):
        step = action["name"]
        if "context" in action:
            step += "(" + ", ".join(show(action["context"][p]) for p in action["parameters"]) + ")"
        line = action["location"]["beginLine"]
        out.append(f"\nState {n}: {step}" + (f", line {line}" if n > 1 else ""))
        out += [f"  {name} = {show(v)}" for name, v in state.items()]
    if result.loop:
        stutters = result.loop == len(result.states)
        out.append("\nThen nothing changes, forever." if stutters else f"\nThen back to state {result.loop}, forever.")
    if result.distinct is not None:
        out.append(f"\n{result.generated} states generated, {result.distinct} distinct, depth {result.depth}.")
    return "\n".join(out)


# Beside a built Manyan checkout there is no installed library: MANYAN_LIB names it.
if "MANYAN_LIB" in os.environ:
    setattr(manyan, "find_manyan_lib", lambda: os.environ["MANYAN_LIB"])


USAGE = """usage: manyan-pyspec SPEC.py
       manyan-pyspec build SPEC.py -o OUT
       manyan-pyspec build DIR NAME -o OUT    the model NAME of DIR/models.py"""


def build_binary(args: list[str]) -> int:
    match args:
        case [spec, "-o", out]:
            path, model = Path(spec), None
        case [directory, name, "-o", out]:
            path, model = model_of(Path(directory), name)
        case _:
            print(USAGE, file=sys.stderr)
            return 2
    executable(program(path, model), Path(out))
    return 0


def main() -> int:
    args = sys.argv[1:]
    if not args or (args[0] != "build" and len(args) != 1):
        print(USAGE, file=sys.stderr)
        return 2
    try:
        if args[0] == "build":
            return build_binary(args[1:])
        run = check(Path(args[0]).read_text(encoding="utf-8"), Path(args[0]))
    except (SpecError, OSError) as e:
        print(e, file=sys.stderr)
        return 1
    except subprocess.CalledProcessError as e:
        print(f"{e.cmd[0]} failed", file=sys.stderr)
        return 1
    print(report(args[0], run))
    return run.status


if __name__ == "__main__":
    sys.exit(main())
