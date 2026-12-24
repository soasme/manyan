"""manyan-pyspec SPEC.py: check a spec and print the result in its own names."""

import os
import sys
from pathlib import Path

import manyan

from manyan_pyspec import SpecError, check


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


def main() -> int:
    if len(sys.argv) != 2:
        print("usage: manyan-pyspec SPEC.py", file=sys.stderr)
        return 2
    path = sys.argv[1]
    try:
        run = check(Path(path).read_text(encoding="utf-8"))
    except SpecError as e:
        print(f"{path}:{e}", file=sys.stderr)
        return 1
    except OSError as e:
        print(e, file=sys.stderr)
        return 1
    print(report(path, run))
    return run.status


if __name__ == "__main__":
    sys.exit(main())
