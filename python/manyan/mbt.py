"""Model-based testing: tests of a system generated from its TLA+ spec.

A Model is the spec loaded in this process, stepped from Python. Offline,
sample gives the shortest behaviors to states a test predicate holds in,
as Modelator's sample does, and simulate random ones, as Quint's run does;
to_itf writes one as ITF with Quint's mbt::actionTaken and mbt::nondetPicks,
and replay runs one on the system through a driver. Online, walk steps the
spec and the system together, the system choosing among the successors
the spec allows, as Apalache's interactive testing does."""
import ctypes
import json
import os
import random
from collections import deque
from dataclasses import dataclass, field
from typing import Callable, Optional, Union

import manyan
from manyan import Function, Printed, value


@dataclass(frozen=True)
class Step:
    """A state of a behavior, with the step into it."""
    state: Function                                   # each variable's value
    action: Optional[str] = None                      # the action into it; None for an initial state
    parameters: Function = field(default_factory=Function)   # its parameters' values, as Ask(p)'s p
    violated: tuple = ()                              # the invariants it violates
    id: int = -1                                      # its id in the Model that found it; -1 for none


class Mismatch(AssertionError):
    """The system did not do what the spec allows."""


def _steps(answer):
    r = json.loads(answer)
    if isinstance(r, dict):
        raise ValueError(r["error"])
    return [Step(value(s["state"]), s.get("action"), value(s.get("parameters", {})), tuple(s.get("violated", ())), s["id"])
            for s in r]


class Model:
    """The model of spec (a path, with or without .tla), loaded in this
    process to step: options are check()'s. The library holds one model: a
    check or another Model ends it. Raises RuntimeError, holding what the
    library printed, where the model does not load."""

    def __init__(self, spec, **options):
        keep = []
        o = manyan._options("Model", spec, options, keep)
        with manyan._lock:
            lib = manyan._load()
            manyan._generation += 1
            self._generation = manyan._generation
            status, self.output = manyan._held(lambda: lib.manyan_explore(ctypes.byref(o)))
        if status:
            raise RuntimeError(f"manyan: the model does not load (exit {status}):\n{self.output}")

    def _ask(self, call):
        with manyan._lock:
            if manyan._generation != self._generation:
                raise RuntimeError("manyan: a check or another Model ended this model")
            answer, printed = manyan._held(lambda: call(manyan._lib))
            self.output += printed
            return answer.decode()

    def initial(self):
        """The initial states, each found anew."""
        return _steps(self._ask(lambda lib: lib.manyan_initial()))

    def next(self, step: Step):
        """The successors of step, a state this model found, each found anew."""
        return _steps(self._ask(lambda lib: lib.manyan_next(step.id)))

    def eval(self, step: Step, expr: str):
        """The value of expr, an expression of the root module, in step."""
        r = json.loads(self._ask(lambda lib: lib.manyan_eval(step.id, expr.encode())))
        if isinstance(r, dict) and "error" in r and len(r) == 1:
            raise ValueError(r["error"])
        return value(r)

    def _holds(self, test):
        if callable(test):
            return test
        return lambda step: self.eval(step, test) is True

    def sample(self, test: Union[str, Callable[[Step], bool]], n=1, depth=None):
        """Up to n behaviors, each a list of Steps, to n states where test
        holds, the nearest first: shortest, as a search finds them. test is
        an expression of the root module or a function of a Step. depth
        bounds their states. The search goes no further than a state where
        test holds, so one reached only through another is not found."""
        holds, found, seen = self._holds(test), [], set()
        queue = deque([s] for s in self.initial())
        while queue and len(found) < n:
            behavior = queue.popleft()
            last = behavior[-1]
            if last.state in seen:
                continue
            seen.add(last.state)
            if holds(last):
                found.append(behavior)
                continue
            if depth is None or len(behavior) < depth:
                queue.extend(behavior + [s] for s in self.next(last) if s.state not in seen)
        return found

    def simulate(self, n=1, depth=10, seed=None):
        """n random behaviors of up to depth states, each step drawn among
        the successors; one ends where its last state has none."""
        rng = random.Random(seed)
        behaviors = []
        for _ in range(n):
            steps = self.initial()
            behavior = [rng.choice(steps)] if steps else []
            while behavior and len(behavior) < depth:
                steps = self.next(behavior[-1])
                if not steps:
                    break
                behavior.append(rng.choice(steps))
            behaviors.append(behavior)
        return behaviors

    def walk(self, driver, depth=10, seed=None):
        """Online testing: from an initial state the driver's state() shows
        (any, without one), up to depth states, each step an action the spec
        allows, drawn at random, done by the driver, then among the states
        it may reach the ones the driver's state() shows. Returns the
        behavior; raises Mismatch where no state the spec allows is the
        system's."""
        rng = random.Random(seed)
        initial = self.initial()
        if hasattr(driver, "init"):
            driver.init()
        behavior = [_observed(driver, initial, "initial state")]
        while len(behavior) < depth:
            steps = self.next(behavior[-1])
            if not steps:
                break
            choice = rng.choice(steps)
            _act(driver, choice)
            behavior.append(_observed(driver, [s for s in steps if (s.action, s.parameters) == (choice.action, choice.parameters)],
                                      f"step {len(behavior)}, {choice.action}"))
        return behavior


def _matches(step, seen):
    return all(step.state.get(k) == v for k, v in seen.items())


def _observed(driver, steps, where):
    """The first of steps whose state the driver's state() shows; without state(), the first."""
    if not hasattr(driver, "state"):
        return steps[0]
    seen = _system(driver.state())
    fits = [s for s in steps if _matches(s, seen)]
    if not fits:
        raise Mismatch(f"{where}: the system's state {seen} is none the spec allows: {[dict(s.state) for s in steps]}")
    return fits[0]


def _system(x):
    """A value the system shows, as the spec's are: a list a tuple, a set a frozenset, a dict a Function."""
    if isinstance(x, (list, tuple)):
        return tuple(_system(e) for e in x)
    if isinstance(x, (set, frozenset)):
        return frozenset(_system(e) for e in x)
    if isinstance(x, dict):
        return Function((_system(k), _system(v)) for k, v in x.items())
    return x


def _act(driver, step):
    """The driver does step's action: its method of that name, with the
    action's parameters as keyword arguments, or else its step(action,
    parameters)."""
    method = getattr(driver, step.action, None) if step.action else None
    if method:
        method(**step.parameters)
    else:
        driver.step(step.action, step.parameters)


def replay(behavior, driver):
    """Offline testing: the driver does each step of behavior (a list of
    Steps, from sample, simulate or from_itf) after the first, by _act;
    after each, and first after its init(), its state(), if it has one,
    must show what the step's state has. Raises Mismatch where not."""
    if hasattr(driver, "init"):
        driver.init()
    for i, step in enumerate(behavior):
        if i:
            _act(driver, step)
        if hasattr(driver, "state"):
            seen = _system(driver.state())
            if not _matches(step, seen):
                raise Mismatch(f"state {i + 1}{', after ' + step.action if step.action else ''}: the system's {seen}, the spec's {dict(step.state)}")


def _itf(x):
    if isinstance(x, bool) or isinstance(x, str):
        return x
    if isinstance(x, int):
        return {"#bigint": str(x)}
    if isinstance(x, tuple):
        return [_itf(e) for e in x]
    if isinstance(x, frozenset):
        return {"#set": [_itf(e) for e in x]}
    if isinstance(x, Printed):
        return {"#unserializable": str(x)}
    if isinstance(x, dict) and all(isinstance(k, str) for k in x):
        return {k: _itf(v) for k, v in x.items()}
    if isinstance(x, dict):
        return {"#map": [[_itf(k), _itf(v)] for k, v in x.items()]}
    raise TypeError(f"no ITF for {x!r}")


def to_itf(behavior):
    """behavior in the Informal Trace Format, as Apalache and Quint write
    it, with Quint's mbt::actionTaken ("init" for the first) and
    mbt::nondetPicks, the action's parameters: a dict for json.dump."""
    names = sorted({k for s in behavior for k in s.state})
    states = [{"#meta": {"index": i}, "mbt::actionTaken": s.action or "init",
               "mbt::nondetPicks": _itf(s.parameters), **_itf(s.state)} for i, s in enumerate(behavior)]
    return {"#meta": {"format": "ITF", "format-description": "https://apalache-mc.org/docs/adr/015adr-trace.html",
                      "description": "Created by Manyan"}, "vars": names, "states": states}


def _from(x):
    if isinstance(x, list):
        return tuple(_from(e) for e in x)
    if not isinstance(x, dict):
        return x
    if "#bigint" in x:
        return int(x["#bigint"])
    if "#tup" in x:
        return tuple(_from(e) for e in x["#tup"])
    if "#set" in x:
        return frozenset(_from(e) for e in x["#set"])
    if "#map" in x:
        return Function((_from(k), _from(v)) for k, v in x["#map"])
    if "#unserializable" in x:
        return Printed(x["#unserializable"])
    return Function((k, _from(v)) for k, v in x.items())


def from_itf(trace):
    """The behavior an ITF trace (a dict, as json.load gives it, or a path)
    holds, a list of Steps, its actions Quint's mbt::actionTaken."""
    if isinstance(trace, (str, os.PathLike)):
        with open(trace, encoding="utf-8") as f:
            trace = json.load(f)
    behavior = []
    for i, s in enumerate(trace["states"]):
        action = s.get("mbt::actionTaken")
        behavior.append(Step(Function((k, _from(v)) for k, v in s.items() if not k.startswith("#") and not k.startswith("mbt::")),
                             None if i == 0 or action == "init" else action, _from(s.get("mbt::nondetPicks", {})) or Function()))
    return behavior
