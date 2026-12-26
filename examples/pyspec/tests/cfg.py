"""What a .cfg file states and what a model() of models.py states, in one form to compare."""

import ast
import re

from manyan_pyspec import LISTS, STATEMENTS, tla_name

SECTIONS = {"CONSTANT": "constants", "CONSTANTS": "constants", "CHECK_DEADLOCK": "check_deadlock",
            "INVARIANTS": "invariants", "PROPERTIES": "properties", "CONSTRAINTS": "constraints",
            "ACTION_CONSTRAINTS": "action_constraints", **STATEMENTS, **LISTS}


def stated_by_cfg(text: str) -> dict:
    text = re.sub(r"\(\*.*?\*\)|\\\*[^\n]*", " ", text, flags=re.S)
    tokens = re.findall(r'<-|"[^"]*"|-?\d+|\w+|\S', text)
    found: dict = {}
    section = ""

    def value():
        t = tokens.pop(0)
        if t == "{":
            elements = []
            while tokens[0] != "}":
                elements.append(value())
                if tokens[0] == ",":
                    tokens.pop(0)
            tokens.pop(0)
            return frozenset(elements)
        if t.startswith('"'):
            return ("string", t[1:-1])
        if re.fullmatch(r"-?\d+", t):
            return int(t)
        if t in ("TRUE", "FALSE"):
            return t == "TRUE"
        return ("model", t)

    while tokens:
        t = tokens.pop(0)
        if t in SECTIONS:
            section = SECTIONS[t]
        elif section == "constants":
            operator = tokens.pop(0)
            if operator == "<-":
                into, by = found.setdefault("replace", {}), tokens.pop(0)
                if by == "[":  # <-[Module]
                    module, _, by = tokens.pop(0), tokens.pop(0), tokens.pop(0)
                    into = into.setdefault(module, {})
                into[t] = by
            else:
                assert operator == "=", f"a cfg form this reads not: {t} {operator}"
                if tokens[0] == "[":  # `c = [Module]v`, which a port says in its instance() of the module
                    del tokens[:4]
                else:
                    found.setdefault("constants", {})[t] = value()
        elif section == "check_deadlock":
            found[section] = t == "TRUE"
        elif section in LISTS.values():
            found.setdefault(section, []).append(t)
        else:
            assert section, t
            found[section] = t
    # `r1 = r1` beside `Replicas = {r1}` only declares the model value r1
    constants = found.get("constants", {})
    elements = {v for values in map(nested, constants.values()) for v in values}
    for name in [n for n, v in constants.items() if v == ("model", n) and v in elements]:
        del constants[name]
    return found


def nested(value) -> list:
    """Every value inside a set value."""
    if not isinstance(value, frozenset):
        return []
    return [v for element in value for v in (element, *nested(element))]


def stated_by_model(model: dict[str, ast.expr]) -> dict:
    def value(e: ast.expr):
        match e:
            case ast.Set(elts=elements):
                return frozenset(value(x) for x in elements)
            case ast.Call(func=ast.Name(id="set")):
                return frozenset()
            case ast.Call(func=ast.Name(id="ModelValue"), args=[ast.Constant(value=name)]):
                return ("model", name)
            case ast.Constant(value=str(s)):
                return ("string", s)
        return ast.literal_eval(e)

    found: dict = {}
    for field, e in model.items():
        if field == "module":
            continue
        if field == "constants":
            assert isinstance(e, ast.Dict)
            found[field] = {tla_name(ast.literal_eval(k)): value(v)  # ty: ignore[invalid-argument-type]
                            for k, v in zip(e.keys, e.values)}
        elif field == "replace":
            found[field] = {tla_name(k): {tla_name(c): tla_name(d) for c, d in v.items()} if isinstance(v, dict)
                            else tla_name(v) for k, v in ast.literal_eval(e).items()}
        elif field == "check_deadlock":
            found[field] = ast.literal_eval(e)
        elif field in LISTS.values():
            found[field] = [tla_name(n) for n in ast.literal_eval(e)]
        else:
            found[field] = tla_name(ast.literal_eval(e))
    return found
