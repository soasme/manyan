"""A spec language with Python's syntax and TLA+'s meaning.

A module is parsed with ast and translated to Manyan's IR, and so is each
module it imports. None of it is ever run as Python. A form with no TLA+
meaning is a SpecError at its file, line and column. README.md lists the
forms."""

import ast
import keyword
from collections.abc import Callable
from dataclasses import dataclass
from pathlib import Path

import manyan

HOME = Path(__file__).resolve().parent.parent  # `specs.x` is found from here
PRIME = "_next"  # x_next is x'

# the standard modules, and what a spec calls what they define
STANDARD: dict[str, dict[str, str]] = {
    "Naturals": {"Nat": "Nat"},
    "Integers": {"Nat": "Nat", "Int": "Int"},
    "Sequences": {n: n for n in ("Seq", "Len", "Head", "Tail", "Append", "SubSeq", "SelectSeq")}
    | {"concat": "\\o"},
    "FiniteSets": {n: n for n in ("Cardinality", "IsFiniteSet")},
    "TLC": {n: n for n in ("Print", "PrintT", "Assert", "Permutations", "SortSeq", "ToString",
                           "RandomElement", "TLCGet", "TLCSet", "TLCEval", "Any", "JavaTime")}
    | {"maps_to": ":>", "override": "@@"},
    "Bags": {n: n for n in ("IsABag", "BagToSet", "SetToBag", "BagIn", "EmptyBag", "SubBag",
                            "BagOfAll", "BagCardinality", "CopiesIn", "BagUnion")}
    | {"bag_add": "(+)", "bag_remove": "(-)", "bag_within": "\\sqsubseteq"},
    # CommunityModules', which Manyan reads from a directory of TLA-Library: only what a port uses
    "SequencesExt": {"SetToSeq": "SetToSeq"},
    "SVG": {n: n for n in ("SVGElem", "SVGDoc", "SVGSerialize", "Group", "Rect", "Circle", "Line", "Text")},
}
VALUES = {"Nat", "Int", "EmptyBag", "JavaTime"}  # named, not called

# names the language gives a meaning, so a spec cannot define them
RESERVED = {"Variable", "Constant", "WF_vars", "invariant", "temporal", "all", "any", "set",
            "unchanged", "always", "eventually", "leads_to", "WF", "SF", "step", "angle", "enabled",
            "implies", "equiv", "prime", "union", "subsets", "domain", "functions", "records",
            "product", "range", "choose", "case", "instance", "assume", "prior", "BOOLEAN", "STRING"}

ARITHMETIC: dict[type, str] = {ast.Add: "+", ast.Sub: "-", ast.Mult: "*", ast.FloorDiv: "\\div",
                               ast.Mod: "%", ast.Pow: "^"}
ORDER: dict[type, str] = {ast.Lt: "<", ast.LtE: "<=", ast.Gt: ">", ast.GtE: ">="}
EQUALITY: dict[type, int] = {ast.Eq: manyan.IR.EQ, ast.NotEq: manyan.IR.NEQ,
                             ast.In: manyan.IR.IN, ast.NotIn: manyan.IR.NOTIN}


class SpecError(Exception):
    def __init__(self, line: int, col: int, message: str, path: str = ""):
        super().__init__(f"{path}{':' if path else ''}{line}:{col}: {message}")
        self.line, self.col, self.message, self.path = line, col, message, path


def tla_name(name: str) -> str:
    """A name Python keeps for itself takes one `_` here: `in_` is TLA+'s `in`."""
    stem = name.removesuffix("_")
    if stem != name and (stem in RESERVED or keyword.iskeyword(stem) or keyword.issoftkeyword(stem)):
        return stem
    return name


@dataclass(frozen=True)
class Symbol:
    """What a name means: a variable, constant or value is named; an operator
    is called; an instance is read through, as L.Op."""

    kind: str  # variable, constant, value, operator or instance
    module: str = ""  # an instance's module
    arity: int = 0  # an operator's or instance's parameters


def read(path: Path) -> str:
    """A spec's or a models.py's source."""
    try:
        return path.read_text(encoding="utf-8")
    except UnicodeDecodeError as e:
        before = e.object[:e.start].split(b"\n")
        raise SpecError(len(before), len(before[-1].decode()) + 1, "not UTF-8", str(path)) from None


class Module:
    """A spec module: its syntax, and what it exports."""

    def __init__(self, name: str, source: str, path: Path | None):
        self.name, self.path = name, path
        self.shown = str(path) if path else ""
        self.lines = source.encode().split(b"\n")
        try:
            self.tree = ast.parse(source)
        except SyntaxError as e:
            raise SpecError(e.lineno or 1, e.offset or 1, e.msg, self.shown) from None
        except RecursionError:
            raise SpecError(1, 1, "nested too deeply to parse", self.shown) from None
        self.exports: dict[str, Symbol] = {}
        self.standard: dict[str, str] = {}  # the standard operators it sees: its name, TLA+'s
        self.numbers = ""  # "Naturals" or "Integers", as arithmetic needs
        self.extended: list[Module] = []  # those it EXTENDS


class Loader:
    """Every module a spec reaches, each read once."""

    def __init__(self):
        self.modules: dict[str, Module] = {}
        self.loading: list[str] = []

    def error(self, module: Module, at: ast.AST, message: str) -> SpecError:
        return SpecError(getattr(at, "lineno", 1), getattr(at, "col_offset", 0) + 1, message, module.shown)

    def find(self, importer: Module, at: ast.AST, dotted: str) -> Module:
        """The module `dotted` names: beside the importer, or from HOME."""
        relative = Path(*dotted.split("."))
        places = ([importer.path.parent] if importer.path else []) + [HOME]
        for place in places:
            path = (place / relative).with_suffix(".py")
            if path.is_file():
                name = relative.name
                if name in self.loading:
                    raise self.error(importer, at, f"{name} imports itself through {' -> '.join(self.loading)}")
                known = self.modules.get(name)
                if known:
                    if known.path != path:
                        raise self.error(importer, at, f"two modules are named {name}")
                    return known
                if name in STANDARD:
                    raise self.error(importer, at, f"{name} is a standard module's name")
                return self.load(Module(name, read(path), path))
        raise self.error(importer, at, f"there is no module {dotted}")

    def load(self, module: Module) -> Module:
        self.loading.append(module.name)
        for s in module.tree.body:
            match s:
                case ast.ImportFrom(module=str(source), names=names, level=0):
                    if source in STANDARD:
                        module.standard |= {a: t for a, t in STANDARD[source].items()
                                            if any(n.name in (a, "*") for n in names)}
                        if source in ("Naturals", "Integers") and module.numbers != "Integers":
                            module.numbers = source
                    else:
                        other = self.find(module, s, source)
                        module.extended.append(other)
                        module.numbers = max(module.numbers, other.numbers, key=["", "Naturals", "Integers"].index)
                        for alias in names:
                            if alias.name == "*":
                                module.exports |= other.exports
                                module.standard |= other.standard
                            elif alias.name in other.exports:
                                module.exports[alias.name] = other.exports[alias.name]
                            elif alias.name in other.standard:
                                module.standard[alias.name] = other.standard[alias.name]
                case ast.Import(names=names):
                    for alias in names:
                        other = self.find(module, s, alias.name)
                        module.exports[alias.asname or alias.name] = Symbol("instance", other.name)
                case ast.Assign(targets=[ast.Name(id=name)], value=value):
                    match value:
                        case ast.Call(func=ast.Name(id="Constant"), keywords=[_]):
                            module.exports[name] = Symbol("operator")
                        case ast.Call(func=ast.Name(id="Variable" | "Constant" as kind)):
                            module.exports[name] = Symbol(kind.lower())
                        case ast.Call(func=ast.Name(id="instance"), args=[ast.Constant(value=str(source))]):
                            module.exports[name] = Symbol("instance", self.find(module, s, source).name)
                        case _:
                            module.exports[name] = Symbol("value")
                case ast.FunctionDef(name=name, args=args, body=[*_, ast.Return(value=ast.Call(
                        func=ast.Name(id="instance"), args=[ast.Constant(value=str(source))]))]):
                    other = self.find(module, s, source)
                    module.exports[name] = Symbol("instance", other.name, len(args.args))
                case ast.FunctionDef(name=name):
                    module.exports[name] = Symbol("operator")
                case ast.Expr(value=ast.Call(func=ast.Name(id="instance"), args=[ast.Constant(value=str(source))])):
                    other = self.find(module, s, source)
                    module.exports |= other.exports
                    module.numbers = max(module.numbers, other.numbers, key=["", "Naturals", "Integers"].index)
        self.loading.pop()
        self.modules[module.name] = module
        return module


class Translator:
    """One module's units, emitted into the IR."""

    def __init__(self, ir: manyan.IR, loader: Loader, module: Module, root: bool):
        # root: of the module checked, with no model() to name its Init and Next
        self.ir, self.loader, self.module, self.root = ir, loader, module, root
        self.scope: dict[str, Symbol] = {}  # what is defined so far
        self.standard: dict[str, str] = {}  # the spec's name of a standard operator: TLA+'s
        self.local: list[str] = []  # parameters, bound names and LET's, innermost last
        self.operators: set[str] = set()  # those among them that are called
        # Whether its @invariant, @temporal and fairness are the model's: not an instanced module's
        self.checked = True

    def error(self, at: ast.AST, message: str) -> SpecError:
        line, col, _, _ = self.span(at)
        return SpecError(line, col, message, self.module.shown)

    def span(self, at: ast.AST) -> tuple[int, int, int, int]:
        """Where `at` is, as the IR counts: from 1, in characters, the end included.
        ast counts from 0, in bytes, the end excluded."""
        def chars(line: int, offset: int) -> int:
            return len(self.module.lines[line - 1][:offset].decode())

        line, col = getattr(at, "lineno", 1), getattr(at, "col_offset", 0)
        end = getattr(at, "end_lineno", None) or line
        end_col = getattr(at, "end_col_offset", None) or col + 1
        return line, chars(line, col) + 1, end, chars(end, end_col)

    def node(self, at: ast.AST, kind: str, *parts) -> int:
        """ir.kind(*parts), located at `at`. The parts are made already, as
        a location holds for every node made after it."""
        self.ir.locate(*self.span(at))
        made = getattr(self.ir, kind)(*parts)
        if not made:
            raise self.error(at, self.ir.error or "Manyan's IR refused this")
        return made

    def add(self, at: ast.AST, kind: str, *parts) -> None:
        self.ir.add(self.node(at, kind, *parts), 0)

    def new_name(self, at: ast.AST, name: str) -> str:
        if name.endswith(PRIME):
            raise self.error(at, f"{name}: a name ending in {PRIME} means a primed variable")
        if name in RESERVED:
            raise self.error(at, f"{name} already has a meaning here")
        return name

    def declare(self, at: ast.AST, name: str, symbol: Symbol) -> str:
        """A module-level name, and TLA+'s name for it. Manyan takes a second one silently."""
        self.new_name(at, name)
        if name in self.scope or name in self.standard:
            raise self.error(at, f"{name} is declared twice")
        self.scope[name] = symbol
        return tla_name(name)

    # Statements

    def units(self) -> list[tuple[int, str]]:
        """Emit the module, and return what its decorators say of the model."""
        self.ir.module(self.module.name)
        model: list[tuple[int, str]] = []
        fairness: list[tuple[ast.AST, ast.expr]] = []
        for s in self.module.tree.body:
            self.statement = s
            match s:
                case ast.Expr(value=ast.Constant(value=str())):  # a docstring
                    pass
                case ast.ImportFrom(module=str(source), names=names, level=0):
                    self.imports(s, source, names)
                case ast.Import(names=names):
                    for alias in names:
                        name = alias.asname or alias.name
                        if "." in name:
                            raise self.error(s, f"name the instance: import {alias.name} as ...")
                        other = self.module.exports[name].module
                        tla = self.declare(s, name, self.module.exports[name])
                        self.add(s, "instance", tla, [], other, [], [])
                case ast.Assign(targets=[ast.Name(id=name)],
                                value=ast.Call(func=ast.Name(id="Variable"), args=[], keywords=[])):
                    self.add(s, "variable", self.declare(s, name, Symbol("variable")))
                case ast.Assign(targets=[ast.Name(id=name)],
                                value=ast.Call(func=ast.Name(id="Constant"), args=[], keywords=[ast.keyword(
                                    arg="arity", value=ast.Constant(value=int(arity)))])) if arity > 0:
                    self.add(s, "constant", self.declare(s, name, Symbol("operator")), arity)
                case ast.Assign(targets=[ast.Name(id=name)],
                                value=ast.Call(func=ast.Name(id="Constant"), args=args, keywords=[])) \
                        if len(args) <= 1:
                    tla = self.declare(s, name, Symbol("constant"))
                    self.add(s, "constant", tla, 0)
                    if args and self.checked:   # an instanced module's constant is what is put for it
                        self.ir.assign(tla, self.literal(args[0]))
                case ast.Assign(targets=[ast.Name(id=name)],
                                value=ast.Call(func=ast.Name(id="instance")) as call):
                    self.instance(s, name, [], call)
                case ast.Assign(targets=[ast.Name(id=name)], value=value):
                    unit = self.value(s, name, value)
                    self.declare(s, name, Symbol("value"))
                    self.ir.add(unit, 0)
                case ast.FunctionDef():
                    model += self.definition(s)
                case ast.Expr(value=ast.Call(func=ast.Name(id="instance")) as call):
                    self.instance(s, None, [], call)
                case ast.Expr(value=ast.Call(func=ast.Name(id="assume"), args=[p], keywords=[])):
                    self.add(s, "assume", None, self.expr(p))
                case ast.Expr(value=ast.Call(func=ast.Name(id="WF_vars"), args=[action], keywords=[])):
                    fairness.append((s, action))
                case _:
                    raise self.error(s, "this statement has no meaning at a module's top level")
        if fairness and self.checked:
            self.specification(fairness)
            model.append((self.ir.SPECIFICATION, "_Spec"))
        return model

    def imports(self, s: ast.ImportFrom, source: str, names: list[ast.alias]) -> None:
        """from M import a, b is EXTENDS M, with a and b the names used of it."""
        if any(a.asname for a in names):
            raise self.error(s, "EXTENDS renames nothing: import the names as they are")
        if source in STANDARD:
            exports, standard = {}, STANDARD[source]
        else:
            other = self.loader.find(self.module, s, source)
            source, exports, standard = other.name, other.exports, other.standard
        self.ir.extends(source)
        for alias in names:
            for name in [*exports, *standard] if alias.name == "*" else [alias.name]:
                if name in exports:
                    if self.scope.get(name, exports[name]) != exports[name] or name in self.standard:
                        raise self.error(s, f"{name} is declared twice")
                    self.scope[name] = exports[name]
                elif name in standard:
                    if name in self.scope:
                        raise self.error(s, f"{name} is declared twice")
                    self.standard[name] = standard[name]
                else:
                    raise self.error(s, f"{source} has no {name}")

    def instance(self, at: ast.AST, name: str | None, params: list[int], call: ast.Call) -> None:
        """I = instance("M", c=e) is I == INSTANCE M WITH c <- e; without a name, INSTANCE M ..."""
        match call.args:
            case [ast.Constant(value=str(source))]:
                pass
            case _:
                raise self.error(call, 'write instance("Module", constant=expression, ...)')
        other = self.loader.find(self.module, call, source)
        names, values = [], []
        for k in call.keywords:
            if k.arg is None:
                raise self.error(k.value, "a substitution names what it replaces")
            if k.arg not in other.exports:
                raise self.error(k, f"{other.name} declares no {k.arg}")
            names.append(tla_name(k.arg))
            values.append(self.argument(k.value))
        if name is None:
            self.add(at, "instance", None, params, other.name, names, values)
            for exported, symbol in other.exports.items():
                if symbol.kind not in ("variable", "constant"):
                    self.scope[exported] = symbol
        else:
            tla = self.declare(at, name, Symbol("instance", other.name, len(params)))
            self.add(at, "instance", tla, params, other.name, names, values)

    def body(self, s: ast.FunctionDef) -> tuple[list[int], ast.expr]:
        """A definition's body: what it binds for itself (LET), and what it returns."""
        statements = s.body
        if statements and isinstance(statements[0], ast.Expr) and isinstance(statements[0].value, ast.Constant) \
                and isinstance(statements[0].value.value, str):
            statements = statements[1:]
        match statements:
            case [*let, ast.Return(value=ast.expr() as value)]:
                pass
            case _:
                raise self.error(statements[-1] if statements else s, "a definition ends in `return` of an expression")
        units = []
        for b in let:
            match b:
                case ast.Assign(targets=[ast.Name(id=name)], value=v):
                    units.append(self.value(b, name, v))
                    self.bind_local(b, name)
                case ast.FunctionDef(name=name, decorator_list=[]):
                    units += self.operator(b)
                case _:
                    raise self.error(b, "before `return` comes `name = expression` or `def`, as LET has them")
        return units, value

    def bind_local(self, at: ast.AST, name: str, operator: bool = False) -> str:
        """A parameter, bound name or LET's name, for as long as the caller keeps self.local."""
        self.new_name(at, name)
        if name in self.local or name in self.scope or name in self.standard:
            raise self.error(at, f"{name} already means something here, and TLA+ does not let a name hide another")
        self.local.append(name)
        if operator:
            self.operators.add(name)
        return tla_name(name)

    def parameters(self, s: ast.FunctionDef) -> list[int]:
        """The parameters, bound. One the body calls is an operator of that arity."""
        a = s.args
        if a.posonlyargs or a.kwonlyargs or a.vararg or a.kwarg or a.defaults or s.returns \
                or any(p.annotation for p in a.args) or getattr(s, "type_params", None):
            raise self.error(s, "parameters are plain names: no defaults, annotations or *")
        arity = {n.func.id: len(n.args) for n in ast.walk(s)
                 if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.args}
        return [self.node(p, "param", self.bind_local(p, p.arg, p.arg in arity), arity.get(p.arg, 0))
                for p in a.args]

    def operator(self, s: ast.FunctionDef) -> list[int]:
        """def Name(p, q): the units of a definition inside another, bound in it."""
        recursive = any(isinstance(n, ast.Name) and n.id == s.name for b in s.body for n in ast.walk(b))
        units = []
        if recursive:
            self.bind_local(s, s.name, True)
            units.append(self.node(s, "recursive", tla_name(s.name), len(s.args.args)))
        outer = len(self.local)
        parameters = self.parameters(s)
        let, value = self.body(s)
        result = self.expr(value)
        if let:
            result = self.node(value, "let", let, result)
        del self.local[outer:]
        if not recursive:
            self.bind_local(s, s.name, True)
        units.append(self.node(s, "define", tla_name(s.name), parameters, result))
        return units

    def definition(self, s: ast.FunctionDef) -> list[tuple[int, str]]:
        """A module's def, and what its decorators say of the model."""
        match s.body[-1]:
            case ast.Return(value=ast.Call(func=ast.Name(id="instance")) as call):
                if len(s.body) > 1 or s.decorator_list:
                    raise self.error(s, "a parameterized instance is one `return instance(...)`")
                params = self.parameters(s)
                self.instance(s, s.name, params, call)
                self.local.clear()
                return []
        # Manyan refuses Init(p) too, but says no line
        if s.args.args and self.root and s.name in ("Init", "Next"):
            raise self.error(s, "Init and Next take no parameters")
        if s.args.args and s.decorator_list:
            raise self.error(s, "an invariant and a temporal property take no parameters")
        recursive = any(isinstance(n, ast.Name) and n.id == s.name for b in s.body for n in ast.walk(b))
        if recursive:
            name = self.declare(s, s.name, Symbol("operator", arity=len(s.args.args)))
            self.add(s, "recursive", name, len(s.args.args))
        parameters = self.parameters(s)
        let, value = self.body(s)
        result = self.expr(value)
        if let:
            result = self.node(value, "let", let, result)
        self.local.clear()
        self.operators.clear()
        name = tla_name(s.name) if recursive else self.declare(s, s.name, Symbol("operator", arity=len(parameters)))
        self.add(s, "define", name, parameters, result)
        model = []
        for d in s.decorator_list:
            match d:
                case ast.Name(id="invariant"):
                    model.append((self.ir.INVARIANT, name))
                case ast.Name(id="temporal"):
                    model.append((self.ir.PROPERTY, name))
                case _:
                    raise self.error(d, "the decorators are @invariant and @temporal")
        return model

    def value(self, at: ast.AST, name: str, value: ast.expr) -> int:
        """name = expression is name == expression, and a function that uses
        itself is name[x \\in S] == ..."""
        tla = tla_name(self.new_name(at, name))
        if isinstance(value, ast.DictComp) and any(isinstance(n, ast.Name) and n.id == name for n in ast.walk(value)):
            outer = len(self.local)
            self.bind_local(at, name)
            bounds, body = self.function(value)
            del self.local[outer:]
            return self.node(at, "function_def", tla, bounds, body)
        return self.node(at, "define", tla, [], self.expr(value))

    def specification(self, fairness: list[tuple[ast.AST, ast.expr]]) -> None:
        """_Spec == Init /\\ [][Next]_vars /\\ WF_vars(A) ..."""
        at = fairness[0][0]
        variables = [n for n, s in self.scope.items() if s.kind == "variable"]

        def every_variable() -> int:
            return self.node(at, "op", self.ir.TUPLE, [self.node(at, "name", tla_name(v)) for v in variables])

        step = self.node(at, "op", self.ir.SQ_ACTION, [self.node(at, "name", "Next"), every_variable()])
        parts = [self.node(at, "name", "Init"), self.node(at, "op", self.ir.ALWAYS, [step])]
        for s, action in fairness:
            parts.append(self.node(s, "fairness", 0, every_variable(), self.expr(action)))
        self.add(at, "define", "_Spec", [], self.node(at, "op", self.ir.AND_LIST, parts))

    def literal(self, e: ast.expr) -> int:
        """A constant's value: a number, string, boolean, model value, or a set of them."""
        match e:
            case ast.Constant(value=bool() | int() | str()):
                return self.expr(e)
            case ast.UnaryOp(op=ast.USub(), operand=ast.Constant(value=int(n))) if n.bit_length() < 64:
                return self.node(e, "int", -n)  # manyan refuses -(n) as a constant's value
            case ast.Set(elts=elements):
                return self.node(e, "op", self.ir.SET_ENUM, [self.literal(x) for x in elements])
            case ast.Call(func=ast.Name(id="set"), args=[], keywords=[]):
                return self.expr(e)
            case ast.Call(func=ast.Name(id="ModelValue"), args=[ast.Constant(value=str(name))], keywords=[]):
                return self.node(e, "model_value", name)
        raise self.error(e, "a constant's value is a number, string, boolean, ModelValue or set of them")

    # Expressions

    def expr(self, e: ast.expr) -> int:
        ir = self.ir
        match e:
            case ast.Constant(value=bool(b)):
                return self.node(e, "bool", b)
            case ast.Constant(value=int(n)):
                if n.bit_length() < 64:
                    return self.node(e, "int", n)
                return self.node(e, "numeral", str(n))
            case ast.Constant(value=str(s)):
                return self.node(e, "string", s)
            case ast.Name(id=x):
                return self.name(e, x)
            case ast.Attribute():
                return self.attribute(e, [])
            case ast.BoolOp(op=op, values=values):
                kind = ir.AND_LIST if isinstance(op, ast.And) else ir.OR_LIST
                return self.node(e, "op", kind, [self.expr(v) for v in values])
            case ast.UnaryOp(op=ast.Not(), operand=x):
                return self.node(e, "op", ir.NOT, [self.expr(x)])
            case ast.UnaryOp(op=ast.USub(), operand=x):
                self.numbers(e, "Integers")
                return self.node(e, "call", "-.", [self.expr(x)])
            case ast.BinOp(left=a, op=ast.BitOr() | ast.BitAnd() as op, right=b):
                kind = ir.CUP if isinstance(op, ast.BitOr) else ir.CAP
                return self.node(e, "op", kind, [self.expr(a), self.expr(b)])
            case ast.BinOp(left=a, op=op, right=b) if type(op) in ARITHMETIC:
                self.numbers(e)
                return self.node(e, "call", ARITHMETIC[type(op)], [self.expr(a), self.expr(b)])
            case ast.BinOp(op=ast.Div()):
                raise self.error(e, "TLA+ integers have no /, use // for \\div")
            case ast.Compare(ops=[ast.Is() | ast.IsNot()]):
                raise self.error(e, "TLA+ values have no identity: use == or !=, not `is`")
            case ast.Compare(left=a, ops=[op], comparators=[b]):
                if type(op) in ORDER:
                    self.numbers(e)
                    return self.node(e, "call", ORDER[type(op)], [self.expr(a), self.expr(b)])
                return self.node(e, "op", EQUALITY[type(op)], [self.expr(a), self.expr(b)])
            case ast.Compare():
                raise self.error(e, "no chained comparisons: write `a < b and b < c`")
            case ast.Set(elts=elements):
                return self.node(e, "op", ir.SET_ENUM, [self.expr(x) for x in elements])
            case ast.Tuple(elts=elements):
                return self.node(e, "op", ir.TUPLE, [self.expr(x) for x in elements])
            case ast.Dict():
                return self.dictionary(e)
            case ast.DictComp():
                bounds, body = self.function(e)
                return self.node(e, "bind", ir.FUNCTION, bounds, body)
            case ast.SetComp():
                return self.comprehension(e)
            case ast.Subscript(slice=ast.Slice()):
                raise self.error(e, "TLA+ has no slices")
            case ast.Subscript(value=f, slice=argument):
                return self.node(e, "op", ir.APPLY, [self.expr(f), self.expr(argument)])
            case ast.IfExp(test=test, body=then, orelse=other):
                return self.node(e, "if_", self.expr(test), self.expr(then), self.expr(other))
            case ast.Lambda(args=a, body=body):
                if a.posonlyargs or a.kwonlyargs or a.vararg or a.kwarg or a.defaults:
                    raise self.error(e, "parameters are plain names: no defaults or *")
                outer = len(self.local)
                params = [self.node(p, "param", self.bind_local(p, p.arg), 0) for p in a.args]
                made = self.node(e, "lambda_", params, self.expr(body))
                del self.local[outer:]
                return made
            case ast.Call():
                return self.call(e)
        raise self.error(e, f"{type(e).__name__} has no meaning in TLA+ here")

    def numbers(self, at: ast.expr, needed: str = "") -> None:
        if not self.module.numbers or needed and self.module.numbers != needed:
            raise self.error(at, f"numbers come from a standard module: from {needed or 'Naturals'} import *")

    def name(self, e: ast.expr, x: str) -> int:
        if x.endswith(PRIME):
            variable = x.removesuffix(PRIME)
            if variable not in self.scope or self.scope[variable].kind != "variable":
                raise self.error(e, f"{x}: {variable} is not a variable, so it has no next value")
            return self.node(e, "op", self.ir.PRIME, [self.node(e, "name", tla_name(variable))])
        if x == "BOOLEAN" or x == "STRING":
            return self.node(e, "op", getattr(self.ir, x), [])
        if x == "prior":
            return self.node(e, "at")
        if x in self.operators:
            raise self.error(e, f"call the definition: {x}(...)")
        if x in self.local:
            return self.node(e, "name", tla_name(x))
        if x in self.standard and x in VALUES:
            return self.node(e, "name", self.standard[x])
        symbol = self.scope.get(x)
        if not symbol:
            raise self.error(e, f"{x} is not defined or imported above")
        if symbol.kind == "operator":
            raise self.error(e, f"call the definition: {x}(...)")
        if symbol.kind == "instance":
            raise self.error(e, f"{x} is an instance: write {x}.name")
        return self.node(e, "name", tla_name(x))

    def argument(self, e: ast.expr) -> int:
        """An argument or substitution, where an operator goes by its bare name."""
        if isinstance(e, ast.Name) and (e.id in self.operators
                                        or self.scope.get(e.id, Symbol("")).kind == "operator"):
            return self.node(e, "name", tla_name(e.id))
        return self.expr(e)

    def attribute(self, e: ast.Attribute, args: list[int]) -> int:
        """I.Op is I!Op, I(a).Op is I(a)!Op, and r.field a record's field."""
        match e.value:
            case ast.Name(id=x) if self.scope.get(x, Symbol("")).kind == "instance" and not self.scope[x].arity:
                base, symbol = self.node(e.value, "name", tla_name(x)), self.scope[x]
            case ast.Call(func=ast.Name(id=x), args=outer, keywords=[]) \
                    if self.scope.get(x, Symbol("")).kind == "instance" and self.scope[x].arity:
                base = self.node(e.value, "call", tla_name(x), [self.argument(a) for a in outer])
                symbol = self.scope[x]
            case _:
                if args:
                    raise self.error(e, "only an instance has operators to call")
                return self.node(e, "field", self.expr(e.value), tla_name(e.attr))
        if e.attr not in self.loader.modules[symbol.module].exports:
            raise self.error(e, f"{symbol.module} has no {e.attr}")
        declared = self.loader.modules[symbol.module].exports[e.attr].kind
        if declared in ("constant", "variable"):
            raise self.error(e, f"{e.attr} is a {declared} of {symbol.module}, which an instance "
                                "substitutes: name what it is given")
        return self.node(e, "through", base, tla_name(e.attr), args)

    def dictionary(self, e: ast.Dict) -> int:
        """{"a": x} is a record, and {**f, k: v} is [f EXCEPT ![k] = v]."""
        if not e.keys:
            raise self.error(e, "{} is a Python dict: the empty set is set()")
        if e.keys[0] is None:
            return self.except_(e)
        fields = []
        for key, value in zip(e.keys, e.values):
            if not (isinstance(key, ast.Constant) and isinstance(key.value, str)):
                raise self.error(key or value, "a record's field names are string literals")
            fields.append(key.value)
        return self.node(e, "record", fields, [self.expr(v) for v in e.values])

    def except_(self, e: ast.Dict) -> int:
        """{**f, k: v, l: w}. Inside v, `prior` is the value replaced (TLA+'s @), and
        v written {**prior, j: u} goes one step deeper: ![k][j] = u."""
        function = self.expr(e.values[0])
        if len(e.keys) == 1 or None in e.keys[1:]:
            raise self.error(e, "write {**f, key: value, ...}: one function, then what changes")
        paths, values = [], []
        for key, value in zip(e.keys[1:], e.values[1:]):
            steps: list[ast.expr] = [key]  # ty: ignore[invalid-assignment]
            while True:
                match value:
                    case ast.Dict(keys=[None, inner], values=[ast.Name(id="prior"), deeper]) if inner:
                        steps.append(inner)
                        value = deeper
                    case _:
                        break
            path = [step.value if isinstance(step, ast.Constant) and isinstance(step.value, str)
                    else self.expr(step) for step in steps]
            paths.append(self.node(key, "path", path))  # ty: ignore[invalid-argument-type]
            values.append(self.expr(value))
        return self.node(e, "except_", function, paths, values)

    def bound(self, g: ast.comprehension) -> int:
        """for x in S is x \\in S, and for a, b in S is <<a, b>> \\in S. The names stay bound."""
        if g.is_async:
            raise self.error(g.iter, "async has no meaning here")
        match g.target:
            case ast.Name():
                targets, shape = [g.target], 0
            case ast.Tuple(elts=elts) if all(isinstance(x, ast.Name) for x in elts):
                targets, shape = elts, 1
            case _:
                raise self.error(g.target, "bind a name or a tuple of names: for x in S")
        domain = self.expr(g.iter)
        names = [self.bind_local(t, t.id) for t in targets]  # ty: ignore[missing-attribute]
        return self.node(g.target, "bounds", names, shape, domain)

    def condition(self, at: ast.expr, tests: list[ast.expr]) -> int:
        parts = [self.expr(t) for t in tests]
        if not parts:
            return self.node(at, "bool", True)
        return parts[0] if len(parts) == 1 else self.node(at, "op", self.ir.AND_LIST, parts)

    def independent(self, generators: list[ast.comprehension]) -> None:
        """TLA+ binds the sets of one constructor together: none may use what another binds."""
        bound: set[str] = set()
        for g in generators:
            for part in (g.iter, *g.ifs):
                for n in ast.walk(part):
                    if isinstance(n, ast.Name) and n.id in bound:
                        raise self.error(n, f"the set of a `for` cannot use {n.id} of an earlier one: "
                                            "union() of a comprehension for each says it")
            bound |= {n.id for n in ast.walk(g.target) if isinstance(n, ast.Name)}

    def function(self, e: ast.DictComp) -> tuple[list[int], int]:
        """{x: e for x in S} is [x \\in S |-> e], and {(x, y): e for x in S for y in T}
        is [x \\in S, y \\in T |-> e]: the bounds and the body."""
        targets = [g.target for g in e.generators]
        key = e.key.elts if isinstance(e.key, ast.Tuple) and len(targets) > 1 else [e.key]
        def names(x: ast.expr) -> list[str] | None:  # of a name, or of a tuple of names
            elements = x.elts if isinstance(x, ast.Tuple) else [x]
            return [n.id for n in elements if isinstance(n, ast.Name)] if all(isinstance(n, ast.Name) for n in elements) else None

        if [names(k) for k in key] != [names(t) for t in targets] or any(g.ifs for g in e.generators):
            raise self.error(e, "a function is {x: e for x in S}: the key is what is bound, and there is no `if`")
        if e.value is None:  # Python 3.15's {**x for x in S}
            raise self.error(e, "TLA+ does not unpack in a comprehension")
        self.independent(e.generators)
        outer = len(self.local)
        bounds = [self.bound(g) for g in e.generators]
        body = self.expr(e.value)
        del self.local[outer:]
        return bounds, body

    def comprehension(self, e: ast.SetComp) -> int:
        """{x for x in S if P} is {x \\in S : P}, so is {(a, b) for a, b in S if P},
        and {f(x) for x in S} is {f(x) : x \\in S}."""
        outer = len(self.local)
        match e.generators:
            case [ast.comprehension(target=target, ifs=[_, *_] as ifs) as g] \
                    if ast.unparse(target) == ast.unparse(e.elt):
                bounds = self.bound(g)
                made = self.node(e, "bind", self.ir.FILTER, [bounds], self.condition(e, ifs))
            case _:
                self.independent(e.generators)
                bounds = []
                for g in e.generators:
                    if g.ifs:  # {f(x) : x \in {x \in S : P}}
                        if not isinstance(g.target, ast.Name):
                            raise self.error(g.target, "filter a plain name: for x in S if P")
                        first = self.bound(g)
                        domain = self.node(g.iter, "bind", self.ir.FILTER, [first], self.condition(e, g.ifs))
                        self.local.pop()
                        name = self.bind_local(g.target, g.target.id)
                        bounds.append(self.node(g.target, "bounds", [name], 0, domain))
                    else:
                        bounds.append(self.bound(g))
                made = self.node(e, "bind", self.ir.MAP, bounds, self.expr(e.elt))
        del self.local[outer:]
        return made

    def call(self, e: ast.Call) -> int:
        ir = self.ir
        if any(isinstance(a, ast.Starred) for a in e.args):
            raise self.error(e, "arguments are plain expressions: no *")
        if isinstance(e.func, ast.Attribute):
            return self.method(e, e.func)
        if not isinstance(e.func, ast.Name):
            raise self.error(e, "this call has no meaning in TLA+")
        f = e.func.id
        if f == "records":
            if e.args or not e.keywords or any(k.arg is None for k in e.keywords):
                raise self.error(e, "write records(field=S, ...)")
            return self.node(e, "record_set", [tla_name(k.arg) for k in e.keywords if k.arg],
                             [self.expr(k.value) for k in e.keywords])
        if f == "case":
            return self.case(e)
        if e.keywords:
            raise self.error(e, "arguments are plain expressions: no keywords")
        if f in RESERVED:
            return self.builtin(e, f)
        if f in self.operators:
            tla = tla_name(f)
        elif f in self.standard and f not in VALUES:
            tla = self.standard[f]
        elif self.scope.get(f, Symbol("")).kind == "operator":
            tla = tla_name(f)
        else:
            raise self.error(e, f"there is no definition {f} above to call")
        if not e.args:
            return self.node(e, "name", tla)
        return self.node(e, "call", tla, [self.argument(a) for a in e.args])

    def method(self, e: ast.Call, f: ast.Attribute) -> int:
        if e.keywords:
            raise self.error(e, "arguments are plain expressions: no keywords")
        kind = {"difference": self.ir.SETMINUS, "issubset": self.ir.SUBSETEQ}.get(f.attr)
        base = f.value.func if isinstance(f.value, ast.Call) else f.value
        instance = isinstance(base, ast.Name) and self.scope.get(base.id, Symbol("")).kind == "instance"
        if not instance:
            if kind is None:
                raise self.error(e, "this call has no meaning in TLA+")
            if len(e.args) != 1:
                raise self.error(e, f"write S.{f.attr}(T)")
            return self.node(e, "op", kind, [self.expr(f.value), self.expr(e.args[0])])
        return self.attribute(f, [self.argument(a) for a in e.args])

    def builtin(self, e: ast.Call, f: str) -> int:
        ir = self.ir
        unary = {"always": ir.ALWAYS, "eventually": ir.EVENTUALLY, "enabled": ir.ENABLED,
                 "union": ir.UNION, "subsets": ir.SUBSET, "domain": ir.DOMAIN, "prime": ir.PRIME}
        binary = {"leads_to": ir.LEADSTO, "implies": ir.IMPLIES, "equiv": ir.EQUIV,
                  "step": ir.SQ_ACTION, "angle": ir.ANGLE_ACTION, "functions": ir.FUNCTION_SET}
        match f, e.args:
            case "all" | "any", [ast.GeneratorExp() as g]:
                return self.quantifier(f == "all", g)
            case "all" | "any", _:
                raise self.error(e, f"write {f}(P for x in S)")
            case "choose", [ast.GeneratorExp(elt=ast.Name(id=x), generators=[g])] \
                    if isinstance(g.target, ast.Name) and g.target.id == x:
                outer = len(self.local)
                bounds = self.bound(g)
                made = self.node(e, "bind", ir.CHOOSE, [bounds], self.condition(e, g.ifs))
                del self.local[outer:]
                return made
            case "choose", [ast.Lambda(args=a, body=body)] if len(a.args) == 1:
                outer = len(self.local)
                bounds = self.node(e, "bounds", [self.bind_local(a.args[0], a.args[0].arg)], 0, 0)
                made = self.node(e, "bind", ir.CHOOSE, [bounds], self.expr(body))
                del self.local[outer:]
                return made
            case "set", []:
                return self.node(e, "op", ir.SET_ENUM, [])
            case "range", [a, b]:  # a..(b - 1), and a..b where b is written b + 1
                self.numbers(e)
                low = self.expr(a)
                match b:
                    case ast.BinOp(left=high, op=ast.Add(), right=ast.Constant(value=1)):
                        top = self.expr(high)
                    case _:
                        top = self.node(b, "call", "-", [self.expr(b), self.node(b, "int", 1)])
                return self.node(e, "call", "..", [low, top])
            case "unchanged", [_, *_]:
                parts = [self.expr(a) for a in e.args]
                what = parts[0] if len(parts) == 1 else self.node(e, "op", ir.TUPLE, parts)
                return self.node(e, "op", ir.UNCHANGED, [what])
            case "WF" | "SF", [variables, action]:
                return self.node(e, "fairness", int(f == "SF"), self.expr(variables), self.expr(action))
            case "product", [_, _, *_]:
                return self.node(e, "op", ir.TIMES, [self.expr(a) for a in e.args])
            case _, [a] if f in unary:
                return self.node(e, "op", unary[f], [self.expr(a)])
            case _, [a, b] if f in binary:
                return self.node(e, "op", binary[f], [self.expr(a), self.expr(b)])
        raise self.error(e, f"{f} is not called this way")

    def case(self, e: ast.Call) -> int:
        """case((c, a), (d, b), other=x) is CASE c -> a [] d -> b [] OTHER -> x."""
        other = None
        for k in e.keywords:
            if k.arg != "other":
                raise self.error(k, "case takes (condition, value) pairs and other=value")
            other = k.value
        if not e.args or not all(isinstance(a, ast.Tuple) and len(a.elts) == 2 for a in e.args):
            raise self.error(e, "write case((condition, value), ..., other=value)")
        arms = [(self.expr(a.elts[0]), self.expr(a.elts[1])) for a in e.args]  # ty: ignore[missing-attribute]
        return self.node(e, "case", [c for c, _ in arms], [v for _, v in arms],
                         self.expr(other) if other else 0)

    def quantifier(self, forall: bool, g: ast.GeneratorExp) -> int:
        """all(P for x in S if Q) is \\A x \\in S : Q => P, and any(...) is
        \\E x \\in S : Q /\\ P. `for x in S for y in T` is one \\A x \\in S, y \\in T, which
        TLC enumerates in another order than a quantifier in a quantifier; after an
        `if`, or where T uses x, the further `for` nests inside."""
        def uses(e: ast.expr, targets: list[ast.expr]) -> bool:
            bound = {n.id for t in targets for n in ast.walk(t) if isinstance(n, ast.Name)}
            return any(isinstance(n, ast.Name) and n.id in bound for n in ast.walk(e))

        def nest(generators: list[ast.comprehension]) -> int:
            if not generators:
                return self.expr(g.elt)
            end = 1
            while (end < len(generators) and not generators[end - 1].ifs
                   and not uses(generators[end].iter, [x.target for x in generators[:end]])):
                end += 1
            outer = len(self.local)
            bounds = [self.bound(x) for x in generators[:end]]
            body = nest(generators[end:])
            for test in reversed(generators[end - 1].ifs):
                kind = self.ir.IMPLIES if forall else self.ir.AND
                body = self.node(test, "op", kind, [self.expr(test), body])
            del self.local[outer:]
            kind = self.ir.FORALL if forall else self.ir.EXISTS
            return self.node(g, "bind", kind, bounds, body)

        return nest(g.generators)


STATEMENTS = {"INIT": "init", "NEXT": "next", "SPECIFICATION": "specification", "SYMMETRY": "symmetry",
              "VIEW": "view", "ALIAS": "alias"}
LISTS = {"INVARIANT": "invariants", "PROPERTY": "properties", "CONSTRAINT": "constraints",
         "ACTION_CONSTRAINT": "action_constraints", "POSTCONDITION": "postconditions"}
FIELDS = {"module", "constants", "replace", "check_deadlock", *STATEMENTS.values(), *LISTS.values()}


class Model(dict[str, ast.expr]):
    """A model() and the models.py it is in, where its constants' values are."""

    def __init__(self, fields: dict[str, ast.expr], file: Module):
        super().__init__(fields)
        self.file = file


def models(path: Path) -> dict[str, Model]:
    """The models a models.py states: model("Name", module="M", invariants=[...], ...) each.
    A constant's value is kept as written; the other arguments are literals."""
    found = {}
    file = Module(path.stem, read(path), path)
    for s in file.tree.body:
        match s:
            case ast.Expr(value=ast.Constant(value=str())):
                pass
            case ast.Expr(value=ast.Call(func=ast.Name(id="model"), args=[ast.Constant(value=str(name))],
                                         keywords=keywords)) if all(k.arg in FIELDS for k in keywords):
                if name in found:
                    raise SpecError(s.lineno, s.col_offset + 1, f"the model {name} is declared twice", str(path))
                found[name] = Model({k.arg: k.value for k in keywords if k.arg}, file)
            case _:
                raise SpecError(s.lineno, s.col_offset + 1, 'a models.py has only model("Name", ...)', str(path))
    return found


def build(source: str, path: Path | None = None, model: dict[str, ast.expr] | None = None,
          new_ir: Callable[[], manyan.IR] = manyan.IR) -> manyan.IR:
    """The IR of a spec's source, at `path` where it imports modules beside it,
    under `model`, as models() gives one, or under what the spec itself says."""
    loader = Loader()
    root = loader.load(Module(path.stem if path else "pyspec", source, path))
    ir = new_ir()
    # the root is emitted first, and is the module checked
    order = [root] + [m for m in loader.modules.values() if m is not root]
    decorated: list[tuple[int, str]] = []
    translators = []
    checked = [root]  # the root, and what it EXTENDS
    for module in checked:
        checked += [m for m in module.extended if m not in checked]
    for module in order:
        translator = Translator(ir, loader, module, module is root and model is None)
        translator.checked = module in checked
        try:
            units = translator.units()
        except RecursionError:
            raise translator.error(translator.statement, "nested too deeply to translate") from None
        if translator.checked:
            decorated += units
        translators.append(translator)
    top = translators[0]
    for name, symbol in top.scope.items():
        if name in ("Init", "Next") and symbol.kind != "operator":
            raise SpecError(1, 1, f"{name} is a definition: def {name}()", root.shown)
    if model is None:
        statements = [s for s, _ in decorated]
        if ir.SPECIFICATION not in statements:
            for name in ("Init", "Next"):
                if name not in top.scope:
                    raise SpecError(1, 1, f"a spec needs def {name}()", root.shown)
            decorated += [(ir.INIT, "Init"), (ir.NEXT, "Next")]
        for statement, name in decorated:
            ir.model(statement, name)
    else:
        state_model(top, model)
    if ir.error:
        raise SpecError(1, 1, ir.error, root.shown)
    return ir


def state_model(top: Translator, model: dict[str, ast.expr]) -> None:
    """What a .cfg says, from a model() of models.py."""
    ir = top.ir
    for statement, field in STATEMENTS.items():
        if field in model:
            ir.model(getattr(ir, statement), tla_name(ast.literal_eval(model[field])))
    for statement, field in LISTS.items():
        if field in model:
            for name in ast.literal_eval(model[field]):
                ir.model(getattr(ir, statement), tla_name(name))
    if "check_deadlock" in model:
        ir.model(ir.CHECK_DEADLOCK, "TRUE" if ast.literal_eval(model["check_deadlock"]) else "FALSE")
    if "replace" in model:
        for name, by in ast.literal_eval(model["replace"]).items():
            if isinstance(by, dict):  # CONSTANT Ballot <-[Voting] MCBallot: in that module
                for constant, definition in by.items():
                    ir.replace_in(name, tla_name(constant), tla_name(definition))
            else:
                ir.replace(tla_name(name), tla_name(by))
    if "constants" in model:
        constants = model["constants"]
        if isinstance(model, Model):  # places are of models.py, not of the spec
            top = Translator(ir, top.loader, model.file, False)
        if not isinstance(constants, ast.Dict):
            raise SpecError(constants.lineno, constants.col_offset + 1, "constants is a dict")
        for key, value in zip(constants.keys, constants.values):
            ir.assign(tla_name(ast.literal_eval(key)), top.literal(value))  # ty: ignore[invalid-argument-type]


def check(source: str, path: Path | None = None, model: dict[str, ast.expr] | None = None,
          **options) -> manyan.Run:
    """Check a spec's source. The options are manyan.check's."""
    return build(source, path, model).check(**options)


def model_of(directory: Path, name: str) -> tuple[Path, Model]:
    """The model `name` of directory/models.py, and its module's file."""
    model = models(directory / "models.py")[name]
    return directory / f"{ast.literal_eval(model['module'])}.py", model


def check_model(directory: Path, name: str, **options) -> manyan.Run:
    """Check the model `name` of directory/models.py."""
    path, model = model_of(directory, name)
    return check(read(path), path, model, **options)
