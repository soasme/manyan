"""A spec language with Python's syntax and TLA+'s meaning.

The source is parsed with ast and translated to Manyan's IR. None of it is
ever run as Python. A form with no TLA+ meaning is a SpecError at its line
and column."""

import ast

import manyan

PRIME = "_next"  # x_next is x'

# names the language gives a meaning, so a spec cannot define them
RESERVED = {"Variable", "Constant", "WF_vars", "invariant", "temporal",
            "all", "any", "set", "unchanged", "always", "eventually"}

ARITHMETIC: dict[type, str] = {ast.Add: "+", ast.Sub: "-", ast.Mult: "*",
                               ast.FloorDiv: "\\div", ast.Mod: "%"}
ORDER: dict[type, str] = {ast.Lt: "<", ast.LtE: "<=", ast.Gt: ">", ast.GtE: ">="}
EQUALITY: dict[type, int] = {ast.Eq: manyan.IR.EQ, ast.NotEq: manyan.IR.NEQ,
            ast.In: manyan.IR.IN, ast.NotIn: manyan.IR.NOTIN}


class SpecError(Exception):
    def __init__(self, line: int, col: int, message: str):
        super().__init__(f"{line}:{col}: {message}")
        self.line, self.col, self.message = line, col, message


class Translator:
    def __init__(self, source: str):
        self.lines = source.encode().split(b"\n")
        try:
            self.tree = ast.parse(source)
        except SyntaxError as e:
            raise SpecError(e.lineno or 1, e.offset or 1, e.msg) from None
        self.ir = manyan.IR()
        self.variables: list[str] = []
        self.constants: list[str] = []
        self.definitions: set[str] = set()

    def error(self, at: ast.AST, message: str) -> SpecError:
        line, col, _, _ = self.span(at)
        return SpecError(line, col, message)

    def span(self, at: ast.AST) -> tuple[int, int, int, int]:
        """Where `at` is, as the IR counts: from 1, in characters, the end included.
        ast counts from 0, in bytes, the end excluded."""
        def chars(line: int, offset: int) -> int:
            return len(self.lines[line - 1][:offset].decode())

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

    def declaration(self, at: ast.AST, name: str) -> str:
        """A variable's or constant's name. Manyan takes a second one silently."""
        if name in self.variables or name in self.constants:
            raise self.error(at, f"{name} is declared twice")
        return self.new_name(at, name)

    # Statements

    def module(self) -> manyan.IR:
        self.ir.module("pyspec")
        self.ir.extends("Integers")
        model: list[tuple[int, str]] = []
        fairness: list[tuple[ast.AST, ast.expr]] = []
        for s in self.tree.body:
            match s:
                case ast.Expr(value=ast.Constant(value=str())):  # a docstring
                    pass
                case ast.Assign(targets=[ast.Name(id=name)],
                                value=ast.Call(func=ast.Name(id="Variable"), args=[], keywords=[])):
                    self.variables.append(self.declaration(s, name))
                    self.add(s, "variable", name)
                case ast.Assign(targets=[ast.Name(id=name)],
                                value=ast.Call(func=ast.Name(id="Constant"), args=[value], keywords=[])):
                    self.constants.append(self.declaration(s, name))
                    self.add(s, "constant", name, 0)
                    self.ir.assign(name, self.literal(value))
                case ast.FunctionDef():
                    model += self.definition(s)
                case ast.Expr(value=ast.Call(func=ast.Name(id="WF_vars"), args=[action], keywords=[])):
                    fairness.append((s, action))
                case _:
                    raise self.error(s, "a spec has only `x = Variable()`, `N = Constant(value)`, "
                                        "`def` and `WF_vars(Action())` at the top level")
        for name in ("Init", "Next"):
            if name not in self.definitions:
                raise SpecError(1, 1, f"a spec needs def {name}()")
        if fairness:
            self.specification(fairness)
            model.append((self.ir.SPECIFICATION, "_Spec"))
        else:
            model += [(self.ir.INIT, "Init"), (self.ir.NEXT, "Next")]
        for statement, name in model:
            self.ir.model(statement, name)
        if self.ir.error:
            raise SpecError(1, 1, self.ir.error)
        return self.ir

    def definition(self, s: ast.FunctionDef) -> list[tuple[int, str]]:
        """def Name(p, q): return expression, and what the model says of it."""
        name = self.new_name(s, s.name)
        a = s.args
        if a.posonlyargs or a.kwonlyargs or a.vararg or a.kwarg or a.defaults or s.returns \
                or any(p.annotation for p in a.args) or getattr(s, "type_params", None):
            raise self.error(s, "parameters are plain names: no defaults, annotations or *")
        # Manyan refuses parameters here too, but says no line
        if a.args and (name in ("Init", "Next") or s.decorator_list):
            raise self.error(s, "Init, Next, an invariant and a temporal property take no parameters")
        body = s.body
        if body and isinstance(body[0], ast.Expr) and isinstance(body[0].value, ast.Constant) \
                and isinstance(body[0].value.value, str):
            body = body[1:]
        match body:
            case [ast.Return(value=ast.expr() as value)]:
                pass
            case _:
                wrong = next((b for b in body if not isinstance(b, ast.Return)), body[0] if body else s)
                raise self.error(wrong, "a definition is one `return` of an expression")
        parameters = [self.node(p, "param", self.new_name(p, p.arg), 0) for p in a.args]
        self.definitions.add(name)
        self.add(s, "define", name, parameters, self.expr(value))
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

    def specification(self, fairness: list[tuple[ast.AST, ast.expr]]) -> None:
        """_Spec == Init /\\ [][Next]_vars /\\ WF_vars(A) ..."""
        at = fairness[0][0]

        def every_variable() -> int:
            return self.node(at, "op", self.ir.TUPLE, [self.node(at, "name", v) for v in self.variables])

        step = self.node(at, "op", self.ir.SQ_ACTION, [self.node(at, "name", "Next"), every_variable()])
        parts = [self.node(at, "name", "Init"), self.node(at, "op", self.ir.ALWAYS, [step])]
        for s, action in fairness:
            parts.append(self.node(s, "fairness", 0, every_variable(), self.expr(action)))
        self.add(at, "define", "_Spec", [], self.node(at, "op", self.ir.AND_LIST, parts))

    def literal(self, e: ast.expr) -> int:
        """A constant's value: a number, string, boolean, or a set of them."""
        match e:
            case ast.Constant(value=bool() | int() | str()):
                return self.expr(e)
            case ast.UnaryOp(op=ast.USub(), operand=ast.Constant(value=int(n))) if n.bit_length() < 64:
                return self.node(e, "int", -n)  # manyan refuses -(n) as a constant's value
            case ast.Set(elts=elements):
                return self.node(e, "op", self.ir.SET_ENUM, [self.literal(x) for x in elements])
            case ast.Call(func=ast.Name(id="set"), args=[], keywords=[]):
                return self.expr(e)
        raise self.error(e, "a constant's value is a number, string, boolean or set of them")

    # Expressions

    def expr(self, e: ast.expr) -> int:
        ir = self.ir
        match e:
            case ast.Constant(value=bool(b)):
                return self.node(e, "bool", b)
            case ast.Constant(value=int(n)):
                if n.bit_length() < 64:
                    return self.node(e, "int", n)
                return self.node(e, "numeral", str(n))  # ir.int cuts past 64 bits
            case ast.Constant(value=str(s)):
                return self.node(e, "string", s)
            case ast.Name(id=x) if x.endswith(PRIME):
                variable = x.removesuffix(PRIME)
                if variable not in self.variables:
                    raise self.error(e, f"{x}: {variable} is not a variable, so it has no next value")
                return self.node(e, "op", ir.PRIME, [self.node(e, "name", variable)])
            case ast.Name(id=x):
                if x in self.definitions:
                    # a parameter or bound name cannot reuse a definition's name, so this is the definition
                    raise self.error(e, f"call the definition: {x}(...)")
                return self.node(e, "name", x)
            case ast.BoolOp(op=op, values=values):
                kind = ir.AND_LIST if isinstance(op, ast.And) else ir.OR_LIST
                return self.node(e, "op", kind, [self.expr(v) for v in values])
            case ast.UnaryOp(op=ast.Not(), operand=x):
                return self.node(e, "op", ir.NOT, [self.expr(x)])
            case ast.UnaryOp(op=ast.USub(), operand=x):
                return self.node(e, "call", "-.", [self.expr(x)])
            case ast.BinOp(left=a, op=op, right=b) if type(op) in ARITHMETIC:
                return self.node(e, "call", ARITHMETIC[type(op)], [self.expr(a), self.expr(b)])
            case ast.BinOp(op=ast.Div()):
                raise self.error(e, "TLA+ integers have no /, use // for \\div")
            case ast.Compare(ops=[ast.Is() | ast.IsNot()]):
                raise self.error(e, "TLA+ values have no identity: use == or !=, not `is`")
            case ast.Compare(left=a, ops=[op], comparators=[b]):
                parts = [self.expr(a), self.expr(b)]
                if type(op) in ORDER:
                    return self.node(e, "call", ORDER[type(op)], parts)
                return self.node(e, "op", EQUALITY[type(op)], parts)
            case ast.Compare():
                raise self.error(e, "no chained comparisons: write `a < b and b < c`")
            case ast.Set(elts=elements):
                return self.node(e, "op", ir.SET_ENUM, [self.expr(x) for x in elements])
            case ast.Tuple(elts=elements):
                return self.node(e, "op", ir.TUPLE, [self.expr(x) for x in elements])
            case ast.Dict(keys=[]):
                raise self.error(e, "{} is a Python dict: the empty set is set()")
            case ast.Dict(keys=keys, values=values):
                fields = []
                for key, value in zip(keys, values):
                    if not (isinstance(key, ast.Constant) and isinstance(key.value, str)):
                        raise self.error(key or value, "a record's field names are string literals")
                    fields.append(key.value)
                return self.node(e, "record", fields, [self.expr(v) for v in values])
            case ast.Subscript(slice=ast.Slice()):
                raise self.error(e, "TLA+ has no slices")
            case ast.Subscript(value=f, slice=argument):
                return self.node(e, "op", ir.APPLY, [self.expr(f), self.expr(argument)])
            case ast.SetComp(elt=ast.Name(id=x), generators=[ast.comprehension(
                    target=ast.Name(id=y), iter=domain, ifs=[_, *_] as ifs, is_async=0)]) if x == y:
                tests = [self.expr(t) for t in ifs]
                test = tests[0] if len(tests) == 1 else self.node(e, "op", ir.AND_LIST, tests)
                return self.bind(e, ir.FILTER, y, domain, test)
            case ast.SetComp():
                raise self.error(e, "the one set comprehension is {x for x in S if P}")
            case ast.Call():
                return self.call(e)
        raise self.error(e, f"{type(e).__name__} has no meaning in TLA+ here")

    def call(self, e: ast.Call) -> int:
        ir = self.ir
        if e.keywords or any(isinstance(a, ast.Starred) for a in e.args):
            raise self.error(e, "arguments are plain expressions: no keywords or *")
        match e.func, e.args:
            case ast.Name(id="all" | "any" as q), [ast.GeneratorExp() as g]:
                return self.quantifier(q == "all", g)
            case ast.Name(id="all" | "any" as q), _:
                raise self.error(e, f"write {q}(P for x in S)")
            case ast.Name(id="set"), []:
                return self.node(e, "op", ir.SET_ENUM, [])
            case ast.Name(id="unchanged"), [_, *_]:
                parts = [self.expr(a) for a in e.args]
                what = parts[0] if len(parts) == 1 else self.node(e, "op", ir.TUPLE, parts)
                return self.node(e, "op", ir.UNCHANGED, [what])
            case ast.Name(id="always" | "eventually" as f), [p]:
                return self.node(e, "op", ir.ALWAYS if f == "always" else ir.EVENTUALLY, [self.expr(p)])
            case ast.Name(id=f), args if f not in RESERVED:
                if not args:
                    if f not in self.definitions:  # x() would mean x
                        raise self.error(e, f"there is no definition {f} above to call")
                    return self.node(e, "name", f)
                return self.node(e, "call", f, [self.expr(a) for a in args])
        raise self.error(e, "this call has no meaning in TLA+")

    def quantifier(self, forall: bool, g: ast.GeneratorExp) -> int:
        """all(P for x in S if Q) is \\A x \\in S : Q => P, and any(...) is
        \\E x \\in S : Q /\\ P. Each further `for` nests inside the last."""
        def nest(generators: list[ast.comprehension]) -> int:
            if not generators:
                return self.expr(g.elt)
            first, *rest = generators
            if not isinstance(first.target, ast.Name) or first.is_async:
                raise self.error(first.target, "a quantifier binds one name: for x in S")
            body = nest(rest)
            for test in reversed(first.ifs):
                kind = self.ir.IMPLIES if forall else self.ir.AND
                body = self.node(test, "op", kind, [self.expr(test), body])
            kind = self.ir.FORALL if forall else self.ir.EXISTS
            return self.bind(g, kind, first.target.id, first.iter, body)

        return nest(g.generators)

    def bind(self, at: ast.expr, kind: int, name: str, domain: ast.expr, body: int) -> int:
        bounds = self.node(at, "bounds", [self.new_name(at, name)], 0, self.expr(domain))
        return self.node(at, "bind", kind, [bounds], body)


def build(source: str) -> manyan.IR:
    """The IR of a spec's source."""
    return Translator(source).module()


def check(source: str, **options) -> manyan.Run:
    """Check a spec's source. The options are manyan.check's."""
    return build(source).check(**options)
