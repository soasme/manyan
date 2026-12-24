"""Every operator, its value kept in the state, where the twin must have the same."""

from Integers import *
from Sequences import *
from FiniteSets import *
from TLC import *
from Bags import *

x = Variable()
out = Variable()
S = {1, 2, 3}
NoVal = choose(lambda v: v not in S)


def Twice(n):
    return n * 2


def Apply(Op, n):
    return Op(Op(n))


def Sum(T):
    least = choose(y for y in T if all(y <= z for z in T))
    return 0 if T == set() else least + Sum(T.difference({least}))


fact = {n: 1 if n == 0 else n * fact[n - 1] for n in range(0, 5)}


def Locals(a):
    b = a + 1

    def c(d):
        return d + b

    def e():
        return c(b)

    table = {k: c(k) for k in S}
    return (e(), table[2])


def Deep():
    r = {"a": {"b": (1, 2, 3)}, "n": override(maps_to((1, 2), 5), maps_to((2, 1), 6))}
    return {**r, "a": {**prior, "b": {**prior, 2: prior * 10 + x}}, "n": {**prior, (1, 2): prior - x}}


def Sets():
    return (S | {x, 7}, S & {x, 1}, S.difference({x}), {1, x}.issubset(S), union({{x}, S, set()}), subsets({x, 9}),
            {n for n in S if n > x}, {n * x for n in S}, {a + b for a in S for b in {x, 10}},
            {n * 10 for n in S if n != x}, {p[1] for p in {(a, b) for a, b in product(S, {x}) if a > b}},
            product(S, {x}, {True}), range(x, 3), range(x, x + 2), range(1, x), range(x, x + 1), Cardinality(S | {x}),
            IsFiniteSet(S), x in Nat, -x in Int)


def Functions():
    f = {n: n + x for n in S}
    g = {(a, b): a * 10 + b for a in S for b in {x}}
    return (f, domain(f), f[2], g[1, x], g[(2, x)], domain(g), functions({1, x}, BOOLEAN),
            {**f, 1: 100, 99: 1}, {**f, 2: prior + x}, records(a=S, b={x}), {"a": x, "b": "s"}.a,
            {"a": x}["a"], domain({"a": x, "b": 1}), (x, "y", True), (x, 2, 3)[2], (x,), ())


def Logic():
    return (not x == 0, x == 1 and x != 2, x == 0 or x == 2, implies(x == 1, False), equiv(x == 1, x != 1),
            x == 0 or x == 1 and x == 2, "hi" in STRING, "big" if x > 1 else "small",
            case((x == 0, "zero"), (x == 1, "one"), other="many"), case((x >= 0, x)),
            all(n > x for n in S), any(n > x for n in S), all(a < b for a, b in {(x, x + 1)}),
            all(a + b > x for a in S for b in S if a != b), any(a == b + x for a in S if a > 1 for b in S if b < a),
            choose(n for n in S if n > x), NoVal)


def Numbers():
    return (x + 7, x - 7, x * -3, (x - 7) // 2, (x - 7) % 3, (x + 1) ** 3, -x, x < 1, x <= 1, x > 1, x >= 1)


def Operators():
    s = (x, 2)
    plus = SelectSeq((1, 2, 3, 4), lambda n: n > x)
    return (Apply(Twice, x), Apply(lambda n: n + 3, x), Len(s), Head(s), Tail(s), Append(s, 9), concat(s, plus),
            SubSeq((5, 6, 7, 8), 1 + x, 3), s in Seq({0, 1, 2}), Sum({x, 4, 5}), fact[x + 2], Locals(x), Deep(),
            maps_to(x, "a"), override(maps_to(x, "a"), maps_to(0, "b")), ToString(x), Assert(True, "no"),
            BagCardinality(bag_add(SetToBag({x}), SetToBag({x, 8}))), CopiesIn(x, SetToBag(S)), BagIn(x, SetToBag(S)),
            BagToSet(bag_remove(SetToBag(S), SetToBag({x}))), bag_within(SetToBag({x}), SetToBag(S)))


def Init():
    return x in range(0, 3) and out == (Sets(), Functions(), Logic(), Numbers(), Operators())


def Next():
    return x_next == x and unchanged(out)
