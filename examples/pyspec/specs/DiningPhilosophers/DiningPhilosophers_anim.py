"""The dining philosophers drawn as SVG frames, one per state of a trace, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/DiningPhilosophers/DiningPhilosophers_anim.tla

Every seat is drawn once, at the top of the table, and rotated about the table's center.
"""

from TLC import *
from Integers import *
from Sequences import *
from SVG import *
from DiningPhilosophers import *

R = 25 + 11 * N if 25 + 11 * N > 80 else 80
Cx = R + 70
Cy = R + 70


# angles are in tenths of a degree
def SeatAngle(p):
    return 3600 - (3600 * (p - 1)) // N


def ForkAngle(f):
    return SeatAngle(f) + 1800 // N


def Deg(t):
    return concat(concat(ToString(t // 10), "."), ToString(t % 10))


def RotateAboutCenter(t):
    return concat(concat(concat(concat(concat(concat("rotate(", Deg(t)), " "), ToString(Cx)), " "),
                         ToString(Cy)), ")")


def Upright(t, x, y):
    return concat(concat(concat(concat(concat(concat("rotate(", Deg(7200 - t)), " "), ToString(x)), " "),
                         ToString(y)), ")")


def Show(cond, elem):
    return (elem,) if cond else ()


def Label(x, y, t, str_, size, color):
    return Text(x, y, str_,
                {"text-anchor": "middle", "font-family": "sans-serif", "font-size": ToString(size), "fill": color,
                 "transform": Upright(t, x, y - size // 3)})


ThinkingColor = "#9db4d0"
HungryColor = "#f2a541"
EatingColor = "#5cb85c"


def StateColor(p):
    return case((IsEating(p), EatingColor), (Cardinality(philosophers[p]) == 1, HungryColor),
                other=ThinkingColor)


# a fork centered at (x, y), rotated by a degrees
def ForkGlyph(x, y, a):
    def style(w):
        return {"stroke": "#5a5a5a", "stroke-width": w, "stroke-linecap": "round"}

    return Group((
        Line(0, 2, 0, 14, style("3")),
        Line(-4, -2, 4, -2, style("1.5")),
        Line(-4, -2, -4, -13, style("1.5")),
        Line(0, -2, 0, -13, style("1.5")),
        Line(4, -2, 4, -13, style("1.5")),
    ), {"transform": concat(concat(concat(concat(concat(concat("translate(", ToString(x)), " "), ToString(y)),
                                                 ") rotate("), ToString(a)), ")")})


def Table():
    return Circle(Cx, Cy, R, {"fill": "#deb887", "stroke": "#a0764a", "stroke-width": "3"})


def Plate(p):
    return Group(concat((
        Circle(Cx, 95, 15, {"fill": "white", "stroke": "#999"}),
        Circle(Cx, 95, 10, {"fill": "none", "stroke": "#ddd"}),
    ), Show(IsEating(p), Circle(Cx, 95, 7, {"fill": "#e07b39"}))),
        {"transform": RotateAboutCenter(SeatAngle(p))})


def Philosopher(p):
    t = SeatAngle(p)

    def arm(x1, x2):
        return Line(x1, 52, x2, 62, {"stroke": StateColor(p), "stroke-width": "6", "stroke-linecap": "round"})

    def hand(x):
        return Circle(x, 61, 4, {"fill": "#f6d7b0", "stroke": "#555"})

    left = LeftFork(p) in philosophers[p]
    right = RightFork(p) in philosophers[p]
    arms = concat(Show(left, arm(Cx + 10, Cx + 25)), Show(right, arm(Cx - 10, Cx - 25)))
    body = concat(arms, (
        Rect(Cx - 18, 44, 36, 24, {"rx": "12", "fill": StateColor(p), "stroke": "#555"}),
        Circle(Cx, 32, 12, {"fill": "#f6d7b0", "stroke": "#555"}),
        Label(Cx, 36, t, ToString(p), 12, "#333"),
    ))
    # held forks point towards the plate
    forked = concat(concat(body, Show(left, ForkGlyph(Cx + 22, 70, 200))), Show(right, ForkGlyph(Cx - 22, 70, 160)))
    return Group(concat(concat(forked, Show(left, hand(Cx + 25))), Show(right, hand(Cx - 25))),
                 {"transform": RotateAboutCenter(t)})


def TableFork(f):
    return Group(
        concat(Show(f in forks, ForkGlyph(Cx, 92, 180)),
               (Label(Cx, 114, ForkAngle(f), ToString(f), 9, "#7a5230"),)),
        {"transform": RotateAboutCenter(ForkAngle(f))})


def Legend():
    x = 2 * Cx + 15

    def entry(i, color, str_):
        return Group((
            Rect(x, 20 + 22 * i, 14, 14, {"rx": "4", "fill": color, "stroke": "#555"}),
            Text(x + 20, 32 + 22 * i, str_, {"font-family": "sans-serif", "font-size": "11", "fill": "#333"}),
        ), ())

    return Group((
        entry(0, ThinkingColor, "thinking"),
        entry(1, HungryColor, "hungry (1 fork)"),
        entry(2, EatingColor, "eating (2 forks)"),
    ), ())


ViewWidth = 600
Scale = (100 * ViewWidth) // (2 * Cx + 130)
ViewHeight = (2 * Cy * Scale) // 100
ScaleStr = concat(concat(concat(ToString(Scale // 100), "."), "0" if Scale % 100 < 10 else ""),
                  ToString(Scale % 100))


def StepNumber():
    return Text(ViewWidth - 10, ViewHeight - 10, concat("Step ", ToString(TLCGet("level"))),
                {"text-anchor": "end", "font-family": "monospace", "font-size": "17", "fill": "#666"})


def AnimView():
    seats = concat(concat(concat((Table(),), {p: Plate(p) for p in P}), {f: TableFork(f) for f in P}),
                   {p: Philosopher(p) for p in P})
    return Group(concat(seats, (Legend(),)),
                 {"transform": concat(concat(concat(concat("scale(", ScaleStr), " "), ScaleStr), ")")})


def AnimDoc():
    return SVGDoc(Group((AnimView(), StepNumber()), ()), 0, 0, ViewWidth, ViewHeight, ())


def AnimAlias():
    return override({"philosophers": philosophers, "forks": forks},
                    {"_anim": SVGSerialize(AnimDoc(), "DiningPhilosophers_anim_", TLCGet("level"))})
