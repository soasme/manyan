"""Find a cat that moves to a neighbouring box every night.

Ported by hand from https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/Moving_Cat_Puzzle/Cat.tla
(MIT, see specs/LICENSE.md)."""

from Naturals import *

Number_Of_Boxes = Constant()

assume(Number_Of_Boxes >= 2)

cat_box = Variable()
observed_box = Variable()
direction = Variable()
vars = (cat_box, observed_box, direction)

Directions = {"left", "right"}
Boxes = range(1, Number_Of_Boxes + 1)
Observed_Boxes = range(2, Number_Of_Boxes)


def Init():
    return cat_box in Boxes and observed_box in Observed_Boxes and direction in Directions


def Move_Cat():
    return (cat_box_next == cat_box + 1 or cat_box_next == cat_box - 1) and cat_box_next in Boxes


def Observe_Box():
    next_box = observed_box + 1 if direction == "right" else observed_box - 1
    return (next_box in Observed_Boxes and observed_box_next == next_box and unchanged(direction)
            or next_box not in Observed_Boxes
            and direction_next == choose(d for d in Directions if d != direction)
            and unchanged(observed_box))


def Next():
    return Move_Cat() and Observe_Box()


def Spec():
    return Init() and always(step(Next(), vars)) and WF(cat_box, Move_Cat())


def Victory():
    return eventually(observed_box == cat_box)


def TypeOK():
    return cat_box in Boxes and observed_box in Observed_Boxes and direction in Directions
