"""EXTENDS, INSTANCE with substitutions, with parameters, and without a name."""

from Shared import steps, Max, Tick

left = Variable()
right = Variable()
raised = Variable()

Left = instance("Cell", cell=left, Limit=2)
Right = instance("Cell", cell=right, Limit=Max - 2)


def Either(c, n):
    return instance("Cell", cell=c, Limit=n)


instance("Flag", up=raised)


def Init():
    return steps == 0 and Left.Init() and Right.Init() and raised == False


def Next():
    return (Tick() and (Left.Up() and unchanged(right) or (Right.Up() or Right.Down(2)) and unchanged(left)) and unchanged(raised)
            or Either(left, 1).Down(1) and unchanged(steps, right, raised)
            or Raise() and unchanged(steps, left, right))


def Inv():
    return Left.AtMost() and Right.AtMost() and Either(right, Max).AtMost() and right <= 3
