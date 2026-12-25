"""The Klotski puzzle drawn as SVG frames, one per state of a trace, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/SlidingPuzzles/SlidingPuzzles_anim.tla
"""

from TLC import *
from SVG import *
from SequencesExt import *
from Sequences import *
from FiniteSets import *
from SlidingPuzzles import *

CELL_SIZE = 60
CELL_SPACING = 2
BASE_X = 30
BASE_Y = 50
BOARD_WIDTH = W * (CELL_SIZE + CELL_SPACING)
BOARD_HEIGHT = H * (CELL_SIZE + CELL_SPACING)


def PieceColor(piece):
    size = Cardinality(piece)
    isVertical = size == 2 and all(p1[1] == p2[1] for p1 in piece for p2 in piece)
    return case((size == 0, "#ecf0f1"), (size == 1, "#95a5a6"), (size == 2 and isVertical, "#3498db"),
                (size == 2 and not isVertical, "#1abc9c"), (size == 4, "#e74c3c"), other="#cccccc")


GoalPositions = {(1, 3), (1, 4), (2, 3), (2, 4)}


def PieceAt(pos):
    return (choose(piece for piece in board if pos in piece)
            if any(pos in piece for piece in board) else set())


def CellRect(x, y, w, h, piece):
    fillColor = PieceColor(piece)
    strokeColor = "#2c3e50"
    strokeWidth = "1" if piece == set() else "2"
    return Rect(x, y, w, h, {"fill": fillColor, "stroke": strokeColor, "stroke-width": strokeWidth, "rx": "3"})


def GridCells():
    def Cell(x, y):
        pos = (x, y)
        piece = PieceAt(pos)
        cellX = BASE_X + x * (CELL_SIZE + CELL_SPACING)
        cellY = BASE_Y + y * (CELL_SIZE + CELL_SPACING)
        return CellRect(cellX, cellY, CELL_SIZE, CELL_SIZE, piece)

    cellElems = {Cell(x, y) for x in range(0, W) for y in range(0, H)}
    return Group(SetToSeq(cellElems), ())


def GoalIndicator():
    minX = BASE_X + 1 * (CELL_SIZE + CELL_SPACING) - 4
    minY = BASE_Y + 3 * (CELL_SIZE + CELL_SPACING) - 4
    width = 2 * (CELL_SIZE + CELL_SPACING) + 4
    height = 2 * (CELL_SIZE + CELL_SPACING) + 4
    return Rect(minX, minY, width, height,
                {"fill": "none", "stroke": "#f1c40f", "stroke-width": "3", "stroke-dasharray": "5,5", "rx": "5"})


def Title():
    return Text(BASE_X + BOARD_WIDTH // 2, BASE_Y - 25, "Klotski Puzzle",
                {"text-anchor": "middle", "font-size": "20px", "font-weight": "bold", "fill": "#2c3e50"})


def Subtitle():
    return Text(BASE_X + BOARD_WIDTH // 2, BASE_Y - 8, "Move red piece to dashed area",
                {"text-anchor": "middle", "font-size": "11px", "fill": "#7f8c8d"})


def StepCounter():
    return Text(BASE_X + BOARD_WIDTH // 2, BASE_Y + BOARD_HEIGHT + 20, concat("Step ", ToString(TLCGet("level"))),
                {"text-anchor": "middle", "font-size": "12px", "font-family": "monospace", "fill": "#95a5a6"})


def SuccessIndicator():
    solved = not KlotskiGoal()
    checkX = BASE_X + BOARD_WIDTH + 30
    checkY = BASE_Y + 20
    return Group((
        SVGElem("circle", {"cx": ToString(checkX), "cy": ToString(checkY), "r": "15", "fill": "#2ecc71",
                           "stroke": "#27ae60", "stroke-width": "2"}, (), ""),
        SVGElem("path",
                {"d": concat(concat(concat(concat(concat(concat(concat(concat(concat(concat(concat(
                    "M ", ToString(checkX - 6)), " "), ToString(checkY)), " L "), ToString(checkX - 2)), " "),
                    ToString(checkY + 5)), " L "), ToString(checkX + 7)), " "), ToString(checkY - 5)),
                 "stroke": "white", "stroke-width": "3", "fill": "none", "stroke-linecap": "round",
                 "stroke-linejoin": "round"}, (), ""),
    ), () if solved else {"opacity": "0"})


def AnimView():
    return Group((Title(), Subtitle(), GoalIndicator(), GridCells(), StepCounter(), SuccessIndicator()), ())


def AnimDoc():
    return SVGDoc(AnimView(), 0, 0, BASE_X + BOARD_WIDTH + 60, BASE_Y + BOARD_HEIGHT + 40, ())


def AnimAlias():
    return override({"board": board},
                    {"_anim": SVGSerialize(AnimDoc(), "SlidingPuzzles_anim_", TLCGet("level"))})
