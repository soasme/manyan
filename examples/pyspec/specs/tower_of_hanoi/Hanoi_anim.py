"""The towers of Hanoi drawn as SVG frames, one per state of a trace, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/tower_of_hanoi/Hanoi_anim.tla
"""

from TLC import *
from SVG import *
from Sequences import *
from Hanoi import *

TowerSpacing = 120
TowerBaseY = 200
TowerHeight = 150
DiskHeight = 15
BaseX = 60


# the disks on a tower, powers of two, the largest first
def DisksOnTower(towerValue):
    def FindDisks(value, maxDisk):
        return (() if maxDisk == 0 else
                concat((maxDisk,), FindDisks(value - maxDisk, maxDisk // 2)) if value >= maxDisk else
                FindDisks(value, maxDisk // 2))

    return FindDisks(towerValue, 2 ** (D - 1))


def DiskColor(diskSize):
    return case((diskSize == 1, "#e57373"), (diskSize == 2, "#81c784"), (diskSize == 4, "#64b5f6"),
                (diskSize == 8, "#ffd54f"), (diskSize == 16, "#ba68c8"), (diskSize == 32, "#4db6ac"),
                (diskSize == 64, "#ff8a65"), other="#90a4ae")


def DiskWidth(diskSize):
    def Log2(n):
        return 0 if n <= 1 else 1 + Log2(n // 2)

    diskNum = Log2(diskSize) + 1
    return 20 + diskNum * 15


def DrawDisk(x, y, diskSize):
    width = DiskWidth(diskSize)
    return Rect(x - width // 2, y, width, DiskHeight - 2,
                {"fill": DiskColor(diskSize), "stroke": "#333", "stroke-width": "1", "rx": "3"})


def DrawDisksOnTower(towerIdx):
    x = BaseX + (towerIdx - 1) * TowerSpacing
    disks = DisksOnTower(towers[towerIdx])
    diskElements = {i: DrawDisk(x, TowerBaseY - i * DiskHeight, disks[i]) for i in range(1, Len(disks) + 1)}
    return Group(diskElements, ())


def DrawTowerPole(towerIdx):
    x = BaseX + (towerIdx - 1) * TowerSpacing
    return Group((
        Rect(x - 3, TowerBaseY - TowerHeight, 6, TowerHeight, {"fill": "#795548", "stroke": "#333"}),
        Rect(x - 40, TowerBaseY, 80, 8, {"fill": "#5d4037", "stroke": "#333", "rx": "2"}),
        Text(x, TowerBaseY + 25, concat("Tower ", ToString(towerIdx)),
             {"text-anchor": "middle", "font-size": "12px", "fill": "#666"}),
    ), ())


def SuccessIndicator():
    return (Group((
        Rect(10, 10, 340, 30, {"fill": "#4caf50", "stroke": "#2e7d32", "rx": "5"}),
        Text(180, 30, "SOLVED!",
             {"text-anchor": "middle", "font-size": "18px", "font-weight": "bold", "fill": "white"}),
    ), ()) if towers[N] == 2 ** D - 1 else Group((), ()))


def Title():
    return Text(180, 15, concat(concat("Tower of Hanoi - ", ToString(D)), " disks"),
                {"text-anchor": "middle", "font-size": "14px", "font-weight": "bold", "fill": "#333"})


def StepNumber():
    return Text(350, 240, concat("Step ", ToString(TLCGet("level"))),
                {"text-anchor": "end", "font-size": "12px", "font-family": "monospace", "fill": "#666"})


def AnimView():
    return Group(concat(concat((Title(), SuccessIndicator(), StepNumber()),
                               {i: DrawTowerPole(i) for i in range(1, N + 1)}),
                        {i: DrawDisksOnTower(i) for i in range(1, N + 1)}),
                 ())


def AnimDoc():
    return SVGDoc(AnimView(), 0, 0, 360, 250, ())


def AnimAlias():
    return override({"towers": towers}, {"_anim": SVGSerialize(AnimDoc(), "Hanoi_anim_", TLCGet("level"))})
