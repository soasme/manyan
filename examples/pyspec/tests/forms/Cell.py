"""A cell that counts, for Modules to instantiate."""

from Naturals import *

Limit = Constant()
cell = Variable()


def Init():
    return cell == 0


def Up():
    return cell < Limit and cell_next == cell + 1


def Down(by):
    return cell >= by and cell_next == cell - by


def AtMost():
    return cell <= Limit
