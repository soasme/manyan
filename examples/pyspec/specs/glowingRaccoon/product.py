"""The reaction with strands of different lengths, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/glowingRaccoon/product.tla
"""

from Naturals import *
from Sequences import *

DNA = Constant()
PRIMER = Constant()

tee = Variable()
stage = Variable()
cycle = Variable()
primer = Variable()
longTemplate = Variable()
shortTemplate = Variable()
tinyTemplate = Variable()
longHybrid = Variable()
shortHybrid = Variable()
tinyHybrid = Variable()
longLongDouble = Variable()
shortLongDouble = Variable()
tinyShortDouble = Variable()
product_ = Variable()
vars_ = (tee, stage, cycle, primer, longTemplate, shortTemplate, tinyTemplate, longHybrid, shortHybrid, tinyHybrid, longLongDouble, shortLongDouble, tinyShortDouble, product_)

templates = (longTemplate, shortTemplate, tinyTemplate)
hybrids = (longHybrid, shortHybrid, tinyHybrid)
doubles = (longLongDouble, shortLongDouble, tinyShortDouble, product_)


def natMin(i, j):
    return i if i < j else j


def sumList(s):
    return 0 if s == () else Head(s) + sumList(Tail(s))


def heat():
    return (tee == "Hot"
            and tee_next == "TooHot"
            and primer_next == primer + sumList(hybrids)
            and longLongDouble_next == 0
            and shortLongDouble_next == 0
            and tinyShortDouble_next == 0
            and product__next == 0
            and longHybrid_next == 0
            and shortHybrid_next == 0
            and tinyHybrid_next == 0
            and longTemplate_next == longTemplate + longHybrid + shortLongDouble + 2 * longLongDouble
            and shortTemplate_next == shortTemplate + shortHybrid + shortLongDouble + tinyShortDouble
            and tinyTemplate_next == tinyTemplate + tinyHybrid + tinyShortDouble + 2 * product_
            and (stage == "init" or stage == "extended")
            and stage_next == "denatured"
            and unchanged(cycle))


def cool():
    return (tee == "TooHot"
            and tee_next == "Hot"
            and stage == "denatured"
            and stage_next == "ready"
            and unchanged(cycle, primer)
            and unchanged(doubles)
            and unchanged(templates)
            and unchanged(hybrids))


def Split(k, tup):
    return (sumList(tup) == k
            and longTemplate_next == longTemplate - tup[1]
            and longHybrid_next == longHybrid + tup[1]
            and shortTemplate_next == shortTemplate - tup[2]
            and shortHybrid_next == shortHybrid + tup[2]
            and tinyTemplate_next == tinyTemplate - tup[3]
            and tinyHybrid_next == tinyHybrid + tup[3])


def anneal():
    return (tee == "Hot"
            and tee_next == "Warm"
            and any(primer_next == primer - k
                    and any(Split(k, tup) for tup in product(range(0, longTemplate + 1),
                                                             range(0, shortTemplate + 1),
                                                             range(0, tinyTemplate + 1)))
                    for k in range(1, natMin(primer, sumList(templates)) + 1))
            and stage == "ready"
            and stage_next == "annealed"
            and unchanged(cycle)
            and unchanged(doubles))


def extend():
    return (tee == "Warm"
            and tee_next == "Hot"
            and unchanged(primer)
            and unchanged(templates)
            and unchanged(longLongDouble)
            and shortLongDouble_next == shortLongDouble + longHybrid
            and tinyShortDouble_next == tinyShortDouble + shortHybrid
            and product__next == product_ + tinyHybrid
            and longHybrid_next == 0
            and shortHybrid_next == 0
            and tinyHybrid_next == 0
            and stage == "annealed"
            and stage_next == "extended"
            and cycle_next == cycle + 1)


def Init():
    return (tee == "Hot" and primer == PRIMER and longLongDouble == DNA
            and longTemplate == 0 and shortTemplate == 0 and tinyTemplate == 0
            and longHybrid == 0 and shortHybrid == 0 and tinyHybrid == 0
            and shortLongDouble == 0 and tinyShortDouble == 0 and product_ == 0
            and stage == "init" and cycle == 0)


def Next():
    return heat() or cool() or anneal() or extend()


def Spec():
    return (Init() and always(step(Next(), vars_))
            and WF(vars_, anneal()) and WF(vars_, heat()) and WF(vars_, cool()) and WF(vars_, extend()))


def TypeOK():
    return (tee in {"Warm", "Hot", "TooHot"}
            and primer in Nat
            and stage in {"init", "ready", "annealed", "extended", "denatured"}
            and cycle in Nat
            and longTemplate in Nat
            and shortTemplate in Nat
            and tinyTemplate in Nat
            and longHybrid in Nat
            and shortHybrid in Nat
            and tinyHybrid in Nat
            and longLongDouble in Nat
            and shortLongDouble in Nat
            and tinyShortDouble in Nat
            and product_ in Nat)


def thirdCycleProduct():
    return implies(cycle < 3, product_ == 0)


stagesInstance = instance("stages", template=sumList(templates), hybrid=sumList(hybrids), dna=sumList(doubles))


def stagesSpec():
    return stagesInstance.Spec()


def primerDepleted():
    return stagesInstance.primerDepleted()
