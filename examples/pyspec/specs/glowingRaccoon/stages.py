"""The reaction with the stage of each cycle, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/glowingRaccoon/stages.tla
"""

from Naturals import *

DNA = Constant()
PRIMER = Constant()

tee = Variable()
primer = Variable()
dna = Variable()
template = Variable()
hybrid = Variable()
stage = Variable()
cycle = Variable()
vars_ = (tee, primer, dna, template, hybrid, stage, cycle)


def natMin(i, j):
    return i if i < j else j


def heat():
    return (tee == "Hot"
            and tee_next == "TooHot"
            and primer_next == primer + hybrid
            and dna_next == 0
            and template_next == template + hybrid + 2 * dna
            and hybrid_next == 0
            and (stage == "init" or stage == "extended")
            and stage_next == "denatured"
            and unchanged(cycle))


def cool():
    return (tee == "TooHot"
            and tee_next == "Hot"
            and unchanged(cycle, primer, dna, template, hybrid)
            and stage == "denatured"
            and stage_next == "ready")


def anneal():
    return (tee == "Hot"
            and tee_next == "Warm"
            and unchanged(cycle, dna)
            and any(primer_next == primer - k and template_next == template - k and hybrid_next == hybrid + k
                    for k in range(1, natMin(primer, template) + 1))
            and stage == "ready"
            and stage_next == "annealed")


def extend():
    return (tee == "Warm"
            and tee_next == "Hot"
            and unchanged(primer, template)
            and dna_next == dna + hybrid
            and hybrid_next == 0
            and stage == "annealed"
            and stage_next == "extended"
            and cycle_next == cycle + 1)


def Init():
    return (tee == "Hot" and primer == PRIMER and dna == DNA and template == 0 and hybrid == 0
            and stage == "init" and cycle == 0)


def Next():
    return heat() or cool() or anneal() or extend()


def Spec():
    return (Init() and always(step(Next(), vars_))
            and WF(vars_, anneal()) and WF(vars_, heat()) and WF(vars_, cool()) and WF(vars_, extend()))


def TypeOK():
    return (tee in {"Warm", "Hot", "TooHot"}
            and primer in Nat
            and dna in Nat
            and template in Nat
            and hybrid in Nat
            and stage in {"init", "ready", "annealed", "extended", "denatured"}
            and cycle in Nat)


cleanInstance = instance("clean")


def cleanSpec():
    return cleanInstance.Spec()


def primerDepleted():
    return cleanInstance.primerDepleted()
