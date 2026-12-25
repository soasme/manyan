"""The stages of a polymerase chain reaction, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/glowingRaccoon/clean.tla
"""

from Naturals import *

DNA = Constant()
PRIMER = Constant()

tee = Variable()
primer = Variable()
dna = Variable()
template = Variable()
hybrid = Variable()
vars_ = (tee, primer, dna, template, hybrid)


def natMin(i, j):
    return i if i < j else j


def heat():
    return (tee == "Hot"
            and tee_next == "TooHot"
            and primer_next == primer + hybrid
            and dna_next == 0
            and template_next == template + hybrid + 2 * dna
            and hybrid_next == 0)


def cool():
    return tee == "TooHot" and tee_next == "Hot" and unchanged(primer, dna, template, hybrid)


def anneal():
    return (tee == "Hot"
            and tee_next == "Warm"
            and unchanged(dna)
            and any(primer_next == primer - k and template_next == template - k and hybrid_next == hybrid + k
                    for k in range(1, natMin(primer, template) + 1)))


def extend():
    return (tee == "Warm"
            and tee_next == "Hot"
            and unchanged(primer, template)
            and dna_next == dna + hybrid
            and hybrid_next == 0)


def Init():
    return tee == "Hot" and primer == PRIMER and dna == DNA and template == 0 and hybrid == 0


def Next():
    return heat() or cool() or anneal() or extend()


def Spec():
    return Init() and always(step(Next(), vars_))


def TypeOK():
    return (tee in {"Warm", "Hot", "TooHot"}
            and primer in Nat
            and dna in Nat
            and template in Nat
            and hybrid in Nat)


def primerPositive():
    return primer >= 0


def preservationInvariant():
    return template + primer + 2 * (dna + hybrid) == PRIMER + 2 * DNA


def constantCount():
    return unchanged(template + primer + 2 * (dna + hybrid))


def preservationProperty():
    return always(step(constantCount(), vars_))


def primerDepleted():
    return eventually(primer == 0)
