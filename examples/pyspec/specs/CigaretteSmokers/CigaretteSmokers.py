"""Three smokers, each with one ingredient.

Ported by hand from https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/CigaretteSmokers/CigaretteSmokers.tla
(MIT, see specs/LICENSE.md)."""

from Integers import *
from FiniteSets import *

Ingredients = Constant()
Offers = Constant()
smokers = Variable()
dealer = Variable()

assume(Offers.issubset(subsets(Ingredients)) and all(Cardinality(n) == Cardinality(Ingredients) - 1 for n in Offers))


def TypeOK():
    return smokers in functions(Ingredients, records(smoking=BOOLEAN)) and (dealer in Offers or dealer == set())


vars = (smokers, dealer)


def ChooseOne(S, P):
    return choose(x for x in S if P(x) and all(implies(P(y), y == x) for y in S))


def Init():
    return smokers == {r: {"smoking": False} for r in Ingredients} and dealer in Offers


def startSmoking():
    return (dealer != set()
            and smokers_next == {r: {"smoking": {r} | dealer == Ingredients} for r in Ingredients}
            and dealer_next == set())


def stopSmoking():
    r = ChooseOne(Ingredients, lambda x: smokers[x].smoking)
    return (dealer == set()
            and smokers_next == {**smokers, r: {**prior, "smoking": False}}
            and dealer_next in Offers)


def Next():
    return startSmoking() or stopSmoking()


def Spec():
    return Init() and always(step(Next(), vars))


def FairSpec():
    return Spec() and WF(vars, Next())


def AtMostOne():
    return Cardinality({r for r in Ingredients if smokers[r].smoking}) <= 1
