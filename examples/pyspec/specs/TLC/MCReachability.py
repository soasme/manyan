"""The reachability algorithm the explicit-state checker refines, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/TLC/MCReachability.tla
"""

from Naturals import *
from Sequences import *
from TLC import *

StateGraph = Constant()
ViolationStates = Constant()


def IsGraph(G):
    return ({"states", "initials", "actions"} == domain(G)
            and G.actions in functions(G.states, subsets(G.states))
            and G.initials.issubset(G.states))


def SuccessorsOf(s, SG):
    return {t for t in SG.actions[s] if t != s}


def Predecessor(t, v):
    return choose(pair for pair in t if pair[2] == v)[1]


assume(IsGraph(StateGraph) and ViolationStates.issubset(StateGraph.states))

S = Variable()
C = Variable()
T = Variable()
L = Variable()
successors = Variable()
done = Variable()
counterexample = Variable()

vars_ = (S, C, successors, done, T, counterexample, L)


def Init():
    return (S == StateGraph.initials
            and C == set()
            and successors == set()
            and done == False
            and T == set()
            and counterexample == ()
            and L == {s: 0 for s in set()})


def InitCheck():
    return (not done
            and successors == set()
            and any(C_next == C | {s}
                    and L_next == override(maps_to(s, 0), L)
                    and done_next == (s in ViolationStates)
                    and counterexample_next == ((s,) if s in ViolationStates else counterexample)
                    for s in S.difference(C))
            and unchanged(S, successors, T))


def ExploreState(s):
    succs = SuccessorsOf(s, StateGraph).difference(C)
    lvl = L[s] + 1
    return (S_next == S.difference({s})
            and successors_next == {(lvl, t, s) for t in succs}
            and T_next == T | {(s, t) for t in succs}
            and done_next == (SuccessorsOf(s, StateGraph) == set())
            and counterexample_next == ((s,) if SuccessorsOf(s, StateGraph) == set() else counterexample))


def Explore():
    return (not done
            and successors == set()
            and S.issubset(C)
            and S != set()
            and any(ExploreState(s) for s in S)
            and unchanged(C, L))


def Each():
    return (not done
            and successors != set()
            and any(successors_next == successors.difference({succ})
                    and C_next == C | {succ[2]}
                    and S_next == S | {succ[2]}
                    and L_next == override(maps_to(succ[2], succ[1]), L)
                    and done_next == (succ[2] in ViolationStates)
                    and counterexample_next == ((succ[3], succ[2]) if succ[2] in ViolationStates
                                                else counterexample)
                    for succ in successors)
            and unchanged(T))


def Trc():
    return (done
            and counterexample != ()
            and Head(counterexample) not in StateGraph.initials
            and counterexample_next == concat((Predecessor(T, Head(counterexample)),), counterexample)
            and unchanged(S, C, successors, done, T, L))


def Terminating():
    return done and unchanged(vars_)


def Next():
    return InitCheck() or Explore() or Each() or Trc() or Terminating()


def Spec():
    return Init() and always(step(Next(), vars_)) and WF(vars_, Next())


def Termination():
    return eventually(done or (S == set() and successors == set()))


def Live():
    return implies(ViolationStates != set(),
                   eventually(always(counterexample != ()
                                     and counterexample[Len(counterexample)] in ViolationStates
                                     and counterexample[1] in StateGraph.initials)))
