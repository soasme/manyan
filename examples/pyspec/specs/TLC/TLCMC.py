"""An explicit-state model checker, the translation of its PlusCal, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/TLC/TLCMC.tla
"""

from Integers import *
from Sequences import *
from FiniteSets import *
from TLC import *

StateGraph = Constant()
ViolationStates = Constant()
null = Constant()
K = Constant()
Constraint = Constant(arity=2)
Counterexamples = Constant()


def SeqToSet(seq):
    return {seq[i] for i in range(1, Len(seq) + 1)}


def Min(a, b):
    return a if a < b else b


def RemoveAt(s, idx):
    return concat(SubSeq(s, 1, idx - 1), SubSeq(s, idx + 1, Len(s)))


def SetToSeqs(set_, Filter):
    return union({{perm for perm in functions(range(1, Cardinality(set_) + 1), set_) if Filter(perm)}})


def SetToDistSeqs(set_):
    return SetToSeqs(set_, lambda p: Cardinality(SeqToSet(p)) == Cardinality(set_))


def IsGraph(G):
    return ({"states", "initials", "actions"} == domain(G)
            and G.actions in functions(G.states, subsets(G.states))
            and G.initials.issubset(G.states))


def SuccessorsOf(state, SG):
    return {successor for successor in SG.actions[state] if successor not in {state}}


def Predecessor(t, v):
    return SelectSeq(t, lambda pair: pair[2] == v)[1][1]


assume(IsGraph(StateGraph)
       and ViolationStates.issubset(StateGraph.states)
       and K in Nat.difference({0})
       and all(all(Constraint(s, l) in BOOLEAN for l in Nat) for s in StateGraph.states))


def SetOfAllPermutationsOfInitials(G):
    return SetToDistSeqs({s for s in G.initials if Constraint(s, 0)})


pc = Variable()
S = Variable()
C = Variable()
state = Variable()
successors = Variable()
i = Variable()
counterexample = Variable()
T = Variable()
L = Variable()

vars_ = (pc, S, C, state, successors, i, counterexample, T, L)


def Init():
    return (S in SetOfAllPermutationsOfInitials(StateGraph)
            and C == set()
            and state == null
            and successors == set()
            and i == 1
            and counterexample == ()
            and T == ()
            and L == {s: 0 for s in set()}
            and pc == "init")


def init():
    return (pc == "init"
            and (state_next == S[i]
                 and C_next == C | {state_next}
                 and L_next == override(maps_to(state_next, 0), L)
                 and i_next == i + 1
                 and (counterexample_next == (state_next,) and pc_next == "trc"
                      if state_next in ViolationStates else
                      pc_next == "init" and unchanged(counterexample))
                 if i <= Len(S) else
                 pc_next == "initPost" and unchanged(C, state, i, counterexample, L))
            and unchanged(S, successors, T))


def initPost():
    return (pc == "initPost"
            and Assert(C == SeqToSet(S), "Failure of assertion at line 148, column 18.")
            and pc_next == "scsr"
            and unchanged(S, C, state, successors, i, counterexample, T, L))


def scsr():
    return (pc == "scsr"
            and (any(state_next == S[idx] and S_next == RemoveAt(S, idx)
                     for idx in range(1, Min(K, Len(S)) + 1))
                 and successors_next == SuccessorsOf(state_next, StateGraph).difference(C)
                 and (counterexample_next == (state_next,) and pc_next == "trc"
                      if SuccessorsOf(state_next, StateGraph) == set() else
                      pc_next == "each" and unchanged(counterexample))
                 if Len(S) != 0 else
                 Assert(S == (), "Failure of assertion at line 204, column 8.")
                 and pc_next == "Done"
                 and unchanged(S, state, successors, counterexample))
            and unchanged(C, i, T, L))


def each():
    return (pc == "each"
            and (any(successors_next == successors.difference({succ})
                     and (C_next == C | {succ}
                          and S_next == concat(S, (succ,))
                          and T_next == concat(T, ((state, succ),))
                          and L_next == override(maps_to(succ, L[state] + 1), L)
                          if Constraint(succ, L[state] + 1) else
                          unchanged(S, C, T, L))
                     and (counterexample_next == (state, succ) and pc_next == "trc"
                          if succ in ViolationStates else
                          pc_next == "each" and unchanged(counterexample))
                     for succ in successors)
                 if successors != set() else
                 pc_next == "scsr" and unchanged(S, C, successors, counterexample, T, L))
            and unchanged(state, i))


def trc():
    return (pc == "trc"
            and (counterexample_next == concat((Predecessor(T, Head(counterexample)),), counterexample)
                 and pc_next == "trc"
                 if Head(counterexample) not in StateGraph.initials else
                 Assert(counterexample != (), "Failure of assertion at line 217, column 20.")
                 and pc_next == "Done"
                 and unchanged(counterexample))
            and unchanged(S, C, state, successors, i, T, L))


def Terminating():
    return pc == "Done" and unchanged(vars_)


def Next():
    return init() or initPost() or scsr() or each() or trc() or Terminating()


def Spec():
    return Init() and always(step(Next(), vars_)) and WF(vars_, Next())


def Termination():
    return eventually(pc == "Done")


def MinimalLength():
    lens = {Len(cx) for cx in Counterexamples}
    minLen = choose(m for m in lens if all(m <= n for n in lens))
    return Len(counterexample) == minLen


def Live():
    return implies(ViolationStates != set(),
                   eventually(always(counterexample in Counterexamples
                                     and (MinimalLength() if K == 1 else True))))


MCR = instance(
    "MCReachability",
    S=SeqToSet(S),
    done=counterexample != (),
    T=SeqToSet(T) | {(state, succ) for succ in successors},
    L=L,
    successors={(0 if pc in {"init", "initPost"} else
                 (0 if pc == "scsr" and successors == set() and C == SeqToSet(S) else L[state] + 1),
                 s, state)
                for s in successors})


def Refinement():
    return MCR.Spec()
