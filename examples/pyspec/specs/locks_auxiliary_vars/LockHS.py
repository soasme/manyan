"""The lock with history and stuttering variables, which implements Peterson's, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/locks_auxiliary_vars/LockHS.tla
"""

from Lock import *

h_turn = Variable()


def NoHistoryChange(A):
    return A and unchanged(h_turn)


s = Variable()

instance("Stuttering")


def Other(p):
    return 2 if p == 1 else 1


def InitHS():
    return Init() and h_turn == 1 and s == top


def l1HS(self):
    return (PostStutter(l1(self), "l1", self, 1, 2, lambda j: j - 1)
            and h_turn_next == ((Other(self) if s_next.val == 1 else h_turn) if s_next != top else h_turn))


def procHS(self):
    return (NoStutter(NoHistoryChange(l0(self)))
            or l1HS(self)
            or NoStutter(NoHistoryChange(cs(self)))
            or NoStutter(NoHistoryChange(l2(self))))


def NextHS():
    return any(procHS(self) for self in range(1, 3))


def SpecHS():
    return InitHS() and always(step(NextHS(), (vars, h_turn, s)))


def TypeOKHS():
    return (TypeOK()
            and h_turn in range(1, 3)
            and s in {top} | records(id={"l1"}, ctxt={1, 2}, val=range(1, 3)))


def InvHS():
    return (all(implies(s.ctxt == p if s != top else False, pc[p] == "cs") for p in ProcSet)
            and all(implies(pc[p] == "l2"
                            or (pc[p] == "cs" and s == top)
                            or (s.ctxt == p and s.val == 1 if s != top else False),
                            h_turn == Other(p))
                    for p in ProcSet))


def pc_translation(self, label, stutter):
    return case((label == "l0", "a0"),
                (label == "l1", "a1"),
                (label == "l2", "a4"),
                (label == "cs", "cs" if stutter == top
                 else ("cs" if stutter.ctxt != self
                       else ("a2" if stutter.val == 2 else ("a3" if stutter.val == 1 else "error")))))


def c_translation(alt_label):
    return alt_label in {"a2", "a3", "cs", "a4"}


P = instance("Peterson", pc={p: pc_translation(p, pc[p], s) for p in ProcSet},
             c={p: c_translation(pc_translation(p, pc[p], s)) for p in ProcSet},
             turn=h_turn)


def PSpec():
    return P.Spec()
