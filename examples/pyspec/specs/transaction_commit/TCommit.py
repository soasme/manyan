"""What it means for resource managers to commit a transaction.

Ported by hand from https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/transaction_commit/TCommit.tla
(MIT, see specs/LICENSE.md)."""

RM = Constant()
rmState = Variable()


def TCTypeOK():
    return rmState in functions(RM, {"working", "prepared", "committed", "aborted"})


def TCInit():
    return rmState == {rm: "working" for rm in RM}


def canCommit():
    return all(rmState[rm] in {"prepared", "committed"} for rm in RM)


def notCommitted():
    return all(rmState[rm] != "committed" for rm in RM)


def Prepare(rm):
    return rmState[rm] == "working" and rmState_next == {**rmState, rm: "prepared"}


def Decide(rm):
    return (rmState[rm] == "prepared" and canCommit()
            and rmState_next == {**rmState, rm: "committed"}
            or rmState[rm] in {"working", "prepared"} and notCommitted()
            and rmState_next == {**rmState, rm: "aborted"})


def TCNext():
    return any(Prepare(rm) or Decide(rm) for rm in RM)


def TCSpec():
    return TCInit() and always(step(TCNext(), rmState))


def TCConsistent():
    return all(not (rmState[rm1] == "aborted" and rmState[rm2] == "committed")
               for rm1 in RM for rm2 in RM)
