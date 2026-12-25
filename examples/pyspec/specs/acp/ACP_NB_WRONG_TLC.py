"""A non-blocking commit protocol with a mistake in how decisions are forwarded, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/acp/ACP_NB_WRONG_TLC.tla
"""

from ACP_SB import *


def TypeInvParticipantNB():
    return participant in functions(participants, records(
        vote={yes, no}, alive=BOOLEAN, decision={undecided, commit, abort},
        faulty=BOOLEAN, voteSent=BOOLEAN,
        forward=functions(participants, {notsent, commit, abort})))


def TypeInvNB():
    return TypeInvParticipantNB() and TypeInvCoordinator()


def InitParticipantNB():
    return participant in functions(participants, records(
        vote={yes, no}, alive={True}, decision={undecided}, faulty={False}, voteSent={False},
        forward=functions(participants, {notsent})))


def InitNB():
    return InitParticipantNB() and InitCoordinator()


def forward(i, j):
    return (i != j
            and participant[i].alive
            and participant[i].decision != notsent
            and participant[i].forward[j] == notsent
            and participant_next == {**participant, i: {**prior, "forward": {**prior, j: participant[i].decision}}}
            and unchanged(coordinator))


def decideOnForward(i, j):
    return (i != j
            and participant[i].alive
            and participant[i].decision == undecided
            and participant[j].forward[i] != notsent
            and participant_next == {**participant, i: {**prior, "decision": participant[j].forward[i]}}
            and unchanged(coordinator))


def abortOnTimeout(i):
    return (participant[i].alive
            and participant[i].decision == undecided
            and not coordinator.alive
            and all(implies(participant[j].alive, coordinator.broadcast[j] == notsent) for j in participants)
            and all(implies(not participant[j].alive and participant[k].alive, participant[j].forward[k] == notsent)
                    for j in participants for k in participants)
            and participant_next == {**participant, i: {**prior, "decision": abort}}
            and unchanged(coordinator))


def parProgNB(i, j):
    return parProg(i) or forward(i, j) or decideOnForward(i, j) or abortOnTimeout(i)


def parProgNNB():
    return any(parDie(i) or parProgNB(i, j) for i in participants for j in participants)


def progNNB():
    return parProgNNB() or coordProgN()


def fairnessNB():
    return (all(WF((coordinator, participant), any(parProgNB(i, j) for j in participants)) for i in participants)
            and WF((coordinator, participant), coordProgB()))


def SpecNB():
    return InitNB() and always(step(progNNB(), (coordinator, participant))) and fairnessNB()
