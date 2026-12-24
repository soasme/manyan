"""The simple broadcast protocol for atomic commitment, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/acp/ACP_SB.tla
"""

participants = Constant()
yes = Constant()
no = Constant()
undecided = Constant()
commit = Constant()
abort = Constant()
waiting = Constant()
notsent = Constant()

participant = Variable()
coordinator = Variable()


def TypeInvParticipant():
    return participant in functions(participants, records(
        vote={yes, no}, alive=BOOLEAN, decision={undecided, commit, abort},
        faulty=BOOLEAN, voteSent=BOOLEAN))


def TypeInvCoordinator():
    return coordinator in records(
        request=functions(participants, BOOLEAN),
        vote=functions(participants, {waiting, yes, no}),
        broadcast=functions(participants, {commit, abort, notsent}),
        decision={commit, abort, undecided},
        alive=BOOLEAN,
        faulty=BOOLEAN)


def TypeInv():
    return TypeInvParticipant() and TypeInvCoordinator()


def InitParticipant():
    return participant in functions(participants, records(
        vote={yes, no}, alive={True}, decision={undecided}, faulty={False}, voteSent={False}))


def InitCoordinator():
    return coordinator in records(
        request=functions(participants, {False}),
        vote=functions(participants, {waiting}),
        alive={True},
        broadcast=functions(participants, {notsent}),
        decision={undecided},
        faulty={False})


def Init():
    return InitParticipant() and InitCoordinator()


def request(i):
    return (coordinator.alive
            and not coordinator.request[i]
            and coordinator_next == {**coordinator, "request": {**prior, i: True}}
            and unchanged(participant))


def getVote(i):
    return (coordinator.alive
            and coordinator.decision == undecided
            and all(coordinator.request[j] for j in participants)
            and coordinator.vote[i] == waiting
            and participant[i].voteSent
            and coordinator_next == {**coordinator, "vote": {**prior, i: participant[i].vote}}
            and unchanged(participant))


def detectFault(i):
    return (coordinator.alive
            and coordinator.decision == undecided
            and all(coordinator.request[j] for j in participants)
            and coordinator.vote[i] == waiting
            and not participant[i].alive
            and not participant[i].voteSent
            and coordinator_next == {**coordinator, "decision": abort}
            and unchanged(participant))


def makeDecision():
    return (coordinator.alive
            and coordinator.decision == undecided
            and all(coordinator.vote[j] in {yes, no} for j in participants)
            and ((all(coordinator.vote[j] == yes for j in participants)
                  and coordinator_next == {**coordinator, "decision": commit})
                 or (any(coordinator.vote[j] == no for j in participants)
                     and coordinator_next == {**coordinator, "decision": abort}))
            and unchanged(participant))


def coordBroadcast(i):
    return (coordinator.alive
            and coordinator.decision != undecided
            and coordinator.broadcast[i] == notsent
            and coordinator_next == {**coordinator, "broadcast": {**prior, i: coordinator.decision}}
            and unchanged(participant))


def coordDie():
    return (coordinator.alive
            and coordinator_next == {**coordinator, "alive": False, "faulty": True}
            and unchanged(participant))


def sendVote(i):
    return (participant[i].alive
            and coordinator.request[i]
            and participant_next == {**participant, i: {**prior, "voteSent": True}}
            and unchanged(coordinator))


def abortOnVote(i):
    return (participant[i].alive
            and participant[i].decision == undecided
            and participant[i].voteSent
            and participant[i].vote == no
            and participant_next == {**participant, i: {**prior, "decision": abort}}
            and unchanged(coordinator))


def abortOnTimeoutRequest(i):
    return (participant[i].alive
            and participant[i].decision == undecided
            and not coordinator.alive
            and not coordinator.request[i]
            and participant_next == {**participant, i: {**prior, "decision": abort}}
            and unchanged(coordinator))


def decide(i):
    return (participant[i].alive
            and participant[i].decision == undecided
            and coordinator.broadcast[i] != notsent
            and participant_next == {**participant, i: {**prior, "decision": coordinator.broadcast[i]}}
            and unchanged(coordinator))


def parDie(i):
    return (participant[i].alive
            and participant_next == {**participant, i: {**prior, "alive": False, "faulty": True}}
            and unchanged(coordinator))


def parProg(i):
    return sendVote(i) or abortOnVote(i) or abortOnTimeoutRequest(i) or decide(i)


def parProgN():
    return any(parDie(i) or parProg(i) for i in participants)


def coordProgA(i):
    return request(i) or getVote(i) or detectFault(i) or coordBroadcast(i)


def coordProgB():
    return makeDecision() or any(coordProgA(i) for i in participants)


def coordProgN():
    return coordDie() or coordProgB()


def progN():
    return parProgN() or coordProgN()


def fairness():
    return (all(WF((coordinator, participant), parProg(i)) for i in participants)
            and WF((coordinator, participant), coordProgB()))


def Spec():
    return Init() and always(step(progN(), (coordinator, participant))) and fairness()


def AC1():
    return always(all(participant[i].decision != commit or participant[j].decision != abort
                      for i in participants for j in participants))


def AC2():
    return always(implies(any(participant[i].decision == commit for i in participants),
                          all(participant[j].vote == yes for j in participants)))


def AC3_1():
    return always(implies(any(participant[i].decision == abort for i in participants),
                          any(participant[j].vote == no for j in participants)
                          or any(participant[j].faulty for j in participants)
                          or coordinator.faulty))


def AC4():
    return always(all(implies(participant[i].decision == commit, always(participant[i].decision == commit))
                      for i in participants)
                  and all(implies(participant[j].decision == abort, always(participant[j].decision == abort))
                          for j in participants))


def AC3_2():
    return eventually(all(participant[i].decision in {abort, commit} for i in participants)
                      or any(participant[j].faulty for j in participants)
                      or coordinator.faulty)


def AC5():
    return eventually(all(participant[i].decision in {abort, commit} or participant[i].faulty
                          for i in participants))
