"""Nodes that agree on which of them takes a checkpoint, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/CheckpointCoordination/CheckpointCoordination.tla
"""

from Naturals import *
from FiniteSets import *
from Sequences import *

Node = Constant()
Majority = Constant()

IsNodeUp = Variable()
NetworkPath = Variable()
Leader = Variable()
ReplicatedLog = Variable()
ExecutionCounter = Variable()
LastVotePayload = Variable()
CurrentLease = Variable()
CanTakeCheckpoint = Variable()
IsTakingCheckpoint = Variable()
TimeoutCounter = Variable()
LatestCheckpoint = Variable()

EnvironmentVars = (IsNodeUp, NetworkPath)
PaxosVars = (Leader, ReplicatedLog, ExecutionCounter, LastVotePayload)
CheckpointVars = (CurrentLease, CanTakeCheckpoint, IsTakingCheckpoint, TimeoutCounter, LatestCheckpoint)
AllVars = (IsNodeUp, NetworkPath, Leader, ReplicatedLog, ExecutionCounter, LastVotePayload, CurrentLease,
           CanTakeCheckpoint, IsTakingCheckpoint, TimeoutCounter, LatestCheckpoint)

NoNode = choose(lambda n: n not in Node)
Log = Seq(Node | {NoNode})
LogIndex = Nat.difference({0})
MinLogIndex = 1
BlankLog = {i: NoNode for i in LogIndex}
LogCheckpoint = records(log=Log, counter=LogIndex)
CheckpointLease = records(node=Node, counter=LogIndex)
NoCheckpointLease = choose(lambda lease: lease not in CheckpointLease)


def ReadLog(node, index):
    return ReplicatedLog[node][index] if index in domain(ReplicatedLog[node]) else NoNode


def WriteLog(node, index, value):
    return {**{i: ReadLog(node, i) for i in LogIndex}, index: value}


def MergeLogs(srcNode, dstNode):
    return {i: ReadLog(dstNode, i) if ReadLog(dstNode, i) != NoNode else ReadLog(srcNode, i) for i in LogIndex}


OpenIndices = {i for i in LogIndex if all(ReadLog(n, i) == NoNode for n in Node)}
FirstOpenIndex = choose(index for index in OpenIndices if all(index <= other for other in OpenIndices))


def TypeInvariant():
    return (IsNodeUp in functions(Node, BOOLEAN)
            and NetworkPath in functions(product(Node, Node), BOOLEAN)
            and Leader in Node | {NoNode}
            and ReplicatedLog in functions(Node, Log)
            and ExecutionCounter in functions(Node, LogIndex)
            and LastVotePayload in functions(Node, LogIndex)
            and CurrentLease in functions(Node, CheckpointLease | {NoCheckpointLease})
            and CanTakeCheckpoint in functions(Node, BOOLEAN)
            and IsTakingCheckpoint in functions(Node, BOOLEAN)
            and TimeoutCounter in LogIndex
            and LatestCheckpoint in LogCheckpoint)


def SafetyInvariant():
    return (implies(Leader != NoNode,
                    not CanTakeCheckpoint[Leader]
                    and not IsTakingCheckpoint[Leader]
                    and implies(CurrentLease[Leader] == NoCheckpointLease,
                                all(not CanTakeCheckpoint[n] and not IsTakingCheckpoint[n] for n in Node))
                    and implies(CurrentLease[Leader] != NoCheckpointLease,
                                all(implies(CanTakeCheckpoint[n] or IsTakingCheckpoint[n], CurrentLease[Leader].node == n)
                                    for n in Node)))
            and all(implies(CanTakeCheckpoint[n1] and CanTakeCheckpoint[n2], n1 == n2)
                    and implies(IsTakingCheckpoint[n1] and IsTakingCheckpoint[n2], n1 == n2)
                    for n1 in Node for n2 in Node)
            and all(implies(IsTakingCheckpoint[n], CanTakeCheckpoint[n])
                    and implies(CanTakeCheckpoint[n], CurrentLease[n] != NoCheckpointLease)
                    and implies(CanTakeCheckpoint[n], CurrentLease[n].node == n)
                    and implies(CanTakeCheckpoint[n], CurrentLease[n].counter >= TimeoutCounter)
                    for n in Node)
            and all(all(ReadLog(n1, i) == NoNode or ReadLog(n2, i) == NoNode or ReadLog(n1, i) == ReadLog(n2, i)
                        for n1 in Node for n2 in Node)
                    for i in LogIndex))


def TemporalInvariant():
    return (eventually(any(CanTakeCheckpoint[n] for n in Node))
            and all(leads_to(CanTakeCheckpoint[n],
                             IsTakingCheckpoint[n] or not IsNodeUp[n] or CurrentLease[n].counter < TimeoutCounter)
                    for n in Node)
            and all(leads_to(IsTakingCheckpoint[n],
                             LastVotePayload[n] == ExecutionCounter[n] or not IsNodeUp[n]
                             or CurrentLease[n].counter < TimeoutCounter)
                    for n in Node)
            and eventually(LatestCheckpoint != BlankLog))


def ConnectedOneWay(src, dst):
    return IsNodeUp[src] and IsNodeUp[dst] and NetworkPath[src, dst]


def Connected(src, dst):
    return ConnectedOneWay(src, dst) and ConnectedOneWay(dst, src)


HaveQuorumFrom = {leader: IsNodeUp[leader] and Cardinality({n for n in Node if Connected(leader, n)}) >= Majority
                  for leader in Node}


def HaveQuorum():
    return Leader != NoNode and HaveQuorumFrom[Leader]


def NodeFailure(n):
    return (IsNodeUp_next == {**IsNodeUp, n: False}
            and Leader_next == (NoNode if n == Leader else Leader)
            and ExecutionCounter_next == {**ExecutionCounter, n: MinLogIndex}
            and LastVotePayload_next == {**LastVotePayload, n: MinLogIndex}
            and CurrentLease_next == {**CurrentLease, n: NoCheckpointLease}
            and CanTakeCheckpoint_next == {**CanTakeCheckpoint, n: False}
            and IsTakingCheckpoint_next == {**IsTakingCheckpoint, n: False}
            and unchanged(NetworkPath)
            and unchanged(ReplicatedLog)
            and unchanged(TimeoutCounter, LatestCheckpoint))


def NodeRecovery(n):
    return (not IsNodeUp[n]
            and IsNodeUp_next == {**IsNodeUp, n: True}
            and ReplicatedLog_next == {**ReplicatedLog,
                                       n: concat(SubSeq(LatestCheckpoint.log, MinLogIndex, LatestCheckpoint.counter - 1),
                                                 SubSeq(prior, LatestCheckpoint.counter, Len(prior)))}
            and ExecutionCounter_next == {**ExecutionCounter, n: LatestCheckpoint.counter}
            and LastVotePayload_next == {**LastVotePayload, n: MinLogIndex}
            and CurrentLease_next == {**CurrentLease, n: NoCheckpointLease}
            and CanTakeCheckpoint_next == {**CanTakeCheckpoint, n: False}
            and IsTakingCheckpoint_next == {**IsTakingCheckpoint, n: False}
            and unchanged(NetworkPath)
            and unchanged(Leader)
            and unchanged(TimeoutCounter, LatestCheckpoint))


def NetworkFailure(src, dst):
    return (src != dst
            and NetworkPath_next == {**NetworkPath, (src, dst): False}
            and unchanged(IsNodeUp)
            and unchanged(PaxosVars)
            and unchanged(CheckpointVars))


def NetworkRecovery(src, dst):
    return (NetworkPath_next == {**NetworkPath, (src, dst): True}
            and unchanged(IsNodeUp)
            and unchanged(PaxosVars)
            and unchanged(CheckpointVars))


def ElectLeader(n):
    return (Leader == NoNode
            and IsNodeUp[n]
            and not IsTakingCheckpoint[n]
            and HaveQuorumFrom[n]
            and ExecutionCounter[n] == FirstOpenIndex
            and Leader_next == n
            and CanTakeCheckpoint_next == {**CanTakeCheckpoint, n: False}
            and unchanged(EnvironmentVars)
            and unchanged(ReplicatedLog, ExecutionCounter, LastVotePayload)
            and unchanged(CurrentLease, IsTakingCheckpoint, TimeoutCounter, LatestCheckpoint))


def ShouldReplaceLease(currentLease):
    return (currentLease.counter < TimeoutCounter
            or Connected(Leader, currentLease.node) and currentLease.counter < LastVotePayload[currentLease.node])


def SendReplicatedRequest(prospect):
    currentLease = CurrentLease[Leader]
    index = FirstOpenIndex
    return (HaveQuorum()
            and Leader != prospect
            and Connected(Leader, prospect)
            and implies(currentLease != NoCheckpointLease, ShouldReplaceLease(currentLease))
            and ReplicatedLog_next == {n: WriteLog(n, index, prospect) if ConnectedOneWay(Leader, n) else ReplicatedLog[n]
                                       for n in Node}
            and CurrentLease_next == {**CurrentLease, Leader: {"node": prospect, "counter": index}}
            and unchanged(EnvironmentVars)
            and unchanged(Leader, ExecutionCounter, LastVotePayload)
            and unchanged(CanTakeCheckpoint, IsTakingCheckpoint, TimeoutCounter, LatestCheckpoint))


def PropagateReplicatedRequest(src, dst):
    return (ConnectedOneWay(src, dst)
            and ReplicatedLog_next == {**ReplicatedLog, dst: MergeLogs(src, dst)}
            and unchanged(EnvironmentVars)
            and unchanged(Leader, ExecutionCounter, LastVotePayload)
            and unchanged(CheckpointVars))


def ProcessReplicatedRequest(n):
    request = ReadLog(n, ExecutionCounter[n])
    isTimedOut = ExecutionCounter[n] < TimeoutCounter
    return (IsNodeUp[n]
            and not IsTakingCheckpoint[n]
            and request != NoNode
            and CanTakeCheckpoint_next == {**CanTakeCheckpoint, n: Leader != n and n == request and not isTimedOut}
            and CurrentLease_next == (CurrentLease if n == Leader else
                                      {**CurrentLease,
                                       n: NoCheckpointLease if isTimedOut
                                       else {"node": request, "counter": ExecutionCounter[n]}})
            and ExecutionCounter_next == {**ExecutionCounter, n: prior + 1}
            and unchanged(EnvironmentVars)
            and unchanged(Leader, ReplicatedLog, LastVotePayload)
            and unchanged(IsTakingCheckpoint, TimeoutCounter, LatestCheckpoint))


def StartCheckpoint(n):
    return (CanTakeCheckpoint[n]
            and IsTakingCheckpoint_next == {**IsTakingCheckpoint, n: True}
            and unchanged(EnvironmentVars)
            and unchanged(PaxosVars)
            and unchanged(CurrentLease, CanTakeCheckpoint, TimeoutCounter, LatestCheckpoint))


def FinishCheckpoint(n):
    return (IsTakingCheckpoint[n]
            and LastVotePayload_next == {**LastVotePayload, n: ExecutionCounter[n]}
            and CurrentLease_next == {**CurrentLease, n: NoCheckpointLease}
            and CanTakeCheckpoint_next == {**CanTakeCheckpoint, n: False}
            and IsTakingCheckpoint_next == {**IsTakingCheckpoint, n: False}
            and LatestCheckpoint_next == {"log": SubSeq(ReplicatedLog[n], MinLogIndex, ExecutionCounter[n] - 1),
                                          "counter": ExecutionCounter[n]}
            and unchanged(EnvironmentVars)
            and unchanged(Leader, ReplicatedLog, ExecutionCounter)
            and unchanged(TimeoutCounter))


def TriggerTimeout():
    return (any(ReadLog(n, TimeoutCounter) != NoNode for n in Node)
            and TimeoutCounter_next == TimeoutCounter + 1
            and CanTakeCheckpoint_next == {n: CanTakeCheckpoint[n] and CurrentLease[n].counter > TimeoutCounter
                                           for n in Node}
            and IsTakingCheckpoint_next == {n: IsTakingCheckpoint[n] and CurrentLease[n].counter > TimeoutCounter
                                            for n in Node}
            and unchanged(EnvironmentVars)
            and unchanged(PaxosVars)
            and unchanged(CurrentLease, LatestCheckpoint))


def Init():
    return (IsNodeUp == {n: True for n in Node}
            and NetworkPath == {(src, dst): True for src in Node for dst in Node}
            and Leader == NoNode
            and ReplicatedLog == {n: BlankLog for n in Node}
            and ExecutionCounter == {n: MinLogIndex for n in Node}
            and LastVotePayload == {n: MinLogIndex for n in Node}
            and CurrentLease == {n: NoCheckpointLease for n in Node}
            and CanTakeCheckpoint == {n: False for n in Node}
            and IsTakingCheckpoint == {n: False for n in Node}
            and TimeoutCounter == MinLogIndex
            and LatestCheckpoint == {"log": BlankLog, "counter": MinLogIndex})


def Next():
    return (any(NodeFailure(n) for n in Node)
            or any(NodeRecovery(n) for n in Node)
            or any(NetworkFailure(src, dst) for src in Node for dst in Node)
            or any(NetworkRecovery(src, dst) for src in Node for dst in Node)
            or any(ElectLeader(n) for n in Node)
            or any(SendReplicatedRequest(n) for n in Node)
            or any(PropagateReplicatedRequest(src, dst) for src in Node for dst in Node)
            or any(ProcessReplicatedRequest(n) for n in Node)
            or any(StartCheckpoint(n) for n in Node)
            or any(FinishCheckpoint(n) for n in Node)
            or TriggerTimeout())


def TemporalAssumptions():
    return (all(WF(AllVars, NodeRecovery(n)) for n in Node)
            and all(WF(AllVars, NetworkRecovery(src, dst)) for src in Node for dst in Node)
            and all(SF(AllVars, ElectLeader(n)) for n in Node)
            and all(SF(AllVars, SendReplicatedRequest(n)) for n in Node)
            and all(SF(AllVars, PropagateReplicatedRequest(src, dst)) for src in Node for dst in Node)
            and all(SF(AllVars, ProcessReplicatedRequest(n)) for n in Node)
            and all(SF(AllVars, StartCheckpoint(n)) for n in Node)
            and all(SF(AllVars, FinishCheckpoint(n)) for n in Node))


def Spec():
    return Init() and always(step(Next(), AllVars)) and TemporalAssumptions()
