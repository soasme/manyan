"""The Slush metastable consensus protocol, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/SlushProtocol/Slush.tla
"""

from Naturals import *
from FiniteSets import *
from Sequences import *

Node = Constant()
SlushLoopProcess = Constant()
SlushQueryProcess = Constant()
HostMapping = Constant()
SlushIterationCount = Constant()
SampleSetSize = Constant()
PickFlipThreshold = Constant()

assume(Cardinality(Node) == Cardinality(SlushLoopProcess)
       and Cardinality(Node) == Cardinality(SlushQueryProcess)
       and SlushIterationCount in Nat
       and SampleSetSize in Nat
       and PickFlipThreshold in Nat)
assume(Cardinality(Node) == Cardinality(HostMapping)
       and all(Cardinality(mapping) == 3
               and any(e in Node for e in mapping)
               and any(e in SlushLoopProcess for e in mapping)
               and any(e in SlushQueryProcess for e in mapping)
               for mapping in HostMapping))

HostOf = {pid: choose(n for n in Node if any(n in mapping and pid in mapping for mapping in HostMapping))
          for pid in SlushLoopProcess | SlushQueryProcess}

pick = Variable()
message = Variable()
pc = Variable()

Red = "Red"
Blue = "Blue"
Color = {Red, Blue}
NoColor = choose(lambda c: c not in Color)
QueryMessageType = "QueryMessageType"
QueryReplyMessageType = "QueryReplyMessageType"
TerminationMessageType = "TerminationMessageType"
QueryMessage = records(type={QueryMessageType}, src=SlushLoopProcess, dst=SlushQueryProcess, color=Color)
QueryReplyMessage = records(type={QueryReplyMessageType}, src=SlushQueryProcess, dst=SlushLoopProcess, color=Color)
TerminationMessage = records(type={TerminationMessageType}, pid=SlushLoopProcess)
Message = QueryMessage | QueryReplyMessage | TerminationMessage
NoMessage = choose(lambda m: m not in Message)


def TypeInvariant():
    return pick in functions(Node, Color | {NoColor}) and message.issubset(Message)


def PendingQueryMessage(pid):
    return {m for m in message if m.type == QueryMessageType and m.dst == pid}


def PendingQueryReplyMessage(pid):
    return {m for m in message if m.type == QueryReplyMessageType and m.dst == pid}


def Terminate():
    return message == TerminationMessage


def Pick(pid):
    return pick[HostOf[pid]]


sampleSet = Variable()
loopVariant = Variable()
vars_ = (pick, message, pc, sampleSet, loopVariant)

ProcSet = SlushQueryProcess | SlushLoopProcess | {"ClientRequest"}


def Init():
    return (pick == {node: NoColor for node in Node}
            and message == set()
            and sampleSet == {self: set() for self in SlushLoopProcess}
            and loopVariant == {self: 0 for self in SlushLoopProcess}
            and pc == {self: case((self in SlushQueryProcess, "QueryReplyLoop"),
                                  (self in SlushLoopProcess, "RequireColorAssignment"),
                                  (self == "ClientRequest", "ClientRequestLoop"))
                       for self in ProcSet})


def QueryReplyLoop(self):
    return (pc[self] == "QueryReplyLoop"
            and (pc_next == {**pc, self: "WaitForQueryMessageOrTermination"}
                 if not Terminate() else
                 pc_next == {**pc, self: "Done"})
            and unchanged(pick, message, sampleSet, loopVariant))


def WaitForQueryMessageOrTermination(self):
    return (pc[self] == "WaitForQueryMessageOrTermination"
            and (PendingQueryMessage(self) != set() or Terminate())
            and (pc_next == {**pc, self: "QueryReplyLoop"}
                 if Terminate() else
                 pc_next == {**pc, self: "RespondToQueryMessage"})
            and unchanged(pick, message, sampleSet, loopVariant))


def Reply(self, msg, color):
    return (pick_next == {**pick, HostOf[self]: color}
            and message_next == (message.difference({msg}))
            | {{"type": QueryReplyMessageType, "src": self, "dst": msg.src, "color": color}})


def RespondToQueryMessage(self):
    return (pc[self] == "RespondToQueryMessage"
            and any(Reply(self, msg, msg.color if Pick(self) == NoColor else Pick(self))
                    for msg in PendingQueryMessage(self))
            and pc_next == {**pc, self: "QueryReplyLoop"}
            and unchanged(sampleSet, loopVariant))


def SlushQuery(self):
    return QueryReplyLoop(self) or WaitForQueryMessageOrTermination(self) or RespondToQueryMessage(self)


def RequireColorAssignment(self):
    return (pc[self] == "RequireColorAssignment"
            and Pick(self) != NoColor
            and pc_next == {**pc, self: "ExecuteSlushLoop"}
            and unchanged(pick, message, sampleSet, loopVariant))


def ExecuteSlushLoop(self):
    return (pc[self] == "ExecuteSlushLoop"
            and (pc_next == {**pc, self: "QuerySampleSet"}
                 if loopVariant[self] < SlushIterationCount else
                 pc_next == {**pc, self: "SlushLoopTermination"})
            and unchanged(pick, message, sampleSet, loopVariant))


def SampleSets(self):
    otherNodes = Node.difference({HostOf[self]})
    otherQueryProcesses = {pid for pid in SlushQueryProcess if HostOf[pid] in otherNodes}
    return {pidSet for pidSet in subsets(otherQueryProcesses) if Cardinality(pidSet) == SampleSetSize}


def Ask(self, possibleSampleSet):
    return (sampleSet_next == {**sampleSet, self: possibleSampleSet}
            and message_next == message | {{"type": QueryMessageType, "src": self, "dst": pid, "color": Pick(self)}
                                           for pid in sampleSet_next[self]})


def QuerySampleSet(self):
    return (pc[self] == "QuerySampleSet"
            and any(Ask(self, possibleSampleSet) for possibleSampleSet in SampleSets(self))
            and pc_next == {**pc, self: "TallyQueryReplies"}
            and unchanged(pick, loopVariant))


def Flip(self):
    redTally = Cardinality({msg for msg in PendingQueryReplyMessage(self)
                            if msg.src in sampleSet[self] and msg.color == Red})
    blueTally = Cardinality({msg for msg in PendingQueryReplyMessage(self)
                             if msg.src in sampleSet[self] and msg.color == Blue})
    return (pick_next == {**pick, HostOf[self]: Red} if redTally >= PickFlipThreshold else
            (pick_next == {**pick, HostOf[self]: Blue} if blueTally >= PickFlipThreshold else
             True and pick_next == pick))


def TallyQueryReplies(self):
    return (pc[self] == "TallyQueryReplies"
            and all(any(msg.src == pid for msg in PendingQueryReplyMessage(self)) for pid in sampleSet[self])
            and Flip(self)
            and message_next == message.difference({msg for msg in message
                                                    if msg.type == QueryReplyMessageType
                                                    and msg.src in sampleSet[self]
                                                    and msg.dst == self})
            and sampleSet_next == {**sampleSet, self: set()}
            and loopVariant_next == {**loopVariant, self: loopVariant[self] + 1}
            and pc_next == {**pc, self: "ExecuteSlushLoop"})


def SlushLoopTermination(self):
    return (pc[self] == "SlushLoopTermination"
            and message_next == message | {{"type": TerminationMessageType, "pid": self}}
            and pc_next == {**pc, self: "Done"}
            and unchanged(pick, sampleSet, loopVariant))


def SlushLoop(self):
    return (RequireColorAssignment(self) or ExecuteSlushLoop(self) or QuerySampleSet(self)
            or TallyQueryReplies(self) or SlushLoopTermination(self))


def ClientRequestLoop():
    return (pc["ClientRequest"] == "ClientRequestLoop"
            and (pc_next == {**pc, "ClientRequest": "AssignColorToNode"}
                 if any(pick[n] == NoColor for n in Node) else
                 pc_next == {**pc, "ClientRequest": "Done"})
            and unchanged(pick, message, sampleSet, loopVariant))


def AssignColorToNode():
    return (pc["ClientRequest"] == "AssignColorToNode"
            and any(any(pick_next == {**pick, node: color} if pick[node] == NoColor else
                        True and pick_next == pick
                        for color in Color)
                    for node in Node)
            and pc_next == {**pc, "ClientRequest": "ClientRequestLoop"}
            and unchanged(message, sampleSet, loopVariant))


def ClientRequest():
    return ClientRequestLoop() or AssignColorToNode()


def Terminating():
    return all(pc[self] == "Done" for self in ProcSet) and unchanged(vars_)


def Next():
    return (ClientRequest()
            or any(SlushQuery(self) for self in SlushQueryProcess)
            or any(SlushLoop(self) for self in SlushLoopProcess)
            or Terminating())


def Spec():
    return Init() and always(step(Next(), vars_))


def Termination():
    return eventually(all(pc[self] == "Done" for self in ProcSet))
