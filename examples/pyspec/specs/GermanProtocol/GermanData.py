"""The German cache coherence protocol with data, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/GermanProtocol/GermanData.tla
"""

from Naturals import *
from FiniteSets import *

NODE = Constant()
DATA = Constant()
NoData = Constant()
NoNode = Constant()

assume(NoData not in DATA)
assume(NoNode not in NODE)

CacheState = {"I", "S", "E"}
Payload = DATA | {NoData}

cache = Variable()
chan1 = Variable()
chan2 = Variable()
chan3 = Variable()
invSet = Variable()
shrSet = Variable()
exGntd = Variable()
curCmd = Variable()
curPtr = Variable()
memData = Variable()
auxData = Variable()
vars_ = (cache, chan1, chan2, chan3, invSet, shrSet, exGntd, curCmd, curPtr, memData, auxData)


def TypeOK():
    return (cache in functions(NODE, records(state=CacheState, data=Payload))
            and chan1 in functions(NODE, records(cmd={"Empty", "ReqS", "ReqE"}, data=Payload))
            and chan2 in functions(NODE, records(cmd={"Empty", "Inv", "GntS", "GntE"}, data=Payload))
            and chan3 in functions(NODE, records(cmd={"Empty", "InvAck"}, data=Payload))
            and invSet.issubset(NODE)
            and shrSet.issubset(NODE)
            and exGntd in BOOLEAN
            and curCmd in {"Empty", "ReqS", "ReqE"}
            and curPtr in NODE | {NoNode}
            and memData in DATA
            and auxData in DATA)


def Start(d):
    return (cache == {i: {"state": "I", "data": NoData} for i in NODE}
            and chan1 == {i: {"cmd": "Empty", "data": NoData} for i in NODE}
            and chan2 == {i: {"cmd": "Empty", "data": NoData} for i in NODE}
            and chan3 == {i: {"cmd": "Empty", "data": NoData} for i in NODE}
            and invSet == set()
            and shrSet == set()
            and exGntd == False
            and curCmd == "Empty"
            and curPtr == NoNode
            and memData == d
            and auxData == d)


def Init():
    return any(Start(d) for d in DATA)


def Store(i, d):
    return (cache[i].state == "E"
            and cache_next == {**cache, i: {**prior, "data": d}}
            and auxData_next == d
            and unchanged(chan1, chan2, chan3, invSet, shrSet, exGntd, curCmd, curPtr, memData))


def Ask(i, c):
    return (cache[i].state in ({"I"} if c == "ReqS" else {"I", "S"})
            and chan1_next == {**chan1, i: {**prior, "cmd": c}})


def SendReq(i):
    return (chan1[i].cmd == "Empty"
            and any(Ask(i, c) for c in {"ReqS", "ReqE"})
            and unchanged(cache, chan2, chan3, invSet, shrSet, exGntd, curCmd, curPtr, memData, auxData))


def RecvGnt(i):
    return (chan2[i].cmd in {"GntS", "GntE"}
            and cache_next == {**cache, i: {**prior, "state": "S" if chan2[i].cmd == "GntS" else "E",
                                           "data": chan2[i].data}}
            and chan2_next == {**chan2, i: {**prior, "cmd": "Empty", "data": NoData}}
            and unchanged(chan1, chan3, invSet, shrSet, exGntd, curCmd, curPtr, memData, auxData))


def SendInvAck(i):
    return (chan2[i].cmd == "Inv"
            and chan3[i].cmd == "Empty"
            and chan2_next == {**chan2, i: {**prior, "cmd": "Empty", "data": NoData}}
            and chan3_next == {**chan3, i: {**prior, "cmd": "InvAck",
                                           "data": cache[i].data if cache[i].state == "E" else NoData}}
            and cache_next == {**cache, i: {**prior, "state": "I", "data": NoData}}
            and unchanged(chan1, invSet, shrSet, exGntd, curCmd, curPtr, memData, auxData))


def RecvReq(i):
    return (curCmd == "Empty"
            and chan1[i].cmd in {"ReqS", "ReqE"}
            and curCmd_next == chan1[i].cmd
            and curPtr_next == i
            and chan1_next == {**chan1, i: {**prior, "cmd": "Empty"}}
            and invSet_next == shrSet
            and unchanged(cache, chan2, chan3, shrSet, exGntd, memData, auxData))


def SendInv(i):
    return (chan2[i].cmd == "Empty"
            and i in invSet
            and (curCmd == "ReqE" or (curCmd == "ReqS" and exGntd == True))
            and chan2_next == {**chan2, i: {**prior, "cmd": "Inv"}}
            and invSet_next == invSet.difference({i})
            and unchanged(cache, chan1, chan3, shrSet, exGntd, curCmd, curPtr, memData, auxData))


def RecvInvAck(i):
    return (chan3[i].cmd == "InvAck"
            and curCmd != "Empty"
            and shrSet_next == shrSet.difference({i})
            and ((exGntd_next == False
                  and memData_next == chan3[i].data
                  and chan3_next == {**chan3, i: {**prior, "cmd": "Empty", "data": NoData}})
                 if exGntd == True else
                 (chan3_next == {**chan3, i: {**prior, "cmd": "Empty"}} and unchanged(exGntd, memData)))
            and unchanged(cache, chan1, chan2, invSet, curCmd, curPtr, auxData))


def SendGnt(i):
    return (curCmd in {"ReqS", "ReqE"}
            and curPtr == i
            and chan2[i].cmd == "Empty"
            and exGntd == False
            and implies(curCmd == "ReqE", shrSet == set())
            and chan2_next == {**chan2, i: {**prior, "cmd": "GntS" if curCmd == "ReqS" else "GntE",
                                           "data": memData}}
            and shrSet_next == shrSet | {i}
            and exGntd_next == (curCmd == "ReqE")
            and curCmd_next == "Empty"
            and curPtr_next == NoNode
            and unchanged(cache, chan1, chan3, invSet, memData, auxData))


def Next():
    return (any(Store(i, d) for i in NODE for d in DATA)
            or any(SendReq(i) or RecvReq(i) or SendInv(i) or SendInvAck(i) or RecvInvAck(i)
                   or SendGnt(i) or RecvGnt(i)
                   for i in NODE))


def Spec():
    return Init() and always(step(Next(), vars_))


Abstract = instance("GermanControl",
                    cache={i: cache[i].state for i in NODE},
                    chan1={i: chan1[i].cmd for i in NODE},
                    chan2={i: chan2[i].cmd for i in NODE},
                    chan3={i: chan3[i].cmd for i in NODE})


def Refinement():
    return Abstract.Spec()


def Coherence():
    return all(implies(i != j,
                       implies(cache[i].state == "E", cache[j].state == "I")
                       and implies(cache[i].state == "S", cache[j].state in {"I", "S"}))
               for i in NODE for j in NODE)


def DataProp():
    return (implies(exGntd == False, memData == auxData)
            and all(implies(cache[i].state != "I", cache[i].data == auxData) for i in NODE))


def TransactionConsistency():
    return equiv(curCmd == "Empty", curPtr == NoNode)


def DirectoryAccurate():
    return all(implies(cache[i].state in {"S", "E"}, i in shrSet) for i in NODE)


def Alone(j):
    return (cache[j].state == "I"
            and chan2[j].cmd not in {"GntS", "GntE"}
            and chan3[j].cmd != "InvAck")


def ExclusiveIsolation():
    return all(implies(cache[i].state == "E",
                       exGntd == True and all(Alone(j) for j in NODE.difference({i})))
               for i in NODE)


def Quiet(j):
    return cache[j].state != "E" and chan2[j].cmd != "GntE" and chan3[j].cmd != "InvAck"


def WritebackCarriesLatest():
    return all(implies(chan3[i].cmd == "InvAck" and curCmd != "Empty" and exGntd == True,
                       chan3[i].data == auxData and all(Quiet(j) for j in NODE.difference({i})))
               for i in NODE)


def Fairness():
    return all(SF(vars_, RecvReq(i))
               and WF(vars_, SendInv(i))
               and WF(vars_, SendInvAck(i))
               and WF(vars_, RecvInvAck(i))
               and WF(vars_, SendGnt(i))
               and WF(vars_, RecvGnt(i))
               for i in NODE)


def FairSpec():
    return Spec() and Fairness()


def RequestEventuallyServed():
    return all(leads_to(chan1[i].cmd in {"ReqS", "ReqE"}, chan1[i].cmd == "Empty") for i in NODE)


def SharedRequestEventuallyGranted():
    return all(leads_to(chan1[i].cmd == "ReqS", cache[i].state != "I") for i in NODE)


def ExclusiveRequestEventuallyGranted():
    return all(leads_to(chan1[i].cmd == "ReqE", cache[i].state == "E") for i in NODE)
