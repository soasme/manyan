"""The abstraction of German's protocol by Chou, Mannava and Park, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/GermanProtocol/GermanCMPWithMutex.tla
"""

NODE = Constant()
Other = Constant()
NoNode = Constant()

assume(Other not in NODE)
assume(NoNode not in NODE and NoNode != Other)

CacheState = {"I", "S", "E"}

cache = Variable()
chan1 = Variable()
chan2 = Variable()
chan3 = Variable()
invSet = Variable()
shrSet = Variable()
exGntd = Variable()
curCmd = Variable()
curPtr = Variable()

vars_ = (cache, chan1, chan2, chan3, invSet, shrSet, exGntd, curCmd, curPtr)
PTRS = NODE | {Other, NoNode}


def TypeOK():
    return (cache in functions(NODE, CacheState)
            and chan1 in functions(NODE, {"Empty", "ReqS", "ReqE"})
            and chan2 in functions(NODE, {"Empty", "Inv", "GntS", "GntE"})
            and chan3 in functions(NODE, {"Empty", "InvAck"})
            and invSet.issubset(NODE)
            and shrSet.issubset(NODE)
            and exGntd in BOOLEAN
            and curCmd in {"Empty", "ReqS", "ReqE"}
            and curPtr in PTRS)


def Init():
    return (cache == {i: "I" for i in NODE}
            and chan1 == {i: "Empty" for i in NODE}
            and chan2 == {i: "Empty" for i in NODE}
            and chan3 == {i: "Empty" for i in NODE}
            and invSet == set()
            and shrSet == set()
            and exGntd == False
            and curCmd == "Empty"
            and curPtr == NoNode)


def SendReq(i):
    return (chan1[i] == "Empty"
            and any(cache[i] in ({"I"} if c == "ReqS" else {"I", "S"})
                    and chan1_next == {**chan1, i: c}
                    for c in {"ReqS", "ReqE"})
            and unchanged(cache, chan2, chan3, invSet, shrSet, exGntd, curCmd, curPtr))


def RecvReq(i):
    return (curCmd == "Empty"
            and chan1[i] in {"ReqS", "ReqE"}
            and curCmd_next == chan1[i]
            and curPtr_next == i
            and chan1_next == {**chan1, i: "Empty"}
            and invSet_next == shrSet
            and unchanged(cache, chan2, chan3, shrSet, exGntd))


def SendInv(i):
    return (chan2[i] == "Empty"
            and i in invSet
            and (curCmd == "ReqE" or (curCmd == "ReqS" and exGntd == True))
            and chan2_next == {**chan2, i: "Inv"}
            and invSet_next == invSet.difference({i})
            and unchanged(cache, chan1, chan3, shrSet, exGntd, curCmd, curPtr))


def SendInvAck(i):
    return (chan2[i] == "Inv"
            and chan3[i] == "Empty"
            and chan2_next == {**chan2, i: "Empty"}
            and chan3_next == {**chan3, i: "InvAck"}
            and cache_next == {**cache, i: "I"}
            and unchanged(chan1, invSet, shrSet, exGntd, curCmd, curPtr))


def RecvInvAck(i):
    return (chan3[i] == "InvAck"
            and curCmd != "Empty"
            and chan3_next == {**chan3, i: "Empty"}
            and shrSet_next == shrSet.difference({i})
            and exGntd_next == False
            and unchanged(cache, chan1, chan2, invSet, curCmd, curPtr))


def SendGnt(i):
    return (curCmd in {"ReqS", "ReqE"}
            and curPtr == i
            and chan2[i] == "Empty"
            and exGntd == False
            and implies(curCmd == "ReqE", shrSet == set())
            and chan2_next == {**chan2, i: "GntS" if curCmd == "ReqS" else "GntE"}
            and shrSet_next == shrSet | {i}
            and exGntd_next == (curCmd == "ReqE")
            and curCmd_next == "Empty"
            and curPtr_next == NoNode
            and unchanged(cache, chan1, chan3, invSet))


def RecvGnt(i):
    return (chan2[i] in {"GntS", "GntE"}
            and cache_next == {**cache, i: "S" if chan2[i] == "GntS" else "E"}
            and chan2_next == {**chan2, i: "Empty"}
            and unchanged(chan1, chan3, invSet, shrSet, exGntd, curCmd, curPtr))


def OfNode(i):
    return SendReq(i) or RecvReq(i) or SendInv(i) or SendInvAck(i) or RecvInvAck(i) or SendGnt(i) or RecvGnt(i)


# Other stands for the nodes left out of NODE
def ABS_RecvReq():
    return (curCmd == "Empty"
            and any(curCmd_next == c for c in {"ReqS", "ReqE"})
            and curPtr_next == Other
            and invSet_next == shrSet
            and unchanged(cache, chan1, chan2, chan3, shrSet, exGntd))


def ABS_SendGnt():
    return (curCmd in {"ReqS", "ReqE"}
            and curPtr == Other
            and exGntd == False
            and implies(curCmd == "ReqE", shrSet == set())
            and exGntd_next == (curCmd == "ReqE")
            and curCmd_next == "Empty"
            and curPtr_next == NoNode
            and unchanged(cache, chan1, chan2, chan3, invSet, shrSet))


def ABS_RecvInvAck():
    return (curCmd != "Empty"
            and exGntd == True
            and all(cache[j] != "E" and chan2[j] != "GntE" and chan3[j] != "InvAck" for j in NODE)
            and exGntd_next == False
            and unchanged(cache, chan1, chan2, chan3, invSet, shrSet, curCmd, curPtr))


def Next():
    return any(OfNode(i) for i in NODE) or ABS_RecvReq() or ABS_SendGnt() or ABS_RecvInvAck()


def Spec():
    return Init() and always(step(Next(), vars_))


def Coherence():
    return all(implies(i != j,
                       implies(cache[i] == "E", cache[j] == "I")
                       and implies(cache[i] == "S", cache[j] in {"I", "S"}))
               for i in NODE for j in NODE)


def Lemma_1():
    return all(implies(chan3[i] == "InvAck" and curCmd != "Empty" and exGntd == True,
                       all(cache[j] != "E" and chan2[j] != "GntE" and chan3[j] != "InvAck"
                           for j in NODE.difference({i})))
               for i in NODE)
