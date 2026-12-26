"""The FLASH cache coherence protocol, with one home node, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/FlashProtocol/FlashWithMutex.tla
"""

from Naturals import *
from FiniteSets import *

NODE = Constant()
DATA = Constant()
Undefined = Constant()

assume(Undefined not in NODE and Undefined not in DATA and NODE & DATA == set()
       and NODE != set() and DATA != set() and IsFiniteSet(NODE))

CACHE_STATE = {"CACHE_I", "CACHE_S", "CACHE_E"}
NODE_CMD = {"NODE_None", "NODE_Get", "NODE_GetX"}
UNI_CMD = {"UNI_None", "UNI_Get", "UNI_GetX", "UNI_Put", "UNI_PutX", "UNI_Nak"}
INV_CMD = {"INV_None", "INV_Inv", "INV_InvAck"}
RP_CMD = {"RP_None", "RP_Replace"}
WB_CMD = {"WB_None", "WB_Wb"}
SHWB_CMD = {"SHWB_None", "SHWB_ShWb", "SHWB_FAck"}
NAKC_CMD = {"NAKC_None", "NAKC_Nakc"}
ReqCmd = {"Get", "GetX"}

DataU = DATA | {Undefined}
NodeU = NODE | {Undefined}
UniU = UNI_CMD | {Undefined}

Home = Variable()
Proc = Variable()
Dir = Variable()
MemData = Variable()
UniMsg = Variable()
InvMsg = Variable()
RpMsg = Variable()
WbMsg = Variable()
ShWbMsg = Variable()
NakcMsg = Variable()
CurrData = Variable()
PrevData = Variable()
PendReqSrc = Variable()
PendReqCmd = Variable()
Collecting = Variable()
FwdCmd = Variable()
FwdSrc = Variable()

vars_ = (Home, Proc, Dir, MemData, UniMsg, InvMsg, RpMsg, WbMsg, ShWbMsg, NakcMsg,
         CurrData, PrevData, PendReqSrc, PendReqCmd, Collecting, FwdCmd, FwdSrc)
pendVars = (PendReqSrc, PendReqCmd, Collecting)
fwdVars = (FwdCmd, FwdSrc)


def TypeOK():
    return (Home in NODE
            and Proc in functions(NODE, records(ProcCmd=NODE_CMD, InvMarked=BOOLEAN,
                                                CacheState=CACHE_STATE, CacheData=DataU))
            and Dir in records(Pending=BOOLEAN, Local=BOOLEAN, Dirty=BOOLEAN,
                               HeadVld=BOOLEAN, HeadPtr=NodeU, ShrVld=BOOLEAN,
                               ShrSet=subsets(NODE), InvSet=subsets(NODE))
            and MemData in DATA
            and UniMsg in functions(NODE, records(Cmd=UNI_CMD, Proc=NodeU, Data=DataU))
            and InvMsg in functions(NODE, records(Cmd=INV_CMD))
            and RpMsg in functions(NODE, records(Cmd=RP_CMD))
            and WbMsg in records(Cmd=WB_CMD, Proc=NodeU, Data=DataU)
            and ShWbMsg in records(Cmd=SHWB_CMD, Proc=NodeU, Data=DataU)
            and NakcMsg in records(Cmd=NAKC_CMD)
            and CurrData in DATA
            and PrevData in DATA
            and PendReqSrc in NodeU
            and PendReqCmd in UniU
            and Collecting in BOOLEAN
            and FwdCmd in UNI_CMD
            and FwdSrc in NodeU)


def Init():
    return any(Home == h
               and Proc == {i: {"ProcCmd": "NODE_None", "InvMarked": False,
                                "CacheState": "CACHE_I", "CacheData": Undefined} for i in NODE}
               and Dir == {"Pending": False, "Local": False, "Dirty": False,
                           "HeadVld": False, "HeadPtr": Undefined, "ShrVld": False,
                           "ShrSet": set(), "InvSet": set()}
               and MemData == d
               and UniMsg == {i: {"Cmd": "UNI_None", "Proc": Undefined, "Data": Undefined} for i in NODE}
               and InvMsg == {i: {"Cmd": "INV_None"} for i in NODE}
               and RpMsg == {i: {"Cmd": "RP_None"} for i in NODE}
               and WbMsg == {"Cmd": "WB_None", "Proc": Undefined, "Data": Undefined}
               and ShWbMsg == {"Cmd": "SHWB_None", "Proc": Undefined, "Data": Undefined}
               and NakcMsg == {"Cmd": "NAKC_None"}
               and CurrData == d
               and PrevData == d
               and PendReqSrc == Undefined
               and PendReqCmd == Undefined
               and Collecting == False
               and FwdCmd == "UNI_None"
               and FwdSrc == Undefined
               for h in NODE for d in DATA)


def InvNodes(exclude):
    return {p for p in NODE.difference(exclude)
            if (Dir.ShrVld and p in Dir.ShrSet) or (Dir.HeadVld and Dir.HeadPtr == p)}


def NoOtherSharers(req):
    return implies(Dir.HeadVld, Dir.HeadPtr == req and Dir.ShrSet.issubset({req}))


def ProcHomeInvalid():
    return {**Proc, Home: {**prior, "CacheState": "CACHE_I", "CacheData": Undefined}}


def ProcHomeInvalidMarked():
    return {**Proc, Home: {**prior, "CacheState": "CACHE_I", "CacheData": Undefined,
                           "InvMarked": True if Proc[Home].ProcCmd == "NODE_Get" else Proc[Home].InvMarked}}


def Store(src, data):
    return (Proc[src].CacheState == "CACHE_E"
            and Proc_next == {**Proc, src: {**prior, "CacheData": data}}
            and CurrData_next == data
            and unchanged(Home, Dir, MemData, UniMsg, InvMsg, RpMsg, WbMsg, ShWbMsg, NakcMsg,
                          PrevData, pendVars, fwdVars))


def PI_Remote(src, c):
    return (src != Home
            and Proc[src].ProcCmd == "NODE_None"
            and Proc[src].CacheState == "CACHE_I"
            and Proc_next == {**Proc, src: {**prior, "ProcCmd": "NODE_Get" if c == "Get" else "NODE_GetX"}}
            and UniMsg_next == {**UniMsg, src: {"Cmd": "UNI_Get" if c == "Get" else "UNI_GetX",
                                                "Proc": Home, "Data": Undefined}}
            and unchanged(Home, Dir, MemData, InvMsg, RpMsg, WbMsg, ShWbMsg, NakcMsg,
                          CurrData, PrevData, pendVars, fwdVars))


def PI_Local_Get_Get():
    return (Proc[Home].ProcCmd == "NODE_None"
            and Proc[Home].CacheState == "CACHE_I"
            and not Dir.Pending and Dir.Dirty
            and Proc_next == {**Proc, Home: {**prior, "ProcCmd": "NODE_Get"}}
            and Dir_next == {**Dir, "Pending": True}
            and UniMsg_next == {**UniMsg, Home: {"Cmd": "UNI_Get", "Proc": Dir.HeadPtr, "Data": Undefined}}
            and FwdCmd_next == ("UNI_Get" if Dir.HeadPtr != Home else FwdCmd)
            and PendReqSrc_next == Home
            and PendReqCmd_next == "UNI_Get"
            and Collecting_next == False
            and unchanged(Home, MemData, InvMsg, RpMsg, WbMsg, ShWbMsg, NakcMsg, CurrData, PrevData, FwdSrc))


def PI_Local_Get_Put():
    return (Proc[Home].ProcCmd == "NODE_None"
            and Proc[Home].CacheState == "CACHE_I"
            and not Dir.Pending and not Dir.Dirty
            and Dir_next == {**Dir, "Local": True}
            and Proc_next == {**Proc, Home: {
                "ProcCmd": "NODE_None", "InvMarked": False,
                "CacheState": "CACHE_I" if Proc[Home].InvMarked else "CACHE_S",
                "CacheData": Undefined if Proc[Home].InvMarked else MemData}}
            and unchanged(Home, MemData, UniMsg, InvMsg, RpMsg, WbMsg, ShWbMsg, NakcMsg,
                          CurrData, PrevData, pendVars, fwdVars))


def PI_Local_GetX_GetX():
    return (Proc[Home].ProcCmd == "NODE_None"
            and Proc[Home].CacheState in {"CACHE_I", "CACHE_S"}
            and not Dir.Pending and Dir.Dirty
            and Proc_next == {**Proc, Home: {**prior, "ProcCmd": "NODE_GetX"}}
            and Dir_next == {**Dir, "Pending": True}
            and UniMsg_next == {**UniMsg, Home: {"Cmd": "UNI_GetX", "Proc": Dir.HeadPtr, "Data": Undefined}}
            and FwdCmd_next == ("UNI_GetX" if Dir.HeadPtr != Home else FwdCmd)
            and PendReqSrc_next == Home
            and PendReqCmd_next == "UNI_GetX"
            and Collecting_next == False
            and unchanged(Home, MemData, InvMsg, RpMsg, WbMsg, ShWbMsg, NakcMsg, CurrData, PrevData, FwdSrc))


def PI_Local_GetX_PutX_Inv():
    return (Dir.HeadVld
            and Dir_next == {"Pending": True, "Local": True, "Dirty": True, "HeadVld": False,
                             "HeadPtr": Undefined, "ShrVld": False, "ShrSet": set(), "InvSet": InvNodes({Home})}
            and InvMsg_next == {p: {"Cmd": "INV_Inv" if p in InvNodes({Home}) else "INV_None"} for p in NODE}
            and PendReqSrc_next == Home
            and Collecting_next == True
            and PrevData_next == CurrData)


def PI_Local_GetX_PutX_Grant():
    return (not Dir.HeadVld
            and Dir_next == {**Dir, "Local": True, "Dirty": True}
            and unchanged(InvMsg, PrevData, PendReqSrc, Collecting))


def PI_Local_GetX_PutX():
    return (Proc[Home].ProcCmd == "NODE_None"
            and Proc[Home].CacheState in {"CACHE_I", "CACHE_S"}
            and not Dir.Pending and not Dir.Dirty
            and Proc_next == {**Proc, Home: {"ProcCmd": "NODE_None", "InvMarked": False,
                                             "CacheState": "CACHE_E", "CacheData": MemData}}
            and (PI_Local_GetX_PutX_Inv() or PI_Local_GetX_PutX_Grant())
            and unchanged(Home, MemData, UniMsg, RpMsg, WbMsg, ShWbMsg, NakcMsg, CurrData, PendReqCmd, fwdVars))


def PI_Remote_PutX(dst):
    return (dst != Home
            and Proc[dst].ProcCmd == "NODE_None"
            and Proc[dst].CacheState == "CACHE_E"
            and Proc_next == {**Proc, dst: {**prior, "CacheState": "CACHE_I", "CacheData": Undefined}}
            and WbMsg_next == {"Cmd": "WB_Wb", "Proc": dst, "Data": Proc[dst].CacheData}
            and unchanged(Home, Dir, MemData, UniMsg, InvMsg, RpMsg, ShWbMsg, NakcMsg,
                          CurrData, PrevData, pendVars, fwdVars))


def PI_Local_PutX():
    return (Proc[Home].ProcCmd == "NODE_None"
            and Proc[Home].CacheState == "CACHE_E"
            and Proc_next == {**Proc, Home: {**prior, "CacheState": "CACHE_I", "CacheData": Undefined}}
            and Dir_next == {**Dir, "Dirty": False, "Local": Dir.Local if Dir.Pending else False}
            and MemData_next == Proc[Home].CacheData
            and unchanged(Home, UniMsg, InvMsg, RpMsg, WbMsg, ShWbMsg, NakcMsg, CurrData,
                          PrevData, pendVars, fwdVars))


def PI_Remote_Replace(src):
    return (src != Home
            and Proc[src].ProcCmd == "NODE_None"
            and Proc[src].CacheState == "CACHE_S"
            and Proc_next == {**Proc, src: {**prior, "CacheState": "CACHE_I", "CacheData": Undefined}}
            and RpMsg_next == {**RpMsg, src: {"Cmd": "RP_Replace"}}
            and unchanged(Home, Dir, MemData, UniMsg, InvMsg, WbMsg, ShWbMsg, NakcMsg,
                          CurrData, PrevData, pendVars, fwdVars))


def PI_Local_Replace():
    return (Proc[Home].ProcCmd == "NODE_None"
            and Proc[Home].CacheState == "CACHE_S"
            and Dir_next == {**Dir, "Local": False}
            and Proc_next == {**Proc, Home: {**prior, "CacheState": "CACHE_I", "CacheData": Undefined}}
            and unchanged(Home, MemData, UniMsg, InvMsg, RpMsg, WbMsg, ShWbMsg, NakcMsg,
                          CurrData, PrevData, pendVars, fwdVars))


def NoUni():
    return {"Cmd": "UNI_None", "Proc": Undefined, "Data": Undefined}


def NI_Nak(dst):
    return (UniMsg[dst].Cmd == "UNI_Nak"
            and UniMsg_next == {**UniMsg, dst: NoUni()}
            and Proc_next == {**Proc, dst: {**prior, "ProcCmd": "NODE_None", "InvMarked": False}}
            and unchanged(Home, Dir, MemData, InvMsg, RpMsg, WbMsg, ShWbMsg, NakcMsg,
                          CurrData, PrevData, pendVars, fwdVars))


def NI_Nak_Clear():
    return (NakcMsg.Cmd == "NAKC_Nakc"
            and NakcMsg_next == {"Cmd": "NAKC_None"}
            and Dir_next == {**Dir, "Pending": False}
            and unchanged(Home, Proc, MemData, UniMsg, InvMsg, RpMsg, WbMsg, ShWbMsg,
                          CurrData, PrevData, pendVars, fwdVars))


def NI_Local_Get_Nak(src):
    return (src != Home
            and UniMsg[src].Cmd == "UNI_Get"
            and UniMsg[src].Proc == Home
            and RpMsg[src].Cmd != "RP_Replace"
            and (Dir.Pending
                 or (Dir.Dirty and Dir.Local and Proc[Home].CacheState != "CACHE_E")
                 or (Dir.Dirty and not Dir.Local and Dir.HeadPtr == src))
            and UniMsg_next == {**UniMsg, src: {"Cmd": "UNI_Nak", "Proc": Home, "Data": Undefined}}
            and unchanged(Home, Proc, Dir, MemData, InvMsg, RpMsg, WbMsg, ShWbMsg, NakcMsg,
                          CurrData, PrevData, pendVars, fwdVars))


def NI_Local_Get_Get(src):
    return (src != Home
            and UniMsg[src].Cmd == "UNI_Get"
            and UniMsg[src].Proc == Home
            and RpMsg[src].Cmd != "RP_Replace"
            and not Dir.Pending and Dir.Dirty and not Dir.Local and Dir.HeadPtr != src
            and Dir_next == {**Dir, "Pending": True}
            and UniMsg_next == {**UniMsg, src: {"Cmd": "UNI_Get", "Proc": Dir.HeadPtr, "Data": Undefined}}
            and FwdCmd_next == ("UNI_Get" if Dir.HeadPtr != Home else FwdCmd)
            and PendReqSrc_next == src
            and PendReqCmd_next == "UNI_Get"
            and Collecting_next == False
            and unchanged(Home, Proc, MemData, InvMsg, RpMsg, WbMsg, ShWbMsg, NakcMsg,
                          CurrData, PrevData, FwdSrc))


def NI_Local_Get_Put(src):
    return (src != Home
            and UniMsg[src].Cmd == "UNI_Get"
            and UniMsg[src].Proc == Home
            and RpMsg[src].Cmd != "RP_Replace"
            and not Dir.Pending
            and implies(Dir.Dirty, Dir.Local and Proc[Home].CacheState == "CACHE_E")
            and Dir_next == ({**Dir, "Dirty": False, "HeadVld": True, "HeadPtr": src} if Dir.Dirty else
                             ({**Dir, "ShrVld": True, "ShrSet": Dir.ShrSet | {src}, "InvSet": Dir.ShrSet | {src}}
                              if Dir.HeadVld else {**Dir, "HeadVld": True, "HeadPtr": src}))
            and MemData_next == (Proc[Home].CacheData if Dir.Dirty else MemData)
            and Proc_next == ({**Proc, Home: {**prior, "CacheState": "CACHE_S"}} if Dir.Dirty else Proc)
            and UniMsg_next == ({**UniMsg, src: {"Cmd": "UNI_Put", "Proc": Home, "Data": Proc[Home].CacheData}}
                                if Dir.Dirty else
                                {**UniMsg, src: {"Cmd": "UNI_Put", "Proc": Home, "Data": MemData}})
            and unchanged(Home, InvMsg, RpMsg, WbMsg, ShWbMsg, NakcMsg, CurrData, PrevData, pendVars, fwdVars))


def NI_Remote_Nak(src, dst):
    return (src != dst and dst != Home
            and UniMsg[src].Cmd in {"UNI_Get", "UNI_GetX"}
            and UniMsg[src].Proc == dst
            and Proc[dst].CacheState != "CACHE_E"
            and UniMsg_next == {**UniMsg, src: {"Cmd": "UNI_Nak", "Proc": dst, "Data": Undefined}}
            and NakcMsg_next == {"Cmd": "NAKC_Nakc"}
            and FwdCmd_next == "UNI_None"
            and FwdSrc_next == src
            and unchanged(Home, Proc, Dir, MemData, InvMsg, RpMsg, WbMsg, ShWbMsg, CurrData,
                          PrevData, pendVars))


def NI_Remote_Get_Put(src, dst):
    return (src != dst and dst != Home
            and UniMsg[src].Cmd == "UNI_Get"
            and UniMsg[src].Proc == dst
            and Proc[dst].CacheState == "CACHE_E"
            and Proc_next == {**Proc, dst: {**prior, "CacheState": "CACHE_S"}}
            and UniMsg_next == {**UniMsg, src: {"Cmd": "UNI_Put", "Proc": dst, "Data": Proc[dst].CacheData}}
            and FwdCmd_next == "UNI_None"
            and FwdSrc_next == src
            and ShWbMsg_next == ({"Cmd": "SHWB_ShWb", "Proc": src, "Data": Proc[dst].CacheData}
                                 if src != Home else ShWbMsg)
            and unchanged(Home, Dir, MemData, InvMsg, RpMsg, WbMsg, NakcMsg, CurrData, PrevData, pendVars))


def NI_Local_GetX_Nak(src):
    return (src != Home
            and UniMsg[src].Cmd == "UNI_GetX"
            and UniMsg[src].Proc == Home
            and (Dir.Pending
                 or (Dir.Dirty and Dir.Local and Proc[Home].CacheState != "CACHE_E")
                 or (Dir.Dirty and not Dir.Local and Dir.HeadPtr == src))
            and UniMsg_next == {**UniMsg, src: {"Cmd": "UNI_Nak", "Proc": Home, "Data": Undefined}}
            and unchanged(Home, Proc, Dir, MemData, InvMsg, RpMsg, WbMsg, ShWbMsg, NakcMsg,
                          CurrData, PrevData, pendVars, fwdVars))


def NI_Local_GetX_GetX(src):
    return (src != Home
            and UniMsg[src].Cmd == "UNI_GetX"
            and UniMsg[src].Proc == Home
            and not Dir.Pending and Dir.Dirty and not Dir.Local and Dir.HeadPtr != src
            and Dir_next == {**Dir, "Pending": True}
            and UniMsg_next == {**UniMsg, src: {"Cmd": "UNI_GetX", "Proc": Dir.HeadPtr, "Data": Undefined}}
            and FwdCmd_next == ("UNI_GetX" if Dir.HeadPtr != Home else FwdCmd)
            and PendReqSrc_next == src
            and PendReqCmd_next == "UNI_GetX"
            and Collecting_next == False
            and unchanged(Home, Proc, MemData, InvMsg, RpMsg, WbMsg, ShWbMsg, NakcMsg,
                          CurrData, PrevData, FwdSrc))


def NI_Local_GetX_PutX_Dirty(src):
    return (Dir.Dirty
            and Dir_next == {**Dir, "Local": False, "Dirty": True, "HeadVld": True,
                             "HeadPtr": src, "ShrVld": False, "ShrSet": set(), "InvSet": set()}
            and UniMsg_next == {**UniMsg, src: {"Cmd": "UNI_PutX", "Proc": Home, "Data": Proc[Home].CacheData}}
            and Proc_next == ProcHomeInvalid()
            and unchanged(InvMsg, PrevData, pendVars))


def NI_Local_GetX_PutX_Grant(src):
    return (not Dir.Dirty
            and NoOtherSharers(src)
            and Dir_next == {**Dir, "Local": False, "Dirty": True, "HeadVld": True,
                             "HeadPtr": src, "ShrVld": False, "ShrSet": set(), "InvSet": set()}
            and UniMsg_next == {**UniMsg, src: {"Cmd": "UNI_PutX", "Proc": Home, "Data": MemData}}
            and Proc_next == (ProcHomeInvalidMarked() if Dir.Local else ProcHomeInvalid())
            and unchanged(InvMsg, PrevData, pendVars))


def NI_Local_GetX_PutX_Inv(src):
    return (not Dir.Dirty
            and not NoOtherSharers(src)
            and Dir_next == {"Pending": True, "Local": False, "Dirty": True, "HeadVld": True, "HeadPtr": src,
                             "ShrVld": False, "ShrSet": set(), "InvSet": InvNodes({Home, src})}
            and UniMsg_next == {**UniMsg, src: {"Cmd": "UNI_PutX", "Proc": Home, "Data": MemData}}
            and Proc_next == (ProcHomeInvalidMarked() if Dir.Local else Proc)
            and InvMsg_next == {p: {"Cmd": "INV_Inv" if p in InvNodes({Home, src}) else "INV_None"} for p in NODE}
            and PendReqSrc_next == src
            and PendReqCmd_next == "UNI_GetX"
            and Collecting_next == True
            and PrevData_next == CurrData)


def NI_Local_GetX_PutX(src):
    return (src != Home
            and UniMsg[src].Cmd == "UNI_GetX"
            and UniMsg[src].Proc == Home
            and not Dir.Pending
            and implies(Dir.Dirty, Dir.Local and Proc[Home].CacheState == "CACHE_E")
            and (NI_Local_GetX_PutX_Dirty(src)
                 or NI_Local_GetX_PutX_Grant(src)
                 or NI_Local_GetX_PutX_Inv(src))
            and unchanged(Home, MemData, RpMsg, WbMsg, ShWbMsg, NakcMsg, CurrData, fwdVars))


def NI_Remote_GetX_PutX(src, dst):
    return (src != dst and dst != Home
            and UniMsg[src].Cmd == "UNI_GetX"
            and UniMsg[src].Proc == dst
            and Proc[dst].CacheState == "CACHE_E"
            and Proc_next == {**Proc, dst: {**prior, "CacheState": "CACHE_I", "CacheData": Undefined}}
            and UniMsg_next == {**UniMsg, src: {"Cmd": "UNI_PutX", "Proc": dst, "Data": Proc[dst].CacheData}}
            and FwdCmd_next == "UNI_None"
            and FwdSrc_next == src
            and ShWbMsg_next == ({"Cmd": "SHWB_FAck", "Proc": src, "Data": Undefined}
                                 if src != Home else ShWbMsg)
            and unchanged(Home, Dir, MemData, InvMsg, RpMsg, WbMsg, NakcMsg, CurrData, PrevData, pendVars))


def NI_Local_Put():
    return (UniMsg[Home].Cmd == "UNI_Put"
            and UniMsg_next == {**UniMsg, Home: NoUni()}
            and Dir_next == {**Dir, "Pending": False, "Dirty": False, "Local": True}
            and MemData_next == UniMsg[Home].Data
            and Proc_next == {**Proc, Home: {
                "ProcCmd": "NODE_None", "InvMarked": False,
                "CacheState": "CACHE_I" if Proc[Home].InvMarked else "CACHE_S",
                "CacheData": Undefined if Proc[Home].InvMarked else UniMsg[Home].Data}}
            and unchanged(Home, InvMsg, RpMsg, WbMsg, ShWbMsg, NakcMsg, CurrData, PrevData, pendVars, fwdVars))


def NI_Remote_Put(dst):
    return (dst != Home
            and UniMsg[dst].Cmd == "UNI_Put"
            and UniMsg_next == {**UniMsg, dst: NoUni()}
            and Proc_next == {**Proc, dst: {
                "ProcCmd": "NODE_None", "InvMarked": False,
                "CacheState": "CACHE_I" if Proc[dst].InvMarked else "CACHE_S",
                "CacheData": Undefined if Proc[dst].InvMarked else UniMsg[dst].Data}}
            and unchanged(Home, Dir, MemData, InvMsg, RpMsg, WbMsg, ShWbMsg, NakcMsg,
                          CurrData, PrevData, pendVars, fwdVars))


def NI_Local_PutXAcksDone():
    return (UniMsg[Home].Cmd == "UNI_PutX"
            and UniMsg_next == {**UniMsg, Home: NoUni()}
            and Dir_next == {**Dir, "Pending": False, "Local": True, "HeadVld": False, "HeadPtr": Undefined}
            and Proc_next == {**Proc, Home: {"ProcCmd": "NODE_None", "InvMarked": False,
                                             "CacheState": "CACHE_E", "CacheData": UniMsg[Home].Data}}
            and unchanged(Home, MemData, InvMsg, RpMsg, WbMsg, ShWbMsg, NakcMsg, CurrData,
                          PrevData, pendVars, fwdVars))


def NI_Remote_PutX(dst):
    return (dst != Home
            and UniMsg[dst].Cmd == "UNI_PutX"
            and Proc[dst].ProcCmd == "NODE_GetX"
            and UniMsg_next == {**UniMsg, dst: NoUni()}
            and Proc_next == {**Proc, dst: {"ProcCmd": "NODE_None", "InvMarked": False,
                                            "CacheState": "CACHE_E", "CacheData": UniMsg[dst].Data}}
            and unchanged(Home, Dir, MemData, InvMsg, RpMsg, WbMsg, ShWbMsg, NakcMsg,
                          CurrData, PrevData, pendVars, fwdVars))


def NI_Inv(dst):
    return (dst != Home
            and InvMsg[dst].Cmd == "INV_Inv"
            and InvMsg_next == {**InvMsg, dst: {"Cmd": "INV_InvAck"}}
            and Proc_next == {**Proc, dst: {
                **prior, "CacheState": "CACHE_I", "CacheData": Undefined,
                "InvMarked": True if Proc[dst].ProcCmd == "NODE_Get" else Proc[dst].InvMarked}}
            and unchanged(Home, Dir, MemData, UniMsg, RpMsg, WbMsg, ShWbMsg, NakcMsg,
                          CurrData, PrevData, pendVars, fwdVars))


def NI_InvAck_More(src):
    return (Dir.InvSet.difference({src}) != set()
            and Dir_next == {**Dir, "InvSet": Dir.InvSet.difference({src})}
            and unchanged(Collecting))


def NI_InvAck_Last(src):
    return (Dir.InvSet.difference({src}) == set()
            and Dir_next == {**Dir, "InvSet": Dir.InvSet.difference({src}), "Pending": False,
                             "Local": False if Dir.Local and not Dir.Dirty else Dir.Local}
            and Collecting_next == False)


def NI_InvAck(src):
    return (src != Home
            and InvMsg[src].Cmd == "INV_InvAck"
            and Dir.Pending and src in Dir.InvSet
            and InvMsg_next == {**InvMsg, src: {"Cmd": "INV_None"}}
            and (NI_InvAck_More(src) or NI_InvAck_Last(src))
            and unchanged(Home, Proc, MemData, UniMsg, RpMsg, WbMsg, ShWbMsg, NakcMsg,
                          CurrData, PrevData, PendReqSrc, PendReqCmd, fwdVars))


def NI_Wb():
    return (WbMsg.Cmd == "WB_Wb"
            and WbMsg_next == {"Cmd": "WB_None", "Proc": Undefined, "Data": Undefined}
            and Dir_next == {**Dir, "Dirty": False, "HeadVld": False, "HeadPtr": Undefined}
            and MemData_next == WbMsg.Data
            and unchanged(Home, Proc, UniMsg, InvMsg, RpMsg, ShWbMsg, NakcMsg, CurrData,
                          PrevData, pendVars, fwdVars))


def NI_FAck():
    return (ShWbMsg.Cmd == "SHWB_FAck"
            and ShWbMsg_next == {"Cmd": "SHWB_None", "Proc": Undefined, "Data": Undefined}
            and Dir_next == {**Dir, "Pending": False, "HeadPtr": ShWbMsg.Proc if Dir.Dirty else Dir.HeadPtr}
            and unchanged(Home, Proc, MemData, UniMsg, InvMsg, RpMsg, WbMsg, NakcMsg,
                          CurrData, PrevData, pendVars, fwdVars))


def NI_ShWb():
    return (ShWbMsg.Cmd == "SHWB_ShWb"
            and ShWbMsg_next == {"Cmd": "SHWB_None", "Proc": Undefined, "Data": Undefined}
            and Dir_next == {**Dir, "Pending": False, "Dirty": False, "ShrVld": True,
                             "ShrSet": Dir.ShrSet | {ShWbMsg.Proc}, "InvSet": Dir.ShrSet | {ShWbMsg.Proc}}
            and MemData_next == ShWbMsg.Data
            and unchanged(Home, Proc, UniMsg, InvMsg, RpMsg, WbMsg, NakcMsg, CurrData,
                          PrevData, pendVars, fwdVars))


def NI_Replace(src):
    return (RpMsg[src].Cmd == "RP_Replace"
            and RpMsg_next == {**RpMsg, src: {"Cmd": "RP_None"}}
            and Dir_next == {**Dir, "ShrSet": Dir.ShrSet.difference({src}) if Dir.ShrVld else Dir.ShrSet,
                             "InvSet": Dir.InvSet.difference({src}) if Dir.ShrVld else Dir.InvSet}
            and unchanged(Home, Proc, MemData, UniMsg, InvMsg, WbMsg, ShWbMsg, NakcMsg,
                          CurrData, PrevData, pendVars, fwdVars))


def Next():
    return (any(Store(src, data) for src in NODE for data in DATA)
            or any(any(PI_Remote(src, c) for c in ReqCmd)
                   or PI_Remote_Replace(src)
                   or NI_Local_Get_Nak(src) or NI_Local_Get_Get(src) or NI_Local_Get_Put(src)
                   or NI_Local_GetX_Nak(src) or NI_Local_GetX_GetX(src) or NI_Local_GetX_PutX(src)
                   or NI_InvAck(src) or NI_Replace(src)
                   for src in NODE)
            or any(PI_Remote_PutX(dst)
                   or NI_Nak(dst) or NI_Remote_Put(dst) or NI_Remote_PutX(dst) or NI_Inv(dst)
                   for dst in NODE)
            or any(NI_Remote_Nak(src, dst) or NI_Remote_Get_Put(src, dst) or NI_Remote_GetX_PutX(src, dst)
                   for src in NODE for dst in NODE)
            or PI_Local_Get_Get() or PI_Local_Get_Put()
            or PI_Local_GetX_GetX() or PI_Local_GetX_PutX()
            or PI_Local_PutX() or PI_Local_Replace()
            or NI_Nak_Clear() or NI_Local_Put() or NI_Local_PutXAcksDone()
            or NI_Wb() or NI_FAck() or NI_ShWb())


def Spec():
    return Init() and always(step(Next(), vars_))


def HandleUni(n):
    return (NI_Nak(n)
            or NI_Local_Get_Nak(n) or NI_Local_Get_Get(n) or NI_Local_Get_Put(n)
            or NI_Local_GetX_Nak(n) or NI_Local_GetX_GetX(n) or NI_Local_GetX_PutX(n)
            or NI_Remote_Put(n) or NI_Remote_PutX(n)
            or (n == Home and (NI_Local_Put() or NI_Local_PutXAcksDone()))
            or any(NI_Remote_Nak(n, d) or NI_Remote_Get_Put(n, d) or NI_Remote_GetX_PutX(n, d) for d in NODE))


def HandleInv(n):
    return NI_Inv(n) or NI_InvAck(n)


def HandleShWb():
    return NI_FAck() or NI_ShWb()


def Fairness():
    return (all(WF(vars_, HandleUni(n)) and WF(vars_, HandleInv(n)) and WF(vars_, NI_Replace(n)) for n in NODE)
            and WF(vars_, NI_Nak_Clear())
            and WF(vars_, NI_Wb())
            and WF(vars_, HandleShWb()))


def FairSpec():
    return Init() and always(step(Next(), vars_)) and Fairness()


def ReqProgress():
    return all(leads_to(Proc[n].ProcCmd != "NODE_None", Proc[n].ProcCmd == "NODE_None") for n in NODE)


def DirProgress():
    return leads_to(Dir.Pending, not Dir.Pending)


def UniProgress():
    return all(leads_to(UniMsg[n].Cmd != "UNI_None", UniMsg[n].Cmd == "UNI_None") for n in NODE)


def InvProgress():
    return all(leads_to(InvMsg[n].Cmd != "INV_None", InvMsg[n].Cmd == "INV_None") for n in NODE)


def RpProgress():
    return all(leads_to(RpMsg[n].Cmd == "RP_Replace", RpMsg[n].Cmd == "RP_None") for n in NODE)


def WbProgress():
    return leads_to(WbMsg.Cmd == "WB_Wb", WbMsg.Cmd == "WB_None")


def ShWbProgress():
    return leads_to(ShWbMsg.Cmd != "SHWB_None", ShWbMsg.Cmd == "SHWB_None")


def NakcProgress():
    return leads_to(NakcMsg.Cmd == "NAKC_Nakc", NakcMsg.Cmd == "NAKC_None")


def ReqSuccess():
    return all(leads_to(Proc[n].ProcCmd == "NODE_Get", Proc[n].CacheState != "CACHE_I") for n in NODE)


def CacheStateProp():
    return all(implies(p != q, not (Proc[p].CacheState == "CACHE_E" and Proc[q].CacheState == "CACHE_E"))
               for p in NODE for q in NODE)


def CacheDataProp():
    return all(implies(Proc[p].CacheState == "CACHE_E", Proc[p].CacheData == CurrData)
               and implies(Proc[p].CacheState == "CACHE_S",
                           implies(Collecting, Proc[p].CacheData == PrevData)
                           and implies(not Collecting, Proc[p].CacheData == CurrData))
               for p in NODE)


def MemDataProp():
    return implies(not Dir.Dirty, MemData == CurrData)


def Lemma_1():
    return all(implies(Proc[dst].CacheState == "CACHE_E",
                       Dir.Dirty
                       and WbMsg.Cmd != "WB_Wb"
                       and ShWbMsg.Cmd != "SHWB_ShWb"
                       and all(implies(p != dst, Proc[p].CacheState != "CACHE_E") for p in NODE)
                       and UniMsg[Home].Cmd != "UNI_Put"
                       and all(UniMsg[q].Cmd != "UNI_PutX" for q in NODE))
               for dst in NODE)


def Lemma_2():
    return all(implies(src != dst and dst != Home and UniMsg[src].Cmd == "UNI_Get" and UniMsg[src].Proc == dst,
                       Dir.Pending and not Dir.Local and PendReqSrc == src and FwdCmd == "UNI_Get")
               for src in NODE for dst in NODE)


def Lemma_3():
    return all(implies(src != dst and dst != Home and UniMsg[src].Cmd == "UNI_GetX" and UniMsg[src].Proc == dst,
                       Dir.Pending and not Dir.Local and PendReqSrc == src and FwdCmd == "UNI_GetX")
               for src in NODE for dst in NODE)


def Lemma_4():
    return all(implies(p != Home and InvMsg[p].Cmd == "INV_InvAck",
                       Dir.Pending and Collecting
                       and NakcMsg.Cmd == "NAKC_None" and ShWbMsg.Cmd == "SHWB_None"
                       and all(implies(UniMsg[q].Cmd in {"UNI_Get", "UNI_GetX"}, UniMsg[q].Proc == Home)
                               and implies(UniMsg[q].Cmd == "UNI_PutX", UniMsg[q].Proc == Home and PendReqSrc == q)
                               for q in NODE))
               for p in NODE)


def Lemma_5():
    return all(implies(Proc[p].CacheState == "CACHE_E", Proc[p].CacheData == CurrData) for p in NODE)
