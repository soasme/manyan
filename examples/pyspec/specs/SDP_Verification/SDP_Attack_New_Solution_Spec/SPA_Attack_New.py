"""Single packet authorization in a software defined perimeter, attacked, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/SDP_Verification/SDP_Attack_New_Solution_Spec/SPA_Attack_New.tla
"""

from FiniteSets import *
from Sequences import *
from Naturals import *
from Integers import *
from TLC import *

ClientCfg = Constant()
SDPSvrCfg = Constant()
SvrCfg = Constant()
AttackerCfg = Constant()
MATCH_ANY = Constant()
USER_BASEPORT = Constant()
ATTACKER_BASEPORT = Constant()
NAT_FLAG = Constant()
UNKNOWN_AUTH_ID = Constant()

assume(implies(NAT_FLAG == True, AttackerCfg.SrcIp == ClientCfg.SrcIp and USER_BASEPORT != ATTACKER_BASEPORT))
assume(SDPSvrCfg.IP != ClientCfg.SrcIp and SDPSvrCfg.IP != AttackerCfg.SrcIp)
assume(SvrCfg.IP != ClientCfg.SrcIp and SvrCfg.IP != AttackerCfg.SrcIp)
assume(SvrCfg.IP != SDPSvrCfg.IP)

uState = Variable()
uIP = Variable()
uID = Variable()
Key = Variable()
uTstamp = Variable()
uSDPSvrInfo = Variable()
uSvrInfo = Variable()
uTCPLinkSet = Variable()
uAuthSession = Variable()
uChannel = Variable()
user_vars = (uState, uIP, uID, Key, uTstamp, uSDPSvrInfo, uSvrInfo, uTCPLinkSet, uAuthSession)

SDPSvrState = Variable()
SDPSucSession = Variable()
Account = Variable()
SDPSvrInfo = Variable()
ReplayCount = Variable()
SpoofCount = Variable()
ReplaySession = Variable()
SpoofSession = Variable()
AuthChannel = Variable()
sdpsvr_vars = (SDPSvrState, SDPSucSession, Account, SDPSvrInfo, ReplayCount, SpoofCount, ReplaySession, SpoofSession)

FwState = Variable()
AclRuleSet = Variable()
AgedRuleSet = Variable()
DropPackets = Variable()
FwCtlChannel = Variable()
FwDataChannel = Variable()
fw_vars = (FwState, AclRuleSet, AgedRuleSet, DropPackets)

aState = Variable()
AuthKnowledge = Variable()
aSession = Variable()
aTCPLinkSet = Variable()
sniffCount = Variable()
CapAuthMsg = Variable()
aCounter = Variable()
aIP = Variable()
DataKnowledge = Variable()
CapDataMsg = Variable()
aChannel = Variable()
attacker_vars = (aState, AuthKnowledge, aSession, aTCPLinkSet, sniffCount, CapAuthMsg, aCounter, aIP,
                 DataKnowledge, CapDataMsg)

sState = Variable()
sTCPLinkSet = Variable()
sSvrInfo = Variable()
sChannel = Variable()
server_vars = (sState, sTCPLinkSet, sSvrInfo)

Public_vars = (uChannel, AuthChannel, FwCtlChannel, FwDataChannel, aChannel, sChannel)

vars_ = (user_vars, sdpsvr_vars, fw_vars, attacker_vars, server_vars, Public_vars)


# Range of the community's Functions, and Xor of its Bitwise
def Seq2Set(S):
    return {S[i] for i in domain(S)}


def Xor(x, y, n, m):
    return (0 if m == 0 else
            2 ** n * (((x // 2 ** n) % 2 + (y // 2 ** n) % 2) % 2) + Xor(x, y, n + 1, m // 2))


def SelLocalPort(count, base):
    return choose(x for x in range(count + base, 101 + base) if True)


def Encrypt(d, k):
    return Xor(d, k, 0, d) if d >= k else Xor(k, d, 0, k)


def DeCrypt(d, k):
    return Encrypt(d, k)


def CalcHMAC(n1, n2, n3, n4, n5, n6, n7, key):
    return Encrypt(n1 + n2 + n3 + n4 + n5 + n6 + n7, key)


def UsrInit():
    return (uState == "Start_Auth"
            and uID == ClientCfg.LoginID
            and Key == ClientCfg.Key
            and uIP == ClientCfg.SrcIp
            and uTstamp == 0
            and uSDPSvrInfo == {"IP": SDPSvrCfg.IP, "Port": SDPSvrCfg.Port}
            and uSvrInfo == {"IP": SvrCfg.IP, "Port": SvrCfg.Port}
            and uTCPLinkSet == set()
            and uChannel == ()
            and uAuthSession == set())


def UsrBuildTcpSynPkt():
    return {"sIP": uIP, "sPort": SelLocalPort(uTstamp, USER_BASEPORT) + 1, "dIP": uSvrInfo.IP,
            "dPort": uSvrInfo.Port, "Flg": "TCP_SYN", "Type": "User"}


def UsrConnectServerEnhance():
    return (uState == "Start_Auth"
            and uState_next == "Auth_End_Connecting"
            and uTstamp_next == uTstamp + 1
            and AuthChannel_next == Append(AuthChannel, {
                "MsgID": "SPA_AUTH", "sIP": uIP, "sPort": SelLocalPort(uTstamp, USER_BASEPORT),
                "dIP": uSDPSvrInfo.IP, "dPort": uSDPSvrInfo.Port, "ClientID": uID, "Tstamp": uTstamp,
                "CliIP": Encrypt(uIP, Key),
                "CliPort": Encrypt(SelLocalPort(uTstamp, USER_BASEPORT) + 1, Key),
                "SvrIP": Encrypt(uSvrInfo.IP, Key), "SvrPort": Encrypt(uSvrInfo.Port, Key),
                "HMAC": CalcHMAC(uIP, uID, uTstamp, Encrypt(uIP, Key),
                                 Encrypt(SelLocalPort(uTstamp + 1, USER_BASEPORT), Key),
                                 Encrypt(uSvrInfo.IP, Key), Encrypt(uSvrInfo.Port, Key), Key),
                "Type": "User"})
            and uAuthSession_next == uAuthSession | {Head(AuthChannel_next)}
            and uTCPLinkSet == set()
            and uTCPLinkSet_next == {
                {"sIP": UsrBuildTcpSynPkt().sIP, "sPort": UsrBuildTcpSynPkt().sPort,
                 "dIP": UsrBuildTcpSynPkt().dIP, "dPort": UsrBuildTcpSynPkt().dPort, "State": "SYN_SENT",
                 "Retrans": False}}
            and FwDataChannel_next == Append(FwDataChannel, UsrBuildTcpSynPkt())
            and unchanged(uIP, uID, Key, uSDPSvrInfo, uSvrInfo)
            and unchanged(sdpsvr_vars)
            and unchanged(fw_vars)
            and unchanged(attacker_vars)
            and unchanged(server_vars)
            and unchanged(uChannel, FwCtlChannel, aChannel, sChannel))


def HasMatchLink(p, LinkSet):
    return any(p.sIP == x.dIP and p.sPort == x.dPort and p.dIP == x.sIP and p.dPort == x.sPort for x in LinkSet)


def GetMatchLink(p, LinkSet):
    return choose(x for x in LinkSet
                  if p.sIP == x.dIP and p.sPort == x.dPort and p.dIP == x.sIP and p.dPort == x.sPort)


def EndPointBuildTcpAckPkt(p, t):
    return {"sIP": p.dIP, "sPort": p.dPort, "dIP": p.sIP, "dPort": p.sPort, "Flg": "TCP_ACK", "Type": t}


def UsrRcvSynAck():
    l = GetMatchLink(Head(uChannel), uTCPLinkSet)
    return ((uState == "Auth_End_Connecting" or uState == "Auth_End_Reconnecting")
            and uTCPLinkSet != set()
            and uChannel != ()
            and Head(uChannel).Flg == "TCP_SYN_ACK"
            and Head(uChannel).Type == "User"
            and HasMatchLink(Head(uChannel), uTCPLinkSet)
            and uTCPLinkSet_next == uTCPLinkSet.difference({l}) | {
                {"sIP": l.sIP, "sPort": l.sPort, "dIP": l.dIP, "dPort": l.dPort, "State": "ESTABLISHED",
                 "Retrans": l.Retrans}}
            and uState_next == "Connected"
            and uChannel_next == Tail(uChannel)
            and FwDataChannel_next == Append(FwDataChannel, EndPointBuildTcpAckPkt(Head(uChannel), "User"))
            and unchanged(uIP, uID, Key, uTstamp, uSDPSvrInfo, uSvrInfo, uAuthSession)
            and unchanged(sdpsvr_vars)
            and unchanged(fw_vars)
            and unchanged(attacker_vars)
            and unchanged(server_vars)
            and unchanged(AuthChannel, FwCtlChannel, aChannel, sChannel))


def TcpLnkHasMatchAcl(l, AclSet):
    return any(r.sIP == l.sIP and r.sPort == l.sPort and r.dIP == l.dIP and r.dPort == l.dPort
               and r.action == "Accept"
               for r in AclSet)


def WithDropPkts(x):
    return any(p.sIP == x.sIP and p.sPort == x.sPort and p.dIP == x.dIP and p.dPort == x.dPort
               for p in DropPackets)


def WithOutDropPkts(x):
    return not WithDropPkts(x)


def SYN_Timeout_Lnk():
    return choose(x for x in uTCPLinkSet if x.State == "SYN_SENT" and WithDropPkts(x))


def UsrReConnectServer():
    return (uState == "Auth_End_Connecting"
            and uState_next == "Auth_End_Reconnecting"
            and uTCPLinkSet != set()
            and any(x.State == "SYN_SENT" and WithDropPkts(x) for x in uTCPLinkSet)
            and TcpLnkHasMatchAcl(SYN_Timeout_Lnk(), AclRuleSet)
            and FwDataChannel_next == Append(FwDataChannel, {
                "sIP": SYN_Timeout_Lnk().sIP, "sPort": SYN_Timeout_Lnk().sPort, "dIP": SYN_Timeout_Lnk().dIP,
                "dPort": SYN_Timeout_Lnk().dPort, "Flg": "TCP_SYN", "Type": "User"})
            and uTCPLinkSet_next == uTCPLinkSet.difference({SYN_Timeout_Lnk()}) | {
                {"sIP": SYN_Timeout_Lnk().sIP, "sPort": SYN_Timeout_Lnk().sPort, "dIP": SYN_Timeout_Lnk().dIP,
                 "dPort": SYN_Timeout_Lnk().dPort, "State": SYN_Timeout_Lnk().State, "Retrans": True}}
            and unchanged(uIP, uID, Key, uTstamp, uSDPSvrInfo, uSvrInfo, uAuthSession)
            and unchanged(sdpsvr_vars)
            and unchanged(fw_vars)
            and unchanged(attacker_vars)
            and unchanged(server_vars)
            and unchanged(uChannel, AuthChannel, FwCtlChannel, aChannel, sChannel))


def SDPSvrInit():
    return (SDPSvrState == "Work"
            and SDPSucSession == set()
            and Account == {{"ClientID": ClientCfg.LoginID, "Key": ClientCfg.Key}}
            and SDPSvrInfo == {"IP": SDPSvrCfg.IP, "Port": SDPSvrCfg.Port}
            and AuthChannel == ()
            and ReplayCount == 0
            and SpoofCount == 0
            and ReplaySession == set()
            and SpoofSession == set())


def FindAntiReplay(msg, wnd):
    return any(msg.ClientID == r.ClientID and msg.Tstamp == r.Tstamp for r in wnd)


def SDPSvrAntiReplayAtk():
    return (AuthChannel_next == Tail(AuthChannel)
            and ReplayCount_next == ReplayCount + 1
            and ReplaySession_next == ReplaySession | {Head(AuthChannel)})


def SDPSvrAntiSpoof():
    return (AuthChannel_next == Tail(AuthChannel)
            and SpoofCount_next == SpoofCount + 1
            and SpoofSession_next == SpoofSession | {Head(AuthChannel)})


def GetKey(id_, accounts):
    return choose(a for a in accounts if a.ClientID == id_).Key


def SDPSvrCfgFw(Acl, op):
    return FwCtlChannel_next == Append(FwCtlChannel, {"Rule": Acl, "op": op})


def SpaProcAuth(msg, accounts):
    return any(a.ClientID == msg.ClientID
               and CalcHMAC(msg.sIP, msg.ClientID, msg.Tstamp, msg.CliIP, msg.CliPort, msg.SvrIP, msg.SvrPort,
                            a.Key) == msg.HMAC
               for a in accounts)


def SDPSvrProcSpaAuthEx():
    return (SDPSvrState == "Work"
            and AuthChannel != ()
            and Head(AuthChannel).MsgID == "SPA_AUTH"
            and Head(AuthChannel).dIP == SDPSvrInfo.IP
            and Head(AuthChannel).dPort == SDPSvrInfo.Port
            and (SDPSvrAntiReplayAtk()
                 and unchanged(user_vars)
                 and unchanged(SDPSvrState, SDPSucSession, Account, SDPSvrInfo, SpoofCount, SpoofSession)
                 and unchanged(fw_vars)
                 and unchanged(attacker_vars)
                 and unchanged(server_vars)
                 and unchanged(uChannel, FwCtlChannel, FwDataChannel, aChannel, sChannel)
                 if FindAntiReplay(Head(AuthChannel), SDPSucSession) == True else
                 (SDPSvrAntiSpoof()
                  and unchanged(user_vars)
                  and unchanged(SDPSvrState, SDPSucSession, Account, SDPSvrInfo, ReplayCount, ReplaySession)
                  and unchanged(fw_vars)
                  and unchanged(attacker_vars)
                  and unchanged(server_vars)
                  and unchanged(uChannel, FwCtlChannel, FwDataChannel, aChannel, sChannel)
                  if SpaProcAuth(Head(AuthChannel), Account) == False else
                  SDPSvrCfgFw({"sIP": DeCrypt(Head(AuthChannel).CliIP, GetKey(Head(AuthChannel).ClientID, Account)),
                               "sPort": DeCrypt(Head(AuthChannel).CliPort, GetKey(Head(AuthChannel).ClientID, Account)),
                               "dIP": DeCrypt(Head(AuthChannel).SvrIP, GetKey(Head(AuthChannel).ClientID, Account)),
                               "dPort": DeCrypt(Head(AuthChannel).SvrPort, GetKey(Head(AuthChannel).ClientID, Account)),
                               "protocol": "TCP",
                               "action": "Accept"},
                              "Add")
                  and SDPSucSession_next == SDPSucSession | {Head(AuthChannel)}
                  and AuthChannel_next == Tail(AuthChannel)
                  and unchanged(user_vars)
                  and unchanged(SDPSvrState, Account, SDPSvrInfo, ReplayCount, SpoofCount, ReplaySession,
                                SpoofSession)
                  and unchanged(fw_vars)
                  and unchanged(attacker_vars)
                  and unchanged(server_vars)
                  and unchanged(uChannel, FwDataChannel, aChannel, sChannel))))


def FwInit():
    return (FwCtlChannel == ()
            and FwDataChannel == ()
            and FwState == "Work"
            and AclRuleSet == set()
            and AgedRuleSet == set()
            and DropPackets == set())


def FwProcAclCfg():
    return (FwState == "Work"
            and FwCtlChannel != ()
            and Head(FwCtlChannel).op == "Add"
            and AclRuleSet_next == AclRuleSet | {Head(FwCtlChannel).Rule}
            and FwCtlChannel_next == Tail(FwCtlChannel)
            and unchanged(user_vars)
            and unchanged(sdpsvr_vars)
            and unchanged(attacker_vars)
            and unchanged(server_vars)
            and unchanged(FwState, AgedRuleSet, DropPackets)
            and unchanged(uChannel, AuthChannel, FwDataChannel, aChannel, sChannel))


def AclMatch4Tuple(p, Acl):
    return any(p.sIP == r.sIP and p.dIP == r.dIP and r.sPort != MATCH_ANY and r.sPort == p.sPort
               and p.dPort == r.dPort and r.action == "Accept"
               for r in Acl)


def FwProcEndPointAccessEx():
    return (FwState == "Work"
            and FwDataChannel != ()
            and (Head(FwDataChannel).Flg == "TCP_SYN" or Head(FwDataChannel).Flg == "TCP_ACK")
            and (sChannel_next == Append(sChannel, Head(FwDataChannel))
                 and FwDataChannel_next == Tail(FwDataChannel)
                 and AclRuleSet_next == AclRuleSet
                 and DropPackets_next == DropPackets
                 if AclMatch4Tuple(Head(FwDataChannel), AclRuleSet) else
                 FwDataChannel_next == Tail(FwDataChannel)
                 and AclRuleSet_next == AclRuleSet
                 and sChannel_next == sChannel
                 and DropPackets_next == DropPackets | {Head(FwDataChannel)})
            and unchanged(user_vars)
            and unchanged(sdpsvr_vars)
            and unchanged(attacker_vars)
            and unchanged(FwState, AgedRuleSet)
            and unchanged(server_vars)
            and unchanged(uChannel, AuthChannel, FwCtlChannel, aChannel))


def ServerInit():
    return (sState == "Listen"
            and sSvrInfo == {"IP": SvrCfg.IP, "Port": SvrCfg.Port}
            and sTCPLinkSet == set()
            and sChannel == ())


def NewLink(p, LinkSet):
    return all(x.sIP != p.sIP or x.dIP != p.dIP or x.sPort != p.sPort or x.dPort != p.dPort for x in LinkSet)


def SynAck():
    return {"sIP": Head(sChannel).dIP, "sPort": Head(sChannel).dPort, "dIP": Head(sChannel).sIP,
            "dPort": Head(sChannel).sPort, "Flg": "TCP_SYN_ACK", "Type": Head(sChannel).Type}


def ServerRcvTCPSyn():
    return (sState == "Listen"
            and sChannel != ()
            and Head(sChannel).Flg == "TCP_SYN"
            and Head(sChannel).dIP == sSvrInfo.IP
            and Head(sChannel).dPort == sSvrInfo.Port
            and sChannel_next == Tail(sChannel)
            and (sTCPLinkSet_next == sTCPLinkSet | {
                     {"dIP": Head(sChannel).sIP, "dPort": Head(sChannel).sPort, "sIP": Head(sChannel).dIP,
                      "sPort": Head(sChannel).dPort, "Type": Head(sChannel).Type, "State": "SYN_RCVD"}}
                 and (uChannel_next == Append(uChannel, SynAck()) and aChannel_next == aChannel
                      if Head(sChannel).Type == "User" else
                      aChannel_next == Append(aChannel, SynAck()) and uChannel_next == uChannel)
                 if NewLink(Head(sChannel), sTCPLinkSet) else
                 sTCPLinkSet_next == sTCPLinkSet and aChannel_next == aChannel and uChannel_next == uChannel)
            and unchanged(user_vars)
            and unchanged(sdpsvr_vars)
            and unchanged(attacker_vars)
            and unchanged(sState, sSvrInfo)
            and unchanged(fw_vars)
            and unchanged(AuthChannel, FwCtlChannel, FwDataChannel))


def ServerRcvTcpAck():
    l = GetMatchLink(Head(sChannel), sTCPLinkSet)
    return (sState == "Listen"
            and sChannel != ()
            and Head(sChannel).Flg == "TCP_ACK"
            and HasMatchLink(Head(sChannel), sTCPLinkSet)
            and GetMatchLink(Head(sChannel), sTCPLinkSet).State == "SYN_RCVD"
            and sChannel_next == Tail(sChannel)
            and sTCPLinkSet_next == sTCPLinkSet.difference({l}) | {
                {"sIP": l.sIP, "sPort": l.sPort, "dIP": l.dIP, "dPort": l.dPort, "Type": l.Type,
                 "State": "ESTABLISHED"}}
            and unchanged(user_vars)
            and unchanged(sdpsvr_vars)
            and unchanged(attacker_vars)
            and unchanged(sState, sSvrInfo)
            and unchanged(fw_vars)
            and unchanged(uChannel, AuthChannel, FwCtlChannel, FwDataChannel, aChannel))


def AttackerInit():
    return (aState == "Listen"
            and AuthKnowledge == set()
            and aSession == set()
            and aTCPLinkSet == set()
            and aChannel == ()
            and sniffCount == 0
            and CapAuthMsg == set()
            and aCounter == 0
            and aIP == AttackerCfg.SrcIp
            and DataKnowledge == set()
            and CapDataMsg == set())


def SelectNewAuthMsg(MsgQ, known):
    return (choose(S for S in subsets(Seq2Set(MsgQ)) if all(all(x.Tstamp != y.Tstamp for y in known) for x in S))
            if known != set() else Seq2Set(MsgQ))


def PureChannel(S):
    return SelectSeq(S, lambda x: x.Type == "User")


def AttackerSniffAuthChannel():
    l = PureChannel(AuthChannel)
    return (aState == "Listen"
            and PureChannel(AuthChannel) != ()
            and any(all(l[i].Tstamp != x.Tstamp for x in CapAuthMsg) for i in range(1, Len(l) + 1))
            and AuthKnowledge_next == AuthKnowledge | SelectNewAuthMsg(l, CapAuthMsg)
            and CapAuthMsg_next == CapAuthMsg | SelectNewAuthMsg(l, CapAuthMsg)
            and sniffCount_next == sniffCount + 1
            and unchanged(user_vars)
            and unchanged(sdpsvr_vars)
            and unchanged(fw_vars)
            and unchanged(server_vars)
            and unchanged(aState, aSession, aTCPLinkSet, aCounter, aIP, DataKnowledge, CapDataMsg)
            and unchanged(Public_vars))


def SelectNewDataMsg(MsgQ, known):
    return (choose(S for S in subsets(Seq2Set(MsgQ))
                   if all(all(x.dIP != y.dIP and x.dPort != y.dPort for y in known) for x in S))
            if known != set() else Seq2Set(MsgQ))


def AttackerSniffDataChannel():
    l = PureChannel(FwDataChannel)
    return (aState == "Listen"
            and PureChannel(FwDataChannel) != ()
            and any(all(l[i].dIP != x.dIP and l[i].dPort != x.dPort and l[i].Flg == "TCP_SYN" for x in CapDataMsg)
                    for i in range(1, Len(l) + 1))
            and DataKnowledge_next == DataKnowledge | SelectNewDataMsg(l, CapDataMsg)
            and CapDataMsg_next == CapDataMsg | SelectNewDataMsg(l, CapDataMsg)
            and sniffCount_next == sniffCount + 1
            and unchanged(user_vars)
            and unchanged(sdpsvr_vars)
            and unchanged(fw_vars)
            and unchanged(server_vars)
            and unchanged(aState, AuthKnowledge, aSession, aTCPLinkSet, CapAuthMsg, aCounter, aIP)
            and unchanged(Public_vars))


def SpoofAuthMsg(m):
    return {"MsgID": "SPA_AUTH", "sIP": m.sIP, "sPort": m.sPort, "dIP": m.dIP, "dPort": m.dPort,
            "ClientID": m.ClientID, "Tstamp": m.Tstamp + 1, "CliIP": m.CliIP, "CliPort": m.CliPort, "SvrIP": m.SvrIP, "SvrPort": m.SvrPort,
            "HMAC": m.HMAC, "Type": "Attacker"}


def AttackerSpoofAuth():
    x = choose(x for x in AuthKnowledge if True)
    return (AuthKnowledge != set()
            and AuthChannel_next == Append(AuthChannel, SpoofAuthMsg(x))
            and aSession_next == aSession | {SpoofAuthMsg(x)}
            and AuthKnowledge_next == AuthKnowledge.difference({x})
            and unchanged(user_vars)
            and unchanged(sdpsvr_vars)
            and unchanged(fw_vars)
            and unchanged(server_vars)
            and unchanged(aState, aTCPLinkSet, sniffCount, CapAuthMsg, aCounter, aIP, DataKnowledge, CapDataMsg)
            and unchanged(uChannel, FwCtlChannel, FwDataChannel, aChannel, sChannel))


def ReplayAuthMsg(m):
    return {"MsgID": "SPA_AUTH", "sIP": m.sIP, "sPort": m.sPort, "dIP": m.dIP, "dPort": m.dPort,
            "ClientID": m.ClientID, "Tstamp": m.Tstamp, "CliIP": m.CliIP, "CliPort": m.CliPort, "SvrIP": m.SvrIP, "SvrPort": m.SvrPort,
            "HMAC": m.HMAC, "Type": "Attacker"}


def AttackerReplayAuth():
    x = choose(x for x in AuthKnowledge if True)
    return (AuthKnowledge != set()
            and AuthChannel_next == Append(AuthChannel, ReplayAuthMsg(x))
            and aSession_next == aSession | {ReplayAuthMsg(x)}
            and AuthKnowledge_next == AuthKnowledge.difference({x})
            and unchanged(user_vars)
            and unchanged(sdpsvr_vars)
            and unchanged(fw_vars)
            and unchanged(server_vars)
            and unchanged(aState, aTCPLinkSet, sniffCount, CapAuthMsg, aCounter, aIP, DataKnowledge, CapDataMsg)
            and unchanged(uChannel, FwCtlChannel, FwDataChannel, aChannel, sChannel))


def AttckerBuildTcpSynPktByAuthMsg(m):
    return {"sIP": aIP, "sPort": SelLocalPort(aCounter, ATTACKER_BASEPORT), "dIP": m.SvrIP, "dPort": m.SvrPort,
            "Flg": "TCP_SYN", "Type": "Attacker"}


def Get_aSession4Battck():
    return choose(x for x in aSession if all(x.Tstamp != y.AuthID for y in aTCPLinkSet))


def AttackerBrutalAttck():
    p = AttckerBuildTcpSynPktByAuthMsg(Get_aSession4Battck())
    return (any(all(x.Tstamp != y.AuthID for y in aTCPLinkSet) for x in aSession)
            and aCounter_next == aCounter + 1
            and FwDataChannel_next == Append(FwDataChannel, p)
            and aTCPLinkSet_next == aTCPLinkSet | {
                {"sIP": p.sIP, "sPort": p.sPort, "dIP": p.dIP, "dPort": p.dPort, "State": "SYN_SENT",
                 "AuthID": Get_aSession4Battck().Tstamp}}
            and unchanged(user_vars)
            and unchanged(sdpsvr_vars)
            and unchanged(fw_vars)
            and unchanged(server_vars)
            and unchanged(aState, AuthKnowledge, aSession, sniffCount, CapAuthMsg, aIP, DataKnowledge, CapDataMsg)
            and unchanged(uChannel, AuthChannel, FwCtlChannel, aChannel, sChannel))


def AttckerBuildTcpSynPktByData(p):
    return {"sIP": aIP, "sPort": SelLocalPort(aCounter, ATTACKER_BASEPORT), "dIP": p.dIP, "dPort": p.dPort,
            "Flg": "TCP_SYN", "Type": "Attacker"}


def AttackerProbeSvr():
    p = AttckerBuildTcpSynPktByData(choose(x for x in DataKnowledge if True))
    return (DataKnowledge != set()
            and aCounter_next == aCounter + 1
            and FwDataChannel_next == Append(FwDataChannel, p)
            and aTCPLinkSet_next == aTCPLinkSet | {
                {"sIP": p.sIP, "sPort": p.sPort, "dIP": p.dIP, "dPort": p.dPort, "State": "SYN_SENT",
                 "AuthID": UNKNOWN_AUTH_ID}}
            and DataKnowledge_next == AuthKnowledge.difference({choose(x for x in DataKnowledge if True)})
            and unchanged(user_vars)
            and unchanged(sdpsvr_vars)
            and unchanged(fw_vars)
            and unchanged(server_vars)
            and unchanged(aState, AuthKnowledge, aSession, sniffCount, CapAuthMsg, aIP, CapDataMsg)
            and unchanged(uChannel, AuthChannel, FwCtlChannel, aChannel, sChannel))


def AttackerRcvSynAck():
    l = GetMatchLink(Head(aChannel), aTCPLinkSet)
    return (aTCPLinkSet != set()
            and aChannel != ()
            and Head(aChannel).Flg == "TCP_SYN_ACK"
            and Head(aChannel).Type == "Attacker"
            and HasMatchLink(Head(aChannel), aTCPLinkSet)
            and GetMatchLink(Head(aChannel), aTCPLinkSet).State == "SYN_SENT"
            and aTCPLinkSet_next == aTCPLinkSet.difference({l}) | {
                {"sIP": l.sIP, "sPort": l.sPort, "dIP": l.dIP, "dPort": l.dPort, "State": "ESTABLISHED",
                 "AuthID": l.AuthID}}
            and aChannel_next == Tail(aChannel)
            and FwDataChannel_next == Append(FwDataChannel, EndPointBuildTcpAckPkt(Head(aChannel), "Attacker"))
            and unchanged(user_vars)
            and unchanged(sdpsvr_vars)
            and unchanged(fw_vars)
            and unchanged(aState, AuthKnowledge, aSession, sniffCount, CapAuthMsg, aCounter, aIP, DataKnowledge,
                          CapDataMsg)
            and unchanged(server_vars)
            and unchanged(uChannel, AuthChannel, FwCtlChannel, sChannel))


def Init():
    return UsrInit() and SDPSvrInit() and FwInit() and AttackerInit() and ServerInit()


def Next():
    return (UsrConnectServerEnhance()
            or UsrRcvSynAck()
            or UsrReConnectServer()
            or SDPSvrProcSpaAuthEx()
            or FwProcAclCfg()
            or FwProcEndPointAccessEx()
            or AttackerSniffAuthChannel()
            or AttackerSpoofAuth()
            or AttackerReplayAuth()
            or AttackerBrutalAttck()
            or AttackerSniffDataChannel()
            or AttackerProbeSvr()
            or AttackerRcvSynAck()
            or ServerRcvTCPSyn()
            or ServerRcvTcpAck())


def Spec():
    return Init() and always(step(Next(), vars_))


def FairSpec():
    return (Spec()
            and WF(vars_, UsrConnectServerEnhance())
            and WF(vars_, UsrRcvSynAck())
            and WF(vars_, UsrReConnectServer())
            and WF(vars_, SDPSvrProcSpaAuthEx())
            and WF(vars_, FwProcAclCfg())
            and WF(vars_, AttackerSniffAuthChannel())
            and WF(vars_, AttackerSpoofAuth())
            and WF(vars_, AttackerReplayAuth())
            and WF(vars_, FwProcEndPointAccessEx())
            and WF(vars_, ServerRcvTCPSyn())
            and WF(vars_, ServerRcvTcpAck())
            and WF(vars_, AttackerBrutalAttck())
            and WF(vars_, AttackerSniffDataChannel())
            and WF(vars_, AttackerProbeSvr())
            and WF(vars_, AttackerRcvSynAck()))


def DataAccessSafeLaw():
    return all(x.State != "ESTABLISHED" for x in aTCPLinkSet)


def SPASafeLaw():
    return all(x.Type != "Attacker" for x in SDPSucSession)


def AuthMessageMatch(m, n):
    return (m.MsgID == n.MsgID and m.sIP == n.sIP and m.sPort == n.sPort and m.dIP == n.dIP
            and m.dPort == n.dPort and m.ClientID == n.ClientID and m.Tstamp == n.Tstamp
            and m.SvrIP == n.SvrIP and m.SvrPort == n.SvrPort and m.HMAC == n.HMAC and m.Type == n.Type)


def SPA_AntiReplayProperty():
    return all(any(AuthMessageMatch(x, y) for y in aSession) for x in ReplaySession)


def SPA_AntiSpoofProperty():
    return all(any(AuthMessageMatch(x, y) for y in aSession) for x in SpoofSession)


def SPA_AntiDosProperty():
    return eventually(always(CapAuthMsg.issubset(uAuthSession)
                             and Cardinality(CapAuthMsg) == Cardinality(aSession)
                             and all(any(AuthMessageMatch(x, y) for y in ReplaySession | SpoofSession)
                                     for x in aSession)
                             and SPA_AntiReplayProperty()
                             and SPA_AntiSpoofProperty()))


def CliSvrLinkMatch(c, s):
    return c.dIP == s.sIP and c.sIP == s.dIP and c.dPort == s.sPort and c.sPort == s.dPort


def SvrHidenProperty():
    return eventually(always(all(x.Type != "Attacker" and x.State == "ESTABLISHED" for x in sTCPLinkSet)
                             and all(y.State != "ESTABLISHED" for y in aTCPLinkSet)))


def Get3TupleAclRuleSet(S):
    filtered = {e1 for e1 in S if e1.sPort == MATCH_ANY}
    return {e1 for e1 in filtered}


def SDP_AclRuleMatchAuth(m, r):
    return (DeCrypt(m.CliIP, GetKey(m.ClientID, Account)) == r.sIP
            and DeCrypt(m.CliPort, GetKey(m.ClientID, Account)) == r.sPort
            and DeCrypt(m.SvrIP, GetKey(m.ClientID, Account)) == r.dIP
            and DeCrypt(m.SvrPort, GetKey(m.ClientID, Account)) == r.dPort
            and r.protocol == "TCP" and r.action == "Accept")


def SPA_AvailableProperty():
    return eventually(always(
        all(any(AuthMessageMatch(x, y) for y in SDPSucSession) for x in uAuthSession)
        and all(any(AuthMessageMatch(x, y) for y in uAuthSession) for x in SDPSucSession)
        and all(any(SDP_AclRuleMatchAuth(x, y) for y in AclRuleSet | AgedRuleSet) for x in uAuthSession)))


def UserAccessAvailProperty():
    return eventually(always(
        all(x.State == "ESTABLISHED"
            and any(CliSvrLinkMatch(x, y) and x.State == y.State for y in sTCPLinkSet)
            and AclMatch4Tuple(x, AclRuleSet)
            for x in uTCPLinkSet)
        and uTCPLinkSet != set()))


def AuthRelateAcl(s, R):
    return any(SDP_AclRuleMatchAuth(s, r) for r in R)


def AclRelateAuth(r, S):
    return any(SDP_AclRuleMatchAuth(s, r) for s in S)


def FwRuleConsistentProperty():
    return eventually(always(Cardinality(uAuthSession) == Cardinality(AclRuleSet)
                             and all(AuthRelateAcl(x, AclRuleSet) for x in uAuthSession)
                             and all(AclRelateAuth(y, uAuthSession) for y in AclRuleSet)
                             and AgedRuleSet == set()))


def FwCorrectProperty():
    return eventually(always(
        all(WithOutDropPkts(x) if x.State == "ESTABLISHED" else WithDropPkts(x) for x in aTCPLinkSet)
        and all(WithOutDropPkts(x) if x.State == "ESTABLISHED" and x.Retrans == False else WithDropPkts(x)
                for x in uTCPLinkSet)))
