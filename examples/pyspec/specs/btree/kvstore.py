"""The key-value store a B-tree stands for, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/btree/kvstore.tla
"""

Keys = Constant()
Vals = Constant()
MISSING = Constant()
NIL = Constant()

Ops = {"get", "insert", "delete", "update"}
assume(MISSING not in Vals)
assume(NIL not in Vals | Ops | {MISSING})

op = Variable()
args = Variable()
ret = Variable()
state = Variable()
dict = Variable()


def TypeOK():
    return (args in {(k,) for k in Keys} | {(k, v) for k in Keys for v in Vals} | {NIL}
            and dict in functions(Keys, Vals | {MISSING})
            and op in Ops | {NIL}
            and ret in Vals | {"ok", "error", MISSING, NIL}
            and state in {"ready", "working"})


def Init():
    return (op == NIL and args == NIL and ret == NIL
            and dict == {k: MISSING for k in Keys}
            and state == "ready")


def GetReq(key):
    return (state == "ready" and op_next == "get" and args_next == (key,) and ret_next == NIL
            and state_next == "working" and unchanged(dict))


def GetResp():
    key = args[1]
    return op == "get" and ret_next == dict[key] and state_next == "ready" and unchanged(op, args, dict)


def InsertReq(key, val):
    return (state == "ready" and op_next == "insert" and args_next == (key, val) and ret_next == NIL
            and state_next == "working" and unchanged(dict))


def Present(key):
    return dict[key] in Vals


def Absent(key):
    return dict[key] == MISSING


def InsertResp():
    key = args[1]
    val = args[2]
    return (op == "insert"
            and state == "working"
            and dict_next == ({**dict, key: val} if Absent(key) else dict)
            and ret_next == ("ok" if Absent(key) else "error")
            and state_next == "ready"
            and unchanged(op, args))


def UpdateReq(key, val):
    return (state == "ready" and op_next == "update" and args_next == (key, val) and ret_next == NIL
            and state_next == "working" and unchanged(dict))


def UpdateResp():
    key = args[1]
    val = args[2]
    return (op == "update"
            and ret_next == ("ok" if Present(key) else "error")
            and dict_next == ({**dict, key: val} if Present(key) else dict)
            and state_next == "ready"
            and unchanged(op, args))


def DeleteReq(key):
    return (state == "ready" and op_next == "delete" and args_next == (key,) and ret_next == NIL
            and state_next == "working" and unchanged(dict))


def DeleteResp():
    key = args[1]
    return (op == "delete"
            and ret_next == "ok"
            and state_next == "ready"
            and dict_next == {**dict, key: MISSING}
            and unchanged(op, args))


def Next():
    return (any(GetReq(k) or DeleteReq(k) or any(InsertReq(k, v) or UpdateReq(k, v) for v in Vals) for k in Keys)
            or GetResp() or InsertResp() or UpdateResp() or DeleteResp())


vars_ = (op, args, ret, dict, state)


def Spec():
    return Init() and always(step(Next(), vars_)) and WF(op, any(DeleteReq(k) for k in Keys))
