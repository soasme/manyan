"""A key-value store with snapshot isolation, the PlusCal translation, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/KeyValueStore/KVsnap.tla
"""

from Naturals import *
from Sequences import *
from FiniteSets import *
from Util import *

Key = Constant()
TxId = Constant()
NoVal = Constant()

CC = instance("ClientCentric", Keys=Key, Values=TxId | {NoVal})


def wOp(k, v):
    return CC.w(k, v)


def rOp(k, v):
    return CC.r(k, v)


InitialState = {k: NoVal for k in Key}


def SetToSeq(S):
    def IsInjective(f):
        return all(implies(f[a] == f[b], a == b) for a in domain(f) for b in domain(f))

    return choose(f for f in functions(range(1, Cardinality(S) + 1), S) if IsInjective(f))


store = Variable()
tx = Variable()
missed = Variable()
pc = Variable()
snapshotStore = Variable()
read_keys = Variable()
write_keys = Variable()
ops = Variable()

vars_ = (store, tx, missed, pc, snapshotStore, read_keys, write_keys, ops)

ProcSet = TxId


def Init():
    return (store == {k: NoVal for k in Key}
            and tx == set()
            and missed == {t: set() for t in TxId}
            and snapshotStore == {self: {k: NoVal for k in Key} for self in TxId}
            and read_keys == {self: set() for self in TxId}
            and write_keys == {self: set() for self in TxId}
            and ops == {self: () for self in TxId}
            and pc == {self: "START" for self in ProcSet})


def START(self):
    return (pc[self] == "START"
            and tx_next == tx | {self}
            and snapshotStore_next == {**snapshotStore, self: store}
            and any(any(read_keys_next == {**read_keys, self: rk} and write_keys_next == {**write_keys, self: wk}
                        for wk in subsets(Key).difference({set()}))
                    for rk in subsets(Key).difference({set()}))
            and pc_next == {**pc, self: "READ"}
            and unchanged(store, missed, ops))


def READ(self):
    return (pc[self] == "READ"
            and ops_next == {**ops, self: concat(ops[self], SetToSeq({rOp(k, snapshotStore[self][k])
                                                                    for k in read_keys[self]}))}
            and pc_next == {**pc, self: "UPDATE"}
            and unchanged(store, tx, missed, snapshotStore, read_keys, write_keys))


def UPDATE(self):
    return (pc[self] == "UPDATE"
            and snapshotStore_next == {**snapshotStore, self: {k: self if k in write_keys[self]
                                                              else snapshotStore[self][k] for k in Key}}
            and pc_next == {**pc, self: "COMMIT"}
            and unchanged(store, tx, missed, read_keys, write_keys, ops))


def COMMIT(self):
    return (pc[self] == "COMMIT"
            and ((tx_next == tx.difference({self})
                  and missed_next == {o: missed[o] | write_keys[self] if o in tx_next else missed[o] for o in TxId}
                  and store_next == {k: snapshotStore[self][k] if k in write_keys[self] else store[k] for k in Key}
                  and ops_next == {**ops, self: concat(ops[self], SetToSeq({wOp(k, self)
                                                                          for k in write_keys[self]}))})
                 if missed[self] & write_keys[self] == set()
                 else (True and unchanged(store, tx, missed, ops)))
            and pc_next == {**pc, self: "Done"}
            and unchanged(snapshotStore, read_keys, write_keys))


def t(self):
    return START(self) or READ(self) or UPDATE(self) or COMMIT(self)


def Terminating():
    return all(pc[self] == "Done" for self in ProcSet) and unchanged(vars_)


def Next():
    return any(t(self) for self in TxId) or Terminating()


def Spec():
    return Init() and always(step(Next(), vars_)) and all(WF(vars_, t(self)) for self in TxId)


def Termination():
    return eventually(all(pc[self] == "Done" for self in ProcSet))


def SnapshotIsolation():
    return CC.SnapshotIsolation(InitialState, {ops[x] for x in domain(ops)})


def TypeOK():
    return (store in functions(Key, TxId | {NoVal})
            and tx.issubset(TxId)
            and missed in functions(TxId, subsets(Key)))


def Serialization():
    return CC.Serializability(InitialState, {ops[x] for x in domain(ops)})
