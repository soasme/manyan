"""A key-value store with snapshot isolation, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/KeyValueStore/KeyValueStore.tla
"""

Key = Constant()
Val = Constant()
TxId = Constant()

store = Variable()
tx = Variable()
snapshotStore = Variable()
written = Variable()
missed = Variable()

NoVal = choose(lambda v: v not in Val)

Store = functions(Key, Val | {NoVal})


def Init():
    return (store == {k: NoVal for k in Key}
            and tx == set()
            and snapshotStore == {t: {k: NoVal for k in Key} for t in TxId}
            and written == {t: set() for t in TxId}
            and missed == {t: set() for t in TxId})


def TypeInvariant():
    return (store in Store
            and tx.issubset(TxId)
            and snapshotStore in functions(TxId, Store)
            and written in functions(TxId, subsets(Key))
            and missed in functions(TxId, subsets(Key)))


def TxLifecycle():
    return (all(all(implies(store[k] != snapshotStore[t][k] and k not in written[t], k in missed[t]) for k in Key)
                for t in tx)
            and all(all(snapshotStore[t][k] == NoVal for k in Key)
                    and written[t] == set()
                    and missed[t] == set()
                    for t in TxId.difference(tx)))


def OpenTx(t):
    return (t not in tx
            and tx_next == tx | {t}
            and snapshotStore_next == {**snapshotStore, t: store}
            and unchanged(written, missed, store))


def Write(t, k, v):
    return (snapshotStore_next == {**snapshotStore, t: {**prior, k: v}}
            and written_next == {**written, t: prior | {k}}
            and unchanged(tx, missed, store))


def Add(t, k, v):
    return t in tx and snapshotStore[t][k] == NoVal and Write(t, k, v)


def Update(t, k, v):
    return t in tx and snapshotStore[t][k] not in {NoVal, v} and Write(t, k, v)


def Remove(t, k):
    return t in tx and snapshotStore[t][k] != NoVal and Write(t, k, NoVal)


def RollbackTx(t):
    return (t in tx
            and tx_next == tx.difference({t})
            and snapshotStore_next == {**snapshotStore, t: {k: NoVal for k in Key}}
            and written_next == {**written, t: set()}
            and missed_next == {**missed, t: set()}
            and unchanged(store))


def CloseTx(t):
    return (t in tx
            and missed[t] & written[t] == set()
            and store_next == {k: snapshotStore[t][k] if k in written[t] else store[k] for k in Key}
            and tx_next == tx.difference({t})
            and missed_next == {otherTx: missed[otherTx] | written[t] if otherTx in tx_next else set()
                                for otherTx in TxId}
            and snapshotStore_next == {**snapshotStore, t: {k: NoVal for k in Key}}
            and written_next == {**written, t: set()})


def Next():
    return (any(OpenTx(t) for t in TxId)
            or any(any(any(Add(t, k, v) for v in Val) for k in Key) for t in tx)
            or any(any(any(Update(t, k, v) for v in Val) for k in Key) for t in tx)
            or any(any(Remove(t, k) for k in Key) for t in tx)
            or any(RollbackTx(t) for t in tx)
            or any(CloseTx(t) for t in tx))


def Spec():
    return Init() and always(step(Next(), (store, tx, snapshotStore, written, missed)))
