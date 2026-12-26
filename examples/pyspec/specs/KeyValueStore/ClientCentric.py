"""The client-centric isolation levels, the ones the store is checked against, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/KeyValueStore/ClientCentric.tla
"""

from Naturals import *
from Sequences import *
from Util import *

Keys = Variable()
Values = Variable()


def r(k, v):
    return {"op": "read", "key": k, "value": v}


def w(k, v):
    return {"op": "write", "key": k, "value": v}


def executionStates(execution):
    return {i: execution[i].parentState for i in range(1, Len(execution) + 1)}


def executionTransactions(execution):
    return {ep.transaction for ep in SeqToSet(execution)}


def parentState(execution, transaction):
    ind = choose(i for i in range(1, Len(execution) + 1) if execution[i].transaction == transaction)
    return execution[ind].parentState


def earlierInTransaction(transaction, op1, op2):
    return Index(transaction, op1) < Index(transaction, op2)


def beforeOrEqualInExecution(execution, state1, state2):
    states = executionStates(execution)
    return Index(states, state1) <= Index(states, state2)


def ReadStates(execution, operation, transaction):
    Se = SeqToSet(executionStates(execution))
    sp = parentState(execution, transaction)
    return {s for s in Se
            if beforeOrEqualInExecution(execution, s, sp)
            and (s[operation.key] == operation.value
                 or any(write.op == "write" and write.key == operation.key and write.value == operation.value
                        and earlierInTransaction(transaction, write, operation)
                        for write in SeqToSet(transaction))
                 or operation.op == "write")}


def Complete(execution, transaction, state):
    def setOfAllReadStatesOfOperation(transactionOperations):
        return {ReadStates(execution, operation, transaction) for operation in SeqToSet(transactionOperations)}

    readStatesForEmptyTransaction = {s for s in SeqToSet(executionStates(execution))
                                     if beforeOrEqualInExecution(execution, s, parentState(execution, transaction))}
    return state in INTERSECTION(setOfAllReadStatesOfOperation(transaction) | {readStatesForEmptyTransaction})


def WriteSet(transaction):
    writes = {operation for operation in SeqToSet(transaction) if operation.op == "write"}
    return {operation.key for operation in writes}


def NoConf(execution, transaction, state):
    Sp = parentState(execution, transaction)
    delta = {key for key in domain(Sp) if Sp[key] != state[key]}
    return delta & WriteSet(transaction) == set()


def effects(state, transaction):
    return ReduceSeq(lambda o, newState: {**newState, o.key: o.value} if o.op == "write" else newState,
                     transaction, state)


def executions(initialState, transactions):
    orderings = PermSeqs(transactions)
    accummulator = {"execution": (), "nextState": initialState}
    return {ReduceSeq(lambda t, acc: {"execution": Append(acc.execution, {"parentState": acc.nextState,
                                                                         "transaction": t}),
                                      "nextState": effects(acc.nextState, t)},
                      ordering, accummulator).execution
            for ordering in orderings}


def satisfyIsolationLevel(initialState, transactions, commitTest):
    return any(all(commitTest(transaction, execution) for transaction in transactions)
               for execution in executions(initialState, transactions))


def CT_SER(transaction, execution):
    return Complete(execution, transaction, parentState(execution, transaction))


def Serializability(initialState, transactions):
    return satisfyIsolationLevel(initialState, transactions, lambda t, e: CT_SER(t, e))


def CT_SI(transaction, execution):
    return any(Complete(execution, transaction, state) and NoConf(execution, transaction, state)
               for state in SeqToSet(executionStates(execution)))


def SnapshotIsolation(initialState, transactions):
    return satisfyIsolationLevel(initialState, transactions, lambda t, e: CT_SI(t, e))
