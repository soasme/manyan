"""A B-tree with get, insert and update; deletes are not modelled, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/btree/btree.tla
"""

from Naturals import *
from FiniteSets import *
from Sequences import *

Vals = Constant()
Keys = Constant()
Nodes = Constant()
MaxOccupancy = Constant()
READY = Constant()
GET_VALUE = Constant()
FIND_LEAF_TO_ADD = Constant()
WHICH_TO_SPLIT = Constant()
ADD_TO_LEAF = Constant()
SPLIT_LEAF = Constant()
SPLIT_INNER = Constant()
SPLIT_ROOT_LEAF = Constant()
SPLIT_ROOT_INNER = Constant()
UPDATE_LEAF = Constant()

States = {READY, GET_VALUE, FIND_LEAF_TO_ADD, WHICH_TO_SPLIT, ADD_TO_LEAF,
          SPLIT_LEAF, SPLIT_INNER, SPLIT_ROOT_LEAF, SPLIT_ROOT_INNER, UPDATE_LEAF}

assume(IsFiniteSet(States) and Cardinality(States) == 10)
# the original's IsStrictlyTotallyOrderedUnder(<, Keys), written out
assume(all(not x < x for x in Keys)
       and all(implies(x < y and y < z, x < z) for x in Keys for y in Keys for z in Keys)
       and all(x == y or x < y or y < x for x in Keys for y in Keys))
assume(MaxOccupancy in Nat and MaxOccupancy >= 2)
assume(Nodes != set())

NIL = choose(lambda x: x not in Nodes)
MISSING = choose(lambda v: v not in Vals)

root = Variable()
isLeaf = Variable()
keysOf = Variable()
childOf = Variable()
lastOf = Variable()
valOf = Variable()
focus = Variable()
toSplit = Variable()
op = Variable()
args = Variable()
ret = Variable()
state = Variable()


def TypeOk():
    return (root in Nodes
            and isLeaf in functions(Nodes, BOOLEAN)
            and keysOf in functions(Nodes, subsets(Keys))
            and childOf in functions(product(Nodes, Keys), Nodes | {NIL})
            and lastOf in functions(Nodes, Nodes | {NIL})
            and valOf in functions(product(Nodes, Keys), Vals | {NIL})
            and focus in Nodes | {NIL}
            and toSplit in Seq(Nodes)
            and op in {"get", "insert", "update", NIL}
            and ret in Vals | {"ok", "error", MISSING, NIL}
            and state in States)


def Max(xs):
    return choose(x for x in xs if all(x > y for y in xs.difference({x})))


def ChildNodeFor(node, key):
    keys = keysOf[node]
    maxKey = Max(keys)
    closestKey = choose(k for k in keys
                        if k > key and not any(j > key and j < k for j in keys.difference({k})))
    return lastOf[node] if keys == set() or key >= maxKey else childOf[node, closestKey]


def FindLeafNode(node, key):
    return node if isLeaf[node] else FindLeafNode(ChildNodeFor(node, key), key)


def AtMaxOccupancy(node):
    return Cardinality(keysOf[node]) == MaxOccupancy


def IsFree(node):
    return isLeaf[node] and keysOf[node] == set()


def ChooseFreeNode():
    return choose(n for n in Nodes if IsFree(n))


def Init():
    return (isLeaf == {n: True for n in Nodes}
            and keysOf == {n: set() for n in Nodes}
            and childOf == {(n, k): NIL for n in Nodes for k in Keys}
            and lastOf == {n: NIL for n in Nodes}
            and valOf == {(n, k): NIL for n in Nodes for k in Keys}
            and root == ChooseFreeNode()
            and focus == NIL
            and toSplit == ()
            and op == NIL
            and args == NIL
            and ret == NIL
            and state == READY)


def GetReq(key):
    return (state == READY
            and op_next == "get"
            and args_next == (key,)
            and ret_next == NIL
            and state_next == GET_VALUE
            and unchanged(root, isLeaf, keysOf, childOf, lastOf, valOf, focus, toSplit))


def GetValue():
    key = args[1]
    node = FindLeafNode(root, key)
    return (state == GET_VALUE
            and state_next == READY
            and ret_next == (valOf[node, key] if key in keysOf[node] else MISSING)
            and unchanged(root, isLeaf, keysOf, childOf, lastOf, valOf, focus, toSplit, args, op))


def InsertReq(key, val):
    return (state == READY
            and op_next == "insert"
            and args_next == (key, val)
            and ret_next == NIL
            and state_next == FIND_LEAF_TO_ADD
            and unchanged(root, isLeaf, keysOf, childOf, lastOf, valOf, focus, toSplit))


def UpdateReq(key, val):
    leaf = FindLeafNode(root, key)
    return (state == READY
            and op_next == "update"
            and args_next == (key, val)
            and ret_next == NIL
            and focus_next == leaf
            and state_next == UPDATE_LEAF
            and unchanged(root, isLeaf, keysOf, childOf, lastOf, valOf, toSplit))


def UpdateLeaf():
    key = args[1]
    val = args[2]
    return (state == UPDATE_LEAF
            and valOf_next == ({**valOf, (focus, key): val} if key in keysOf[focus] else valOf)
            and ret_next == ("ok" if key in keysOf[focus] else "error")
            and state_next == READY
            and focus_next == NIL
            and unchanged(root, isLeaf, keysOf, childOf, lastOf, toSplit, args, op))


def FindLeafToAdd():
    key = args[1]
    leaf = FindLeafNode(root, key)
    return (state == FIND_LEAF_TO_ADD
            and focus_next == leaf
            and toSplit_next == ((leaf,) if AtMaxOccupancy(leaf) else ())
            and state_next == (WHICH_TO_SPLIT if AtMaxOccupancy(leaf) else ADD_TO_LEAF)
            and unchanged(root, isLeaf, keysOf, childOf, lastOf, valOf, args, op, ret))


def ParentOf(n):
    return choose(p for p in Nodes if any(n == childOf[p, k] for k in Keys) or lastOf[p] == n)


def WhichToSplit():
    node = Head(toSplit)
    parent = ParentOf(node)
    splitParent = AtMaxOccupancy(parent)
    noMoreSplits = not splitParent
    return (state == WHICH_TO_SPLIT
            and toSplit_next == case((node == root, toSplit),
                                     (splitParent, concat((parent,), toSplit)),
                                     other=toSplit)
            and state_next == case((node != root and noMoreSplits and isLeaf[node], SPLIT_LEAF),
                                   (node != root and noMoreSplits and not isLeaf[node], SPLIT_INNER),
                                   (node == root and isLeaf[node], SPLIT_ROOT_LEAF),
                                   (node == root and not isLeaf[node], SPLIT_ROOT_INNER),
                                   other=WHICH_TO_SPLIT)
            and unchanged(root, isLeaf, keysOf, childOf, lastOf, valOf, op, args, ret, focus))


def AddToLeaf():
    key = args[1]
    val = args[2]
    return (state == ADD_TO_LEAF
            and ret_next == ("ok" if key not in keysOf[focus] else "error")
            and keysOf_next == ({**keysOf, focus: prior | {key}} if key not in keysOf[focus] else keysOf)
            and valOf_next == ({**valOf, (focus, key): val} if key not in keysOf[focus] else valOf)
            and state_next == READY
            and unchanged(root, isLeaf, childOf, lastOf, op, args, focus, toSplit))


def Balanced(smaller, larger):
    return (Cardinality(smaller) == Cardinality(larger)
            or Cardinality(smaller) == Cardinality(larger) + 1)


def PivotOf(keys):
    return choose(k for k in keys if Balanced({x for x in keys if x < k}, {x for x in keys if x > k}))


def SplitRootLeaf():
    n1 = Head(toSplit)
    n2 = ChooseFreeNode()
    newRoot = choose(n for n in Nodes if IsFree(n) and n != n2)
    keys = keysOf[n1]
    pivot = PivotOf(keys)
    n1Keys = {x for x in keys if x < pivot}
    n2Keys = {x for x in keys if x >= pivot}
    keyToInsert = args[1]
    return (state == SPLIT_ROOT_LEAF
            and root_next == newRoot
            and isLeaf_next == {**isLeaf, newRoot: False, n2: True}
            and keysOf_next == {**keysOf, newRoot: {pivot}, n1: n1Keys, n2: n2Keys}
            and childOf_next == {**childOf, (newRoot, pivot): n1}
            and lastOf_next == {**lastOf, newRoot: n2}
            and valOf_next == {(n, k): case((n == n1 and k in n2Keys, NIL),
                                            (n == n2 and k in n2Keys, valOf[n1, k]),
                                            other=valOf[n, k])
                               for n in Nodes for k in Keys}
            and state_next == ADD_TO_LEAF
            and focus_next == (n1 if keyToInsert < pivot else n2)
            and unchanged(op, args, ret, toSplit))


def ParentKeyOf(node):
    p = ParentOf(node)
    return choose(k for k in keysOf[p] if childOf[p, k] == node)


def IsLastOfParent(node):
    return lastOf[ParentOf(node)] == node


def SplitRootInner():
    n1 = Head(toSplit)
    n2 = ChooseFreeNode()
    newRoot = choose(n for n in Nodes if IsFree(n) and n != n2)
    keys = keysOf[n1]
    pivot = PivotOf(keys)
    n1Keys = {x for x in keys if x < pivot}
    n2Keys = {x for x in keys if x > pivot}
    return (state == SPLIT_ROOT_INNER
            and root_next == newRoot
            and isLeaf_next == {**isLeaf, newRoot: False, n2: False}
            and keysOf_next == {**keysOf, newRoot: {pivot}, n1: n1Keys, n2: n2Keys}
            and childOf_next == {(n, k): case((n == newRoot and k == pivot, n1),
                                              (n == n1 and k in n2Keys, NIL),
                                              (n == n1 and k in n1Keys, childOf[n1, k]),
                                              (n == n2 and k in n2Keys, childOf[n1, k]),
                                              other=childOf[n, k])
                                 for n in Nodes for k in Keys}
            and lastOf_next == {**lastOf, newRoot: n2, n1: childOf[n1, pivot], n2: lastOf[n1]}
            and toSplit_next == ()
            and state_next == ADD_TO_LEAF
            and unchanged(op, args, ret, focus, valOf))


def SplitLeaf():
    n1 = Head(toSplit)
    n2 = ChooseFreeNode()
    keys = keysOf[n1]
    pivot = PivotOf(keys)
    parent = ParentOf(n1)
    n1Keys = {x for x in keys if x < pivot}
    n2Keys = {x for x in keys if x >= pivot}
    keyToInsert = args[1]
    return (state == SPLIT_LEAF
            and isLeaf_next == {**isLeaf, n2: True}
            and keysOf_next == {**keysOf, parent: prior | {pivot}, n1: n1Keys, n2: n2Keys}
            and childOf_next == ({**childOf, (parent, pivot): n1} if IsLastOfParent(n1) else
                                 {**childOf, (parent, pivot): n1, (parent, ParentKeyOf(n1)): n2})
            and lastOf_next == ({**lastOf, parent: n2} if IsLastOfParent(n1) else lastOf)
            and valOf_next == {(n, k): case((n == n1 and k in n2Keys, NIL),
                                            (n == n2 and k in n2Keys, valOf[n1, k]),
                                            other=valOf[n, k])
                               for n in Nodes for k in Keys}
            and state_next == ADD_TO_LEAF
            and focus_next == (n1 if keyToInsert < pivot else n2)
            and unchanged(root, toSplit, op, args, ret))


def Next():
    return (any(InsertReq(key, val) or UpdateReq(key, val) for key in Keys for val in Vals)
            or any(GetReq(key) for key in Keys)
            or GetValue()
            or FindLeafToAdd()
            or WhichToSplit()
            or AddToLeaf()
            or SplitLeaf()
            or SplitRootLeaf()
            or SplitRootInner()
            or UpdateLeaf())


vars_ = (root, isLeaf, keysOf, childOf, lastOf, valOf, focus, toSplit, op, args, ret, state)


def Spec():
    return Init() and always(step(Next(), vars_)) and WF(op, any(GetReq(key) for key in Keys))


def Leaves():
    return {n for n in Nodes if isLeaf[n]}


def Inners():
    return {n for n in Nodes if not isLeaf[n]}


def InnersMustHaveLast():
    return all(lastOf[n] != NIL for n in Inners())


def KeyOrderPreserved():
    return all(all(all(kc < k for kc in keysOf[childOf[n, k]]) for k in keysOf[n]) for n in Inners())


def LeavesCantHaveLast():
    return all(lastOf[n] == NIL for n in Leaves())


def KeysInLeavesAreUnique():
    return all(implies(keysOf[n1] & keysOf[n2] != set(), n1 == n2) for n1 in Leaves() for n2 in Leaves())
