"""Nano with its hashes chosen by the model, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/NanoBlockchain/MCNano.tla
"""

from Naturals import *
from FiniteSets import *

CalculateHash = Constant(arity=3)
Hash = Constant()
NoHashVal = Constant()
PrivateKey = Constant()
PublicKey = Constant()
Node = Constant()
GenesisBalance = Constant()
NoBlockVal = Constant()

assume(Cardinality(PrivateKey) == Cardinality(PublicKey)
       and Cardinality(PrivateKey) <= Cardinality(Node)
       and GenesisBalance in Nat)

hashFunction = Variable()
lastHash = Variable()
distributedLedger = Variable()
received = Variable()

Vars = (hashFunction, lastHash, distributedLedger, received)


def View():
    return (distributedLedger, received)


KeyPair = choose(mapping for mapping in functions(PrivateKey, PublicKey)
                 if all(any(mapping[privateKey] == publicKey for privateKey in PrivateKey)
                        for publicKey in PublicKey))

Ownership = choose(mapping for mapping in functions(Node, PrivateKey)
                   if all(any(mapping[node] == privateKey for node in Node)
                          for privateKey in PrivateKey))

# the models' `NoHash = [Nano]NoHashVal` and `NoBlock = [Nano]NoBlockVal`
NoBlock = NoBlockVal
N = instance("Nano", NoHash=NoHashVal, NoBlock=NoBlock)


def UndefinedHashesExist():
    return any(hashFunction[h] == NoBlock for h in Hash)


def HashOf(block):
    return (choose(h for h in Hash if hashFunction[h] == block)
            if any(hashFunction[h] == block for h in Hash) else
            choose(h for h in Hash if hashFunction[h] == NoBlock))


def CalculateHashImpl(block, oldLastHash, newLastHash):
    hash_ = HashOf(block)
    return newLastHash == hash_ and hashFunction_next == {**hashFunction, hash_: block}


def TypeInvariant():
    return hashFunction in functions(Hash, N.Block | {NoBlock}) and N.TypeInvariant()


def SafetyInvariant():
    return N.SafetyInvariant()


def Init():
    return hashFunction == {h: NoBlock for h in Hash} and N.Init()


def StutterWhenHashesDepleted():
    return unchanged(hashFunction) and unchanged(lastHash) and unchanged(distributedLedger) and unchanged(received)


def Next():
    return N.Next() if UndefinedHashesExist() else StutterWhenHashesDepleted()


def Spec():
    return Init() and always(step(Next(), Vars))
