"""The Nano cryptocurrency's block lattice, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/NanoBlockchain/Nano.tla
"""

from Naturals import *
from Bags import *

Hash = Constant()
CalculateHash = Constant(arity=3)
PrivateKey = Constant()
PublicKey = Constant()
KeyPair = Constant()
Node = Constant()
GenesisBalance = Constant()
Ownership = Constant()
# TLA+ defines these two by an unbounded CHOOSE, which the models override
NoBlock = Constant()
NoHash = Constant()

assume(KeyPair in functions(PrivateKey, PublicKey)
       and GenesisBalance in Nat
       and Ownership in functions(Node, PrivateKey))

lastHash = Variable()
distributedLedger = Variable()
received = Variable()


def SignHash(hash_, privateKey):
    return {"data": hash_, "signedWith": privateKey}


def ValidateSignature(signature, expectedPublicKey, expectedHash):
    publicKey = KeyPair[signature.signedWith]
    return publicKey == expectedPublicKey and signature.data == expectedHash


Signature = records(data=Hash, signedWith=PrivateKey)

AccountBalance = range(0, GenesisBalance + 1)

GenesisBlock = records(type={"genesis"}, account=PublicKey, balance={GenesisBalance})

SendBlock = records(previous=Hash, balance=AccountBalance, destination=PublicKey, type={"send"})

OpenBlock = records(account=PublicKey, source=Hash, rep=PublicKey, type={"open"})

ReceiveBlock = records(previous=Hash, source=Hash, type={"receive"})

ChangeRepBlock = records(previous=Hash, rep=PublicKey, type={"change"})

Block = GenesisBlock | SendBlock | OpenBlock | ReceiveBlock | ChangeRepBlock

SignedBlock = records(block=Block, signature=Signature)

Ledger = functions(Hash, SignedBlock | {NoBlock})


def GenesisBlockExists():
    return lastHash != NoHash


def IsAccountOpen(ledger, publicKey):
    return any(ledger[h] != NoBlock
               and ledger[h].block.type in {"genesis", "open"}
               and ledger[h].block.account == publicKey
               for h in Hash)


def IsSendReceived(ledger, sourceHash):
    return any(ledger[h] != NoBlock
               and ledger[h].block.type in {"open", "receive"}
               and ledger[h].block.source == sourceHash
               for h in Hash)


def PublicKeyOf(ledger, blockHash):
    block = ledger[blockHash].block
    return block.account if block.type in {"genesis", "open"} else PublicKeyOf(ledger, block.previous)


def TopBlock(ledger, publicKey):
    return choose(h for h in Hash
                  if ledger[h] != NoBlock
                  and PublicKeyOf(ledger, h) == publicKey
                  and not any(ledger[other] != NoBlock
                              and ledger[other].block.type in {"send", "receive", "change"}
                              and ledger[other].block.previous == h
                              for other in Hash))


# TLA+'s BalanceAt and ValueOfSendBlock recurse through each other; here the
# second is written out where the first calls it
def BalanceAt(ledger, hash_):
    block = ledger[hash_].block
    sent = ledger[block.source].block
    return case((block.type == "open", BalanceAt(ledger, sent.previous) - sent.balance),
                (block.type == "send", block.balance),
                (block.type == "receive",
                 BalanceAt(ledger, block.previous) + (BalanceAt(ledger, sent.previous) - sent.balance)),
                (block.type == "change", BalanceAt(ledger, block.previous)),
                (block.type == "genesis", block.balance))


def ValueOfSendBlock(ledger, hash_):
    block = ledger[hash_].block
    return BalanceAt(ledger, block.previous) - block.balance


def TypeInvariant():
    return (lastHash in Hash | {NoHash}
            and distributedLedger in functions(Node, Ledger)
            and received in functions(Node, subsets(SignedBlock)))


def CryptographicInvariant():
    return all(all(implies(distributedLedger[node][h] != NoBlock,
                           ValidateSignature(distributedLedger[node][h].signature,
                                             PublicKeyOf(distributedLedger[node], h),
                                             h))
                   for h in Hash)
               for node in Node)


def SumBag(B):
    S = BagToSet(B)
    e = choose(x for x in S if True)
    return 0 if S == set() else e + SumBag(bag_remove(B, SetToBag({e})))


def BalanceInvariant():
    def bounded(node):
        ledger = distributedLedger[node]
        openAccounts = {account for account in PublicKey if IsAccountOpen(ledger, account)}
        topBlocks = {TopBlock(ledger, account) for account in openAccounts}

        def ledgerBalanceAt(h):
            return BalanceAt(ledger, h)

        return implies(GenesisBlockExists(),
                       SumBag(BagOfAll(ledgerBalanceAt, SetToBag(topBlocks))) <= GenesisBalance)

    return all(bounded(node) for node in Node)


def SafetyInvariant():
    return CryptographicInvariant()


def CreateGenesisBlock(privateKey):
    publicKey = KeyPair[privateKey]
    genesisBlock = {"type": "genesis", "account": publicKey, "balance": GenesisBalance}
    signedGenesisBlock = {"block": genesisBlock, "signature": SignHash(lastHash_next, privateKey)}
    return (not GenesisBlockExists()
            and CalculateHash(genesisBlock, lastHash, lastHash_next)
            and distributedLedger_next == {n: {**distributedLedger[n], lastHash_next: signedGenesisBlock}
                                           for n in Node}
            and unchanged(received))


def Broadcast(block, privateKey):
    signedBlock = {"block": block, "signature": SignHash(lastHash_next, privateKey)}
    return received_next == {n: received[n] | {signedBlock} for n in Node}


def ValidateOpenBlock(ledger, block):
    return (block.type == "open"
            and ledger[block.source] != NoBlock
            and ledger[block.source].block.type == "send"
            and ledger[block.source].block.destination == block.account)


def CreateOpenBlock(node):
    privateKey = Ownership[node]
    publicKey = KeyPair[privateKey]
    ledger = distributedLedger[node]

    def open_(repPublicKey, srcHash):
        newOpenBlock = {"account": publicKey, "source": srcHash, "rep": repPublicKey, "type": "open"}
        return (ValidateOpenBlock(ledger, newOpenBlock)
                and CalculateHash(newOpenBlock, lastHash, lastHash_next)
                and Broadcast(newOpenBlock, privateKey)
                and unchanged(distributedLedger))

    return any(any(open_(repPublicKey, srcHash) for srcHash in Hash) for repPublicKey in PublicKey)


def Process(node, signedBlock):
    return distributedLedger_next == {**distributedLedger, node: {**prior, lastHash_next: signedBlock}}


def ProcessOpenBlock(node, signedBlock):
    ledger = distributedLedger[node]
    block = signedBlock.block
    return (ValidateOpenBlock(ledger, block)
            and not IsAccountOpen(ledger, block.account)
            and CalculateHash(block, lastHash, lastHash_next)
            and ValidateSignature(signedBlock.signature, block.account, lastHash_next)
            and Process(node, signedBlock))


def ValidateSendBlock(ledger, block):
    return (block.type == "send"
            and ledger[block.previous] != NoBlock
            and block.balance <= BalanceAt(ledger, block.previous))


def CreateSendBlock(node):
    privateKey = Ownership[node]
    publicKey = KeyPair[privateKey]
    ledger = distributedLedger[node]

    def send(prevHash, recipient, newBalance):
        newSendBlock = {"previous": prevHash, "balance": newBalance, "destination": recipient, "type": "send"}
        return (ValidateSendBlock(ledger, newSendBlock)
                and CalculateHash(newSendBlock, lastHash, lastHash_next)
                and Broadcast(newSendBlock, privateKey)
                and unchanged(distributedLedger))

    return any(ledger[prevHash] != NoBlock
               and PublicKeyOf(ledger, prevHash) == publicKey
               and any(any(send(prevHash, recipient, newBalance) for newBalance in AccountBalance)
                       for recipient in PublicKey)
               for prevHash in Hash)


def ProcessSendBlock(node, signedBlock):
    ledger = distributedLedger[node]
    block = signedBlock.block
    return (ValidateSendBlock(ledger, block)
            and CalculateHash(block, lastHash, lastHash_next)
            and ValidateSignature(signedBlock.signature, PublicKeyOf(ledger, block.previous), lastHash_next)
            and Process(node, signedBlock))


def ValidateReceiveBlock(ledger, block):
    return (block.type == "receive"
            and ledger[block.previous] != NoBlock
            and ledger[block.source] != NoBlock
            and ledger[block.source].block.type == "send"
            and ledger[block.source].block.destination == PublicKeyOf(ledger, block.previous))


def CreateReceiveBlock(node):
    privateKey = Ownership[node]
    publicKey = KeyPair[privateKey]
    ledger = distributedLedger[node]

    def receive(prevHash, srcHash):
        newRcvBlock = {"previous": prevHash, "source": srcHash, "type": "receive"}
        return (ValidateReceiveBlock(ledger, newRcvBlock)
                and CalculateHash(newRcvBlock, lastHash, lastHash_next)
                and Broadcast(newRcvBlock, privateKey)
                and unchanged(distributedLedger))

    return any(ledger[prevHash] != NoBlock
               and PublicKeyOf(ledger, prevHash) == publicKey
               and any(receive(prevHash, srcHash) for srcHash in Hash)
               for prevHash in Hash)


def ProcessReceiveBlock(node, signedBlock):
    block = signedBlock.block
    ledger = distributedLedger[node]
    return (ValidateReceiveBlock(ledger, block)
            and not IsSendReceived(ledger, block.source)
            and CalculateHash(block, lastHash, lastHash_next)
            and ValidateSignature(signedBlock.signature, PublicKeyOf(ledger, block.previous), lastHash_next)
            and Process(node, signedBlock))


def ValidateChangeBlock(ledger, block):
    return block.type == "change" and ledger[block.previous] != NoBlock


def CreateChangeRepBlock(node):
    privateKey = Ownership[node]
    publicKey = KeyPair[privateKey]
    ledger = distributedLedger[node]

    def change(prevHash, newRep):
        newChangeRepBlock = {"previous": prevHash, "rep": newRep, "type": "change"}
        return (ValidateChangeBlock(ledger, newChangeRepBlock)
                and CalculateHash(newChangeRepBlock, lastHash, lastHash_next)
                and Broadcast(newChangeRepBlock, privateKey)
                and unchanged(distributedLedger))

    return any(ledger[prevHash] != NoBlock
               and PublicKeyOf(ledger, prevHash) == publicKey
               and any(change(prevHash, newRep) for newRep in PublicKey)
               for prevHash in Hash)


def ProcessChangeRepBlock(node, signedBlock):
    block = signedBlock.block
    ledger = distributedLedger[node]
    return (ValidateChangeBlock(ledger, block)
            and CalculateHash(block, lastHash, lastHash_next)
            and ValidateSignature(signedBlock.signature, PublicKeyOf(ledger, block.previous), lastHash_next)
            and Process(node, signedBlock))


def CreateBlock(node):
    return (CreateOpenBlock(node)
            or CreateSendBlock(node)
            or CreateReceiveBlock(node)
            or CreateChangeRepBlock(node))


def ProcessBlock(node):
    return any((ProcessOpenBlock(node, block)
                or ProcessSendBlock(node, block)
                or ProcessReceiveBlock(node, block)
                or ProcessChangeRepBlock(node, block))
               and received_next == {**received, node: prior.difference({block})}
               for block in received[node])


def Init():
    return (lastHash == NoHash
            and distributedLedger == {n: {h: NoBlock for h in Hash} for n in Node}
            and received == {n: set() for n in Node})


def Next():
    return (any(CreateGenesisBlock(account) for account in PrivateKey)
            or any(CreateBlock(node) for node in Node)
            or any(ProcessBlock(node) for node in Node))


def Spec():
    return Init() and always(step(Next(), (lastHash, distributedLedger, received)))
