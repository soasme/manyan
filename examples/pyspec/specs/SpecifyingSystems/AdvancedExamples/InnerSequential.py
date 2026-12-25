"""A sequentially consistent memory, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/SpecifyingSystems/AdvancedExamples/InnerSequential.tla
"""

from RegisterInterface import *
from Naturals import *
from Sequences import *
from FiniteSets import *

opQ = Variable()
mem = Variable()

Done = choose(lambda v: v not in Reg)


def DataInvariant():
    return (RegFileTypeInvariant()
            and opQ in functions(Proc, Seq(records(req=Request, reg=Reg | {Done})))
            and mem in functions(Adr, Val)
            and all(all(Cardinality({i for i in domain(opQ[p]) if opQ[p][i].reg == r})
                        == (0 if regFile[p][r].op == "Free" else 1)
                        for r in Reg)
                    for p in Proc))


def Init():
    return (regFile in functions(Proc, functions(Reg, FreeRegValue))
            and opQ == {p: () for p in Proc}
            and mem in functions(Adr, Val))


def IssueRequest(proc, req, reg):
    return (regFile[proc][reg].op == "Free"
            and regFile_next == {**regFile, proc: {**prior, reg: req}}
            and opQ_next == {**opQ, proc: Append(prior, {"req": req, "reg": reg})}
            and unchanged(mem))


def RespondToRd(proc, reg):
    idx = choose(i for i in domain(opQ[proc]) if opQ[proc][i].reg == reg)
    return (regFile[proc][reg].op == "Rd"
            and any(regFile_next == {**regFile, proc: {**prior, reg: {**prior, "val": val, "op": "Free"}}}
                    and opQ_next == {**opQ, proc: {**prior, idx: {**prior, "req": {**prior, "val": val}, "reg": Done}}}
                    for val in Val)
            and unchanged(mem))


def RespondToWr(proc, reg):
    idx = choose(i for i in domain(opQ[proc]) if opQ[proc][i].reg == reg)
    return (regFile[proc][reg].op == "Wr"
            and regFile_next == {**regFile, proc: {**prior, reg: {**prior, "op": "Free"}}}
            and opQ_next == {**opQ, proc: {**prior, idx: {**prior, "reg": Done}}}
            and unchanged(mem))


def RemoveOp(proc):
    return (opQ[proc] != ()
            and Head(opQ[proc]).reg == Done
            and mem_next == (mem if Head(opQ[proc]).req.op == "Rd" else
                             {**mem, Head(opQ[proc]).req.adr: Head(opQ[proc]).req.val})
            and opQ_next == {**opQ, proc: Tail(prior)}
            and unchanged(regFile))


def Internal(proc):
    return (RemoveOp(proc)
            and implies(Head(opQ[proc]).req.op == "Rd", mem[Head(opQ[proc]).req.adr] == Head(opQ[proc]).req.val))


def Next():
    return any(any(any(IssueRequest(proc, req, reg) for req in Request) or RespondToRd(proc, reg)
                   or RespondToWr(proc, reg)
                   for reg in Reg)
               or Internal(proc)
               for proc in Proc)


def Spec():
    return (Init()
            and always(step(Next(), (regFile, opQ, mem)))
            and all(WF((regFile, opQ, mem), RespondToRd(proc, reg) or RespondToWr(proc, reg))
                    for proc in Proc for reg in Reg)
            and all(WF((regFile, opQ, mem), RemoveOp(proc)) for proc in Proc))
