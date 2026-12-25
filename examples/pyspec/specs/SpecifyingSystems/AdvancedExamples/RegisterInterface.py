"""The interface of a memory with registers, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/SpecifyingSystems/AdvancedExamples/RegisterInterface.tla
"""

Adr = Constant()
Val = Constant()
Proc = Constant()
Reg = Constant()
regFile = Variable()

RdRequest = records(adr=Adr, val=Val, op={"Rd"})
WrRequest = records(adr=Adr, val=Val, op={"Wr"})
FreeRegValue = records(adr=Adr, val=Val, op={"Free"})
Request = RdRequest | WrRequest
RegValue = Request | FreeRegValue


def RegFileTypeInvariant():
    return regFile in functions(Proc, functions(Reg, RegValue))
