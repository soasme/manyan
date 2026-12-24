"""The interface between processors and a memory, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/SpecifyingSystems/CachingMemory/MemoryInterface.tla
"""

memInt = Variable()

Send = Constant(arity=4)
Reply = Constant(arity=4)
InitMemInt = Constant()
Proc = Constant()
Adr = Constant()
Val = Constant()

MReq = records(op={"Rd"}, adr=Adr) | records(op={"Wr"}, adr=Adr, val=Val)

NoVal = choose(lambda v: v not in Val)
