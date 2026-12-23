\* As replace_unscoped_instance, where I!D is a value.
---- MODULE replace_unscoped_instance_value ----
EXTENDS Base
BadFlag == LET B == INSTANCE Base IN B!Flag \/ x = 2
Inv == Flag
====
CONSTANT Flag <- BadFlag
INIT Init
NEXT Next
INVARIANT Inv
