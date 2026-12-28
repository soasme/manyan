---- MODULE Bitwise ----
LOCAL INSTANCE Integers
RECURSIVE shiftR(_,_)
shiftR(n,pos) ==
    IF pos = 0
    THEN n
    ELSE shiftR(IF n % 2 = 1 THEN (n-1) \div 2 ELSE n \div 2, pos - 1)
====
