---- MODULE recursive_primed_argument ----
EXTENDS Naturals
VARIABLE zz
RECURSIVE Up(_,_), Down(_)
Up(a, b) == IF a THEN b ELSE Up(a, b') + Up(a', b)
Down(a) == IF a THEN a' ELSE Down(a)
Outer == Up(1, zz')
Later == Down(zz')
====
