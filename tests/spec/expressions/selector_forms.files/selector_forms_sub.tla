---- MODULE selector_forms_sub ----
EXTENDS Naturals
CONSTANT c
Sum(S) == {i + c : i \in S}
Plus == c + 1
Read == (lab :: c) + 1
====
