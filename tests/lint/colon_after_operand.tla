---- MODULE colon_after_operand ----
\* !: after an operand selector, or not after a name, is an error, as SANY.
EXTENDS Naturals
Area == (2 * 3) * (4 + 5)
Lab == a :: (1 + 2) * 3
Pc == Area!2!1!:
Pd == Area!2!:
Pe == Area!:
Pf == Area!:!:
Pg == Lab!a!:
Ph == Lab!a!1!:
Pi == Area!<<!:
Pj == Area!2!1!:!:
Pk == Area!2!1!:!2
Pl == Area!2!:!1
Cs == CASE TRUE -> 1 [] OTHER -> 2
Pm == Cs!1!2!:
Pn == Cs!1!:
====
