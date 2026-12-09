---- MODULE decl_order ----
\* Apalache sorts the declarations before it checks them, layer by layer:
\* B, which uses no declaration, before A, which uses x. Of the two that
\* fail, it reports B. (Found by FuzzTLA's pbt corpus with -symbolic.)
EXTENDS Integers

VARIABLE
  \* @type: Int;
  x

\* @type: Bool;
A == x' = "a"

\* @type: Bool;
B == 1 = "b"

\* @type: Bool;
C == A \/ B
====
