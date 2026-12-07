---- MODULE substitute_java_no_te ----
\* -noGenerateSpecTE: TLC sets up no trace spec, so has not read Integers
\* when the substitution fails: + is Naturals' in Java.
\* options: -noGenerateSpecTE
EXTENDS Naturals
CONSTANT C
VARIABLE x
Foo == 1 + "a"
Init == x = C
Next == x' = x
====
CONSTANT C <- Foo
INIT Init
NEXT Next
