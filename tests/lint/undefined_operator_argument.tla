---- MODULE undefined_operator_argument ----
\* An operator symbol nothing defines, as an argument, is two errors, and the
\* check goes on, as SANY.
Fold(Join(_, _), z) == Join(z, z)
Each(Flip(_), z) == Flip(z)
Total == Fold( * , 1)
Total3 == Each( -. , 1)
Total4 == Each(-., 1)
Total5 == Fold( + , 1)
Total6 == Each( \lnot , 1)
Total7 == Fold( \lnot , 1)
Total8 == Each( Foo , 1)
Total9 == Fold( Foo , 1)
Total10 == Fold( ' , 1)
Total11 == Each( ' , 1)
Total12 == Each( \cup , 1)
====
