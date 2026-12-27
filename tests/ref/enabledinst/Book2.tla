---- MODULE Book2 ----
\* Specifying Systems 17.8's examples: each Book* is TRUE in the book.
EXTENDS Naturals
VARIABLE z
I1 == INSTANCE N1 WITH x <- z, y <- z
I2 == INSTANCE N2 WITH u <- z, v <- z
Book1 == I1!F
Book2 == I2!C
Book3 == ~ I2!B(I2!A)
Init == z = 0
Next == z' = 1 - z
Spec == Init /\ [][Next]_z
Inv == Book2
====
