---- MODULE print_written ----
\* TLC prints SUBSET S of S of 7 elements or more as written, and [S -> T],
\* [a: S] and S \X T of 2000 elements or more; its pretty printer breaks
\* SUBSET {...}, not SUBSET (1..7), and reads Nat as a name.
EXTENDS Naturals, TLC
ASSUME PrintT(<<SUBSET (1..7), SUBSET (1..6) = SUBSET (1..6), SUBSET {1, 2}>>)
ASSUME PrintT(SUBSET [a: 1..7])
ASSUME PrintT(SUBSET ((1..2) \X (1..4)))
ASSUME PrintT(<<[1..11 -> 1..2], [a: 1..2000], (1..40) \X (1..50)>>)
ASSUME PrintT(<<Nat, "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa", "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb">>)
ASSUME Assert(FALSE, <<SUBSET {1, 2, 3, 4, 5, 6, 7}, ToString([1..10 -> 1..2] = {})>>)
====
