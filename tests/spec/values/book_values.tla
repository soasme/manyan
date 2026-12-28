---- MODULE book_values ----
\* options: -strict
\* semantics: DOMAIN "ab" is 1..2 and Seq({}) = {<<>>}, where TLC fails
\* Specifying Systems: a string is a sequence of characters (16.1.10),
\* Seq({}) is the set of the one empty sequence.
EXTENDS Integers, Sequences, TLC
ASSUME PrintT(<<DOMAIN "ab", DOMAIN "">>)
ASSUME PrintT(<<Seq({}) = {<<>>}, {<<>>} = Seq({}), Seq({}) \subseteq {<<>>}>>)
ASSUME PrintT(<<-7 \div 2, 7 \div 2>>)
====
