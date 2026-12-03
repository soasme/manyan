---- MODULE community_overrides ----
\* CommunityModules' operators TLC computes in Java, of the jar it runs
\* with: FoldSet applies op(x, acc) in TLC's order of the set, which a
\* fold that is not commutative shows; ReplaceAllSubSeqs replaces in
\* strings; Bitwise works on Java's ints; IsPrefix compares by equals.
EXTENDS Integers, Sequences, FiniteSetsExt, SequencesExt, Functions, Combinatorics, Bitwise, TLC
ASSUME PrintT(<<FoldSet(LAMBDA x, y : y \o <<x>>, <<>>, {3, 1, 2}), FoldSet(LAMBDA x, y : <<x>> \o y, <<>>, {"b", "a"}),
                FoldSet(LAMBDA x, y : y \o <<x>>, <<>>, SUBSET {1, 2}), FoldSet(LAMBDA x, y : x + y, 0, {})>>)
ASSUME PrintT(<<Quantify(1..10, LAMBDA x : x % 3 = 0), Quantify({}, LAMBDA x : x)>>)
ASSUME PrintT(<<SetToSeqs({3, 1, 2}), SetToSeqs({})>>)
ASSUME PrintT(<<Contains(<<1, 2>>, 2), Contains(<<>>, "a"), Contains([i \in 1..2 |-> {i}], {3})>>)
ASSUME PrintT(<<LongestCommonPrefix({"abc", "abd", "ab"}), LongestCommonPrefix({"x", "abc"}),
                LongestCommonPrefix({<<1, 2, 3>>, <<1, 2>>, <<1, 2, 4>>}), LongestCommonPrefix({<<>>})>>)
ASSUME PrintT(<<FoldLeft(LAMBDA x, y : x - y, 10, <<1, 2, 3>>), FoldRight(LAMBDA x, y : x - y, <<1, 2, 3>>, 10),
                FoldLeftDomain(LAMBDA x, y : x \o <<y>>, <<>>, <<"a", "b">>),
                FoldRightDomain(LAMBDA x, y : <<x>> \o y, <<"a", "b">>, <<>>)>>)
ASSUME PrintT(<<ReplaceFirstSubSeq("x", "ab", "cabab"), ReplaceFirstSubSeq("xy", "", "abc"), ReplaceFirstSubSeq("x", "q", "abc"),
                ReplaceAllSubSeqs("x", "aa", "aaaaa"), ReplaceAllSubSeqs("", "a", "banana"), ReplaceAllSubSeqs("x", "", "ab"),
                ReplaceAllSubSeqs("x", "", ""), ReplaceAllSubSeqs(<<9>>, <<1>>, <<1, 2, 1>>)>>)
ASSUME PrintT(<<RemoveFirst(<<1, 2, 1>>, 1), RemoveFirst(<<1, 2>>, 3), RemoveFirstMatch(<<1, 2, 3>>, LAMBDA x : x > 1)>>)
ASSUME PrintT(<<Suffixes(<<1, 2, 3>>), Suffixes(<<>>), AllSubSeqs(<<1, 1, 2>>), AllSubSeqs(<<>>)>>)
ASSUME PrintT(<<IsInjective(<<1, 2>>), IsInjective([a |-> 1, b |-> 1]), IsInjective(<<>>),
                AntiFunction([a |-> 1, b |-> 0, c |-> 1]), AntiFunction(<<3, 1, 3, 2>>), AntiFunction(<<>>)>>)
ASSUME PrintT(<<choose(5, 2), choose(5, 0), choose(5, 6), choose(0, 0), choose(30, 15), choose(2147483647, 1)>>)
ASSUME PrintT(<<And(5, 3, 3, 0), (-1) & 3, (-8) & (-3), Not(5), Not(0), Not(-5), Not(1073741824), shiftR(8, 1), shiftR(-8, 1), shiftR(8, 33)>>)
ASSUME PrintT(<<IsPrefix(<<1>>, <<1, 2>>), IsPrefix(<<1, 2>>, <<1>>), IsPrefix("ab", "abc")>>)
ASSUME PrintT(choose(40, 20))
====
