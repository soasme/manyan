---- MODULE ss_sets ----
\* book: Specifying Systems, 1.2, 6.1, 16.1.6, 16.1.9-16.1.11: sets, tuples, Cartesian products, strings, numerals.
\* book: expected — every ASSUME holds: "No error has been found", exit 0.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

\* book: §1.2 p12
ASSUME {0, 1, 2} = {2, 1, 0} /\ {2, 1, 0} = {0, 0, 1, 2, 2}
ASSUME ({1, -5, 3} \cap {1, 2, 3, 5, 7}) = ({1, 3})
ASSUME ({1, -5} \cup {1, 5, 7}) = ({-5, 1, 5, 7})
ASSUME ({1, -5, 3} \ {1, 5, 7}) = ({-5, 3})
ASSUME {1, 3} \subseteq {3, 2, 1}
\* book: §6.1 p65
ASSUME (UNION {{1, 2}, {2, 3}, {3, 4}}) = ({1, 2, 3, 4})
ASSUME (SUBSET {1, 2}) = ({{}, {1}, {2}, {1, 2}})
ASSUME SUBSET {1, 2} = {{}, {1}, {2}, {1, 2}}
\* book: §6.1 p66
ASSUME ({n \in 0..9 : n % 2 = 1}) = ({1, 3, 5, 7, 9})
ASSUME (<<7 \in {n \in Nat : n % 2 = 1}, 4 \in {n \in Nat : n % 2 = 1}>>) = (<<TRUE, FALSE>>)
ASSUME ({2 * n + 1 : n \in 0..4}) = ({1, 3, 5, 7, 9})
ASSUME ({x + y : x \in {1, 2}, y \in {10, 20}}) = ({11, 12, 21, 22})
ASSUME ({<<y, z>> \in {1, 2} \X {1, 2} : y < z}) = ({<<1, 2>>})
ASSUME (<<Cardinality({}), Cardinality({1, 2, 3}), Cardinality({1, 1, 2})>>) = (<<0, 3, 2>>)
ASSUME (<<IsFiniteSet({}), IsFiniteSet({1, 2}), IsFiniteSet(1..1000)>>) = (<<TRUE, TRUE, TRUE>>)
ASSUME ~(IsFiniteSet(Nat))
ASSUME <<1, {1}>> # <<1, {2}>>
\* book: §16.1.6 p299
ASSUME ({<<a, b>> \in (0..3) \X (0..3) : a > b}) = ({<<1, 0>>, <<2, 0>>, <<2, 1>>, <<3, 0>>, <<3, 1>>, <<3, 2>>})
ASSUME <<3, 1>> \in {<<a, b>> \in Nat \X Nat : a > b}
ASSUME ~(<<1, 3>> \in {<<a, b>> \in Nat \X Nat : a > b})
ASSUME ({<<a, b, c>> : a, b \in {0, 1}, c \in {7}}) = ({<<0, 0, 7>>, <<0, 1, 7>>, <<1, 0, 7>>, <<1, 1, 7>>})
\* book: §16.1.6 p300
ASSUME ({1, 2} = {2, 1}) /\ ({1} # {1, 2}) /\ (3 \notin {1, 2}) /\ ~(1 \notin {1, 2})
ASSUME (<<{1, 2} \cup {2, 3}, {1, 2} \cap {2, 3}, {1, 2} \ {2, 3}, {1} \subseteq {1, 2}, {1, 3} \subseteq {1, 2}>>) = (<<{1, 2, 3}, {2}, {1}, TRUE, FALSE>>)
ASSUME {} \subseteq {}
ASSUME {1, 2} \cup {2, 3} = UNION {{1, 2}, {2, 3}}
ASSUME (<<UNION {}, SUBSET {}, UNION {{}}>>) = (<<{}, {{}}, {}>>)
ASSUME ({x \in {} : TRUE}) = ({})
ASSUME ~(1 \in {})
\* book: §16.1.6 p301
ASSUME ({<<x, y>> \in {<<1, 2>>, <<3, 3>>, <<1, 2, 3>>} : x = y}) = ({<<3, 3>>})
ASSUME ({<<x, y>> \in {<<1, 2>>, <<3, 3>>, <<1, 2, 3>>} : TRUE}) = ({<<1, 2>>, <<3, 3>>})
ASSUME {x + y : x \in {1, 2}, y \in {10}} = UNION {{x + y : x \in {1, 2}} : y \in {10}}
ASSUME ({x + y : x, y \in {1, 2}}) = ({2, 3, 4})
ASSUME ({x + y : <<x, y>> \in {<<1, 2>>, <<5, 6>>}}) = ({3, 11})
ASSUME ({x : <<x, y>> \in {<<1, 2>>, <<5, 6>>}}) = ({1, 5})
ASSUME ({e : e \in {}}) = ({})
\* book: §16.1.9 p306
ASSUME <<1, 2, 3>> \in Nat \X Nat \X Nat
ASSUME <<<<1, 2>>, 3>> \in (Nat \X Nat) \X Nat
ASSUME <<1, <<2, 3>>>> \in Nat \X (Nat \X Nat)
ASSUME ~(<<1, 2, 3>> \in (Nat \X Nat) \X Nat)
ASSUME ~(<<<<1, 2>>, 3>> \in Nat \X Nat \X Nat)
ASSUME <<1, 2, 3>> # <<<<1, 2>>, 3>>
ASSUME <<1, 2, 3>> # <<1, <<2, 3>>>>
ASSUME <<1, 2, 3>> = <<1, 2, 3>>
ASSUME (DOMAIN <<>>) = ({})
ASSUME <<>> = [x \in {} |-> 7]
ASSUME <<>> = [a \in {} |-> "q"]
ASSUME ({<<e>> : e \in {1, 2}}) = ({<<1>>, <<2>>})
ASSUME (<<4, 5, 6>>[2]) = (5)
ASSUME (DOMAIN <<4, 5, 6>>) = (1..3)
\* book: §16.1.9 p307
ASSUME ({1, 2} \X {"a"}) = ({<<1, "a">>, <<2, "a">>})
ASSUME {1} \X {} = {}
ASSUME {1} \X {2} \X {3} = {<<1, 2, 3>>}
\* book: §16.1.10 p307
ASSUME "abc" \in STRING
ASSUME "" \in STRING
ASSUME (Len("a\\\"b\"")) = (5)
ASSUME (<<Len("\t"), Len("\n"), Len("\f"), Len("\r"), Len("\\"), Len("\"")>>) = (<<1, 1, 1, 1, 1, 1>>)
ASSUME "\t" # "\n" /\ "\n" # "\f" /\ "\f" # "\r" /\ "\r" # "\t" /\ "\t" # " "
\* book: §16.1.11 p307
ASSUME (<<63, \b111111, \o77, \h3F, \H3F, \h3f, \B111111, \O77>>) = (<<63, 63, 63, 63, 63, 63, 63, 63>>)
ASSUME 63 = 6 * 10 + 3 /\ 40 + 23 = 63
====
