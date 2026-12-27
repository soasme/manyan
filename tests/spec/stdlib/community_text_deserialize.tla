---- MODULE community_text_deserialize ----
\* IOUtils' TXT Deserialize, and the ClassCastException text of it and of
\* Serialize, as TLC's. (#168)
\* options: -allow-io
EXTENDS TLC, IOUtils, Sequences, Naturals
O(cs) == [format |-> "TXT", charset |-> cs]
T(f, o) == PrintT(Deserialize(f, o))
ASSUME T("a.data", O("UTF-8"))
ASSUME PrintT(Len(Deserialize("a.data", O("UTF-8")).stdout))
ASSUME T("a.data", O("ISO-8859-1"))
ASSUME T("empty.data", O("UTF-8"))
ASSUME T("u16.data", O("UTF-16"))
ASSUME T("bad.data", O("UTF-8"))
ASSUME T("bad.data", O("US-ASCII"))
ASSUME T("nope.data", O("UTF-8"))
ASSUME T(".", O("UTF-8"))
ASSUME T("a.data", [format |-> "TXT"])
ASSUME T("a.data", O(5))
ASSUME T(5, O("UTF-8"))
ASSUME T("a.data", [format |-> "TXT", charset |-> "UTF-8", openOptions |-> <<"READ">>])
ASSUME PrintT(Serialize(5, "o.data", [format |-> "TXT", charset |-> "UTF-8", openOptions |-> <<>>]))
ASSUME PrintT(Serialize("x", 5, [format |-> "TXT", charset |-> "UTF-8", openOptions |-> <<>>]))
ASSUME PrintT(Serialize(TRUE, "o.data", [format |-> "TXT", charset |-> "UTF-8", openOptions |-> <<>>]))
ASSUME PrintT(Serialize({1}, "o.data", [format |-> "TXT", charset |-> "UTF-8", openOptions |-> <<>>]))
ASSUME PrintT(Serialize("x", "o.data", [format |-> "TXT", charset |-> 5, openOptions |-> <<>>]))
ASSUME PrintT(Serialize("x", "o.data", [format |-> "TXT", charset |-> "UTF-8", openOptions |-> <<"NOPE">>]))
====
