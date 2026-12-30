---- MODULE community_text_serialize_error ----
\* An argument of IOUtils' TXT Serialize or Deserialize that fails to
\* evaluate, which TLC's method catches and returns in its record. (#168)
\* options: -allow-io
EXTENDS TLC, IOUtils, Naturals
O == [format |-> "TXT", charset |-> "UTF-8", openOptions |-> <<"WRITE", "CREATE", "TRUNCATE_EXISTING">>]
ASSUME PrintT(Serialize(ToString(1 \div 0), "o.data", O))
ASSUME PrintT(Serialize("x", ToString(1 % 0), O))
ASSUME PrintT(Serialize(IF Assert(FALSE, "no") THEN "x" ELSE "y", "o.data", O))
ASSUME PrintT(Serialize(ToString(1 \div 0), ToString(1 % 0), O))
ASSUME PrintT(Deserialize(ToString(1 \div 0), O))
ASSUME PrintT(Serialize("after", "o.data", O))
====
