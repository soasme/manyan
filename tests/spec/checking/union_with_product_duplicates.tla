---- MODULE union_with_product_duplicates ----
\* As TLC, a union with S \X T is its two sets' elements: one in both is a
\* successor twice. (#865)
EXTENDS Naturals
VARIABLE t
Start == t = <<1, 2>>
Step == t' \in (({1} \X {2}) \cup {t})
====
INIT Start
NEXT Step
