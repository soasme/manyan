---- MODULE unicode_image_of ----
\* {a \in b : c \in d} is not allowed, as SANY, written with \in only: with ∈ it
\* is the image of a ∈ b.
Image == {h(p, q) ∈ r : p ∈ {1}, q ∈ {2}}
Mixed == {h(p, q) ∈ r : p \in {1}, q ∈ {2}}
====
