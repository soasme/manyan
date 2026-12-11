---- MODULE unknown_path_selectors ----
\* As SANY: a path that names nothing is named by its names, its selectors
\* left out, through the last of them; and a prefix operator nothing
\* defines, after a label, is located at the operator, not the label.
\* (make fuzz-lint-oracle seed 1243, from name_selector_let.)
A == {lab :: -1}
P == F!1!lab
Q == F!G!<<!H(1)!:!lab
====
