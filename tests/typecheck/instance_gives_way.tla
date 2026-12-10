---- MODULE instance_gives_way ----
\* An instance's vars gives way to the module's own, typed: Next, which
\* uses it, is checked after it however the declarations are sorted.
\* (Found by tlaplus/Examples' c1cs/APc1cs in make full-bench-symbolic.)
VARIABLE
  \* @type: Int;
  x
\* @type: <<Int>>;
vars == <<x>>
INSTANCE instance_gives_way_inner
====
