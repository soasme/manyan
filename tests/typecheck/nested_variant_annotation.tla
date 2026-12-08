---- MODULE nested_variant_annotation ----
\* (apalache-json-002) Annotations nested deep: six variant tags, records
\* and function types; Apalache 0.62.0 parsed them in exponential time.
VARIABLE
  \* @type: Tag1(Tag2(Tag3(Tag4(Tag5(Tag6(MODEL))))));
  x,
  \* @type: { f1: { f2: { f3: { f4: { f5: { f6: Int } } } } } };
  y,
  \* @type: Int -> (Int -> (Int -> (Int -> (Int -> (Int -> Int)))));
  z
Init == TRUE
Next == UNCHANGED <<x, y, z>>
====
