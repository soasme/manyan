---- MODULE BagsExt ----
\* The operator the test uses: TLC and Manyan replace it by their own.
LOCAL INSTANCE Naturals
LOCAL INSTANCE Sequences
FoldBag(op(_, _), base, B) == base
====
