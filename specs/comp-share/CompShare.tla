---- MODULE CompShare ----
(***************************************************************************)
(* -comp writes C for an action as many small functions, each made as the  *)
(* code is walked, a function's callees made before it. A function whose  *)
(* text is the text of one made before it (with its callees as they are    *)
(* then called) is not written again: a call of it is a call of the first. *)
(* A function that only calls another function is not written either: its  *)
(* calls are calls of that function. A function of an action that could    *)
(* not be made whole (out of memory) is forgotten with the action.         *)
(*                                                                          *)
(* A function here is its text: a sequence of effects and calls of the     *)
(* functions made before it. Running a function is the effects it has, in  *)
(* order, a call's where it stands.                                        *)
(*                                                                          *)
(* Guarantees: every function made runs the effects it did without         *)
(* sharing, in the same order, and calls only functions that are written.  *)
(***************************************************************************)
EXTENDS Naturals, Sequences

CONSTANTS Funcs,      \* the functions made, 1 .. Funcs, in the order made
          Effects,    \* what a function can do besides calling
          Len2,       \* the longest text
          Compare,    \* "text": equal texts share, as built; "shape": equal but for the numbers of their callees
          Forward,    \* "only": a text that is one call is that call, as built; "first": a text that starts with a call
          Forget      \* "dropped": the texts of a function made for an action that failed are forgotten, as built; "kept"

Items(f, lo) == {<<"eff", e>> : e \in Effects} \cup {<<"call", g>> : g \in lo .. f - 1}

VARIABLES text,       \* function f's text
          failed      \* how many functions, from the first, belong to an action that failed
vars == <<text, failed>>

Texts(f, lo) == UNION {[1 .. n -> Items(f, lo)] : n \in 0 .. Len2}

\* Every assignment of texts to the functions 1 .. f: a function after the failed ones calls only functions after them.
RECURSIVE Space(_)
Space(f) == IF f = 0 THEN {<<>>}
            ELSE {Append(t, x) : t \in Space(f - 1), x \in Texts(f, IF f > failed THEN failed + 1 ELSE 1)}

TypeOK == failed \in 0 .. 2

Init == /\ failed \in 0 .. 2
        /\ text \in Space(Funcs)
Spec == Init /\ [][FALSE]_vars

\* Running a function, unshared: its effects in order.
RECURSIVE Run(_, _), Cat(_, _, _)
Run(tx, f) == Cat(tx, tx[f], 1)
Cat(tx, s, i) == IF i > Len(s) THEN <<>>
                 ELSE (IF s[i][1] = "eff" THEN <<s[i][2]>> ELSE Run(tx, s[i][2])) \o Cat(tx, s, i + 1)

\* A text with each callee as called after sharing (prev), or with no callee numbers.
RECURSIVE Renamed(_, _), Erased(_)
Renamed(s, prev) == IF s = <<>> THEN <<>>
                    ELSE <<IF Head(s)[1] = "call" THEN <<"call", prev[Head(s)[2]].num>> ELSE Head(s)>> \o Renamed(Tail(s), prev)
Erased(s) == IF s = <<>> THEN <<>>
             ELSE <<IF Head(s)[1] = "call" THEN <<"call", 0>> ELSE Head(s)>> \o Erased(Tail(s))

\* What the sharing makes of the functions 1 .. n: for each its number as called, and its text so.
RECURSIVE Made(_)
Made(n) ==
  IF n = 0 THEN <<>> ELSE
  LET prev == Made(n - 1)
      ren == Renamed(text[n], prev)
      Shape(s) == IF Compare = "text" THEN s ELSE Erased(s)
      forwards == IF Forward = "only" THEN Len(ren) = 1 /\ ren[1][1] = "call"
                  ELSE Len(ren) >= 1 /\ ren[1][1] = "call"
      known == {h \in 1 .. n - 1 : /\ prev[h].num = h
                                   /\ (Forget = "kept" \/ h > failed \/ n <= failed)
                                   /\ Shape(prev[h].text) = Shape(ren)}
      Least(S) == CHOOSE x \in S : \A y \in S : x <= y
  IN prev \o <<[text |-> ren,
                num |-> IF forwards THEN ren[1][2] ELSE IF known # {} THEN Least(known) ELSE n]>>

Shared == Made(Funcs)
Written == {f \in 1 .. Funcs : Shared[f].num = f}

\* The functions of an action that is kept (those after the failed ones).
Kept == (failed + 1) .. Funcs
Plain == [f \in 1 .. Funcs |-> text[f]]
Shown == [f \in 1 .. Funcs |-> Shared[f].text]

Same == \A f \in Kept :
          /\ Shared[f].num \in Kept          \* a call of a function that is written, and not forgotten
          /\ Shared[f].num \in Written
          /\ Run(Shown, Shared[f].num) = Run(Plain, f)
====
