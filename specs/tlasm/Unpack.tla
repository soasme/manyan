------------------------------- MODULE Unpack -------------------------------
(* Unpacking a forge's archive into a directory of its own (deps/unpack.h),
   one entry at a time.  An entry's path, and a link's target, may leave the
   directory by ".." or "/"; a path may go through a link made by an earlier
   entry.  The guarantee: no file is written outside the directory, and an
   archive that is taken leaves no link that leads outside. *)
EXTENDS Naturals

CONSTANTS
    Spelling,   \* a path that leaves by its spelling is refused
    Through,    \* nothing is written through a link
    After       \* a link that leads outside fails the archive

Names == {"x", "l", "l/x", "../x", "/x"}
Targets == {"x", "l", "..", "/"}
Entries == [name : Names, kind : {"file"}, target : {"x"}] \cup [name : Names, kind : {"link"}, target : Targets]

LeadsOut(t) == t \in {"..", "/"}

VARIABLES
    links,      \* the links made, <<name, target>>
    outside,    \* whether anything was written outside the directory
    state,      \* "unpacking", "taken" or "refused"
    n           \* entries read

vars == <<links, outside, state, n>>

Link(name) == \E l \in links : l[1] = name

\* Where a file of this name lands.
Lands(name) ==
    CASE name \in {"../x", "/x"} -> "outside"
      [] name = "l/x" /\ \E l \in links : l[1] = "l" /\ LeadsOut(l[2]) -> "outside"
      [] OTHER -> "inside"

Init == links = {} /\ outside = FALSE /\ state = "unpacking" /\ n = 0

Entry(e) ==
    /\ state = "unpacking" /\ n < 3
    /\ n' = n + 1
    /\ IF \/ Spelling /\ e.name \in {"../x", "/x"}
          \/ Through /\ e.name = "l/x" /\ Link("l")
       THEN state' = "refused" /\ UNCHANGED <<links, outside>>
       ELSE /\ outside' = (outside \/ Lands(e.name) = "outside")
            /\ links' = {l \in links : l[1] # e.name} \cup (IF e.kind = "link" THEN {<<e.name, e.target>>} ELSE {})
            /\ UNCHANGED state

End ==
    /\ state = "unpacking"
    /\ state' = IF After /\ \E l \in links : LeadsOut(l[2]) THEN "refused" ELSE "taken"
    /\ UNCHANGED <<links, outside, n>>

Next == End \/ \E e \in Entries : Entry(e)

Spec == Init /\ [][Next]_vars

NothingOutside == ~outside /\ (state = "taken" => \A l \in links : ~LeadsOut(l[2]))
=============================================================================
