import Manyanlib.Ref.Spec.ProveFlat
import Manyanlib.Ref.Spec.Induction
import Manyanlib.Ref.Spec.Tla
import Manyanlib.Ref.Spec.Liveness
import Manyanlib.Ref.Spec.ToLtl
import Manyanlib.Ref.Spec.ToLtlSet

/-! Goals of the theorems of module FairSet, one for each step of their
proofs: of every model of TLAPS's axioms, each constant of any value (`c`)
the assumptions hold of. Written by `manyan-sem prove`. -/

set_option linter.unusedVariables false
set_option autoImplicit false

namespace FairSet
open Manyanlib.Ref Manyanlib.Ref.Spec Manyanlib.Ref.Spec.Model

def m : Module :=
  { name := "FairSet", extends_ := ["TLAPS"], consts := ["Procs"], vars := ["done"],
    arities := [], locals := [], declAt := [("Procs", 0), ("done", 0)],
    instances := [],
    assumes := [],
    defs := [
      ("vars", [], .op "<<>>" [.name "done"]),
      ("Init", [], .op "=" [.name "done", .op "{}" []]),
      ("Finish", ["p"], .op
  "/\\"
  [.op "\\notin" [.name "p", .name "done"],
   .op
     "="
     [.op "'" [.name "done"],
      .op
        "\\cup"
        [.name "done", .op "{}" [.name "p"]]]]),
      ("CupAll", [], .op
  "\\cup"
  [.name "Procs", .op "{}" [.int 0]]),
      ("CupNext", [], .bind
  (.ex)
  "p"
  (.name "CupAll")
  (.op "Finish" [.name "p"])),
      ("CupSpec", [], .op
  "/\\"
  [.op
     "/\\"
     [.name "Init",
      .op
        "[]"
        [.op
           "[A]_"
           [.name "CupNext", .name "vars"]]],
   .bind
     (.all)
     "p"
     (.name "CupAll")
     (.op
       "WF_"
       [.name "vars",
        .op "Finish" [.name "p"]])]),
      ("Cup", [], .op
  "=>"
  [.name "CupSpec",
   .bind
     (.all)
     "p"
     (.name "CupAll")
     (.op
       "~>"
       [.op
          "\\notin"
          [.name "p", .name "done"],
        .op
          "\\in"
          [.name "p", .name "done"]])]),
      ("CrossAll", [], .op "\\X" [.name "Procs", .name "Procs"]),
      ("CrossNext", [], .bind
  (.ex)
  "p"
  (.name "CrossAll")
  (.op "Finish" [.name "p"])),
      ("CrossSpec", [], .op
  "/\\"
  [.op
     "/\\"
     [.name "Init",
      .op
        "[]"
        [.op
           "[A]_"
           [.name "CrossNext", .name "vars"]]],
   .bind
     (.all)
     "p"
     (.name "CrossAll")
     (.op
       "WF_"
       [.name "vars",
        .op "Finish" [.name "p"]])]),
      ("Cross", [], .op
  "=>"
  [.name "CrossSpec",
   .bind
     (.all)
     "p"
     (.name "CrossAll")
     (.op
       "~>"
       [.op
          "\\notin"
          [.name "p", .name "done"],
        .op
          "\\in"
          [.name "p", .name "done"]])]),
      ("SubAll", [], .op "SUBSET" [.name "Procs"]),
      ("SubNext", [], .bind
  (.ex)
  "p"
  (.name "SubAll")
  (.op "Finish" [.name "p"])),
      ("SubSpec", [], .op
  "/\\"
  [.op
     "/\\"
     [.name "Init",
      .op
        "[]"
        [.op
           "[A]_"
           [.name "SubNext", .name "vars"]]],
   .bind
     (.all)
     "p"
     (.name "SubAll")
     (.op
       "WF_"
       [.name "vars",
        .op "Finish" [.name "p"]])]),
      ("Sub", [], .op
  "=>"
  [.name "SubSpec",
   .bind
     (.all)
     "p"
     (.name "SubAll")
     (.op
       "~>"
       [.op
          "\\notin"
          [.name "p", .name "done"],
        .op
          "\\in"
          [.name "p", .name "done"]])]),
      ("FiltAll", [], .bind
  (.filter)
  "q"
  (.name "Procs")
  (.op "#" [.name "q", .int 0])),
      ("FiltNext", [], .bind
  (.ex)
  "p"
  (.name "FiltAll")
  (.op "Finish" [.name "p"])),
      ("FiltSpec", [], .op
  "/\\"
  [.op
     "/\\"
     [.name "Init",
      .op
        "[]"
        [.op
           "[A]_"
           [.name "FiltNext", .name "vars"]]],
   .bind
     (.all)
     "p"
     (.name "FiltAll")
     (.op
       "WF_"
       [.name "vars",
        .op "Finish" [.name "p"]])]),
      ("Filt", [], .op
  "=>"
  [.name "FiltSpec",
   .bind
     (.all)
     "p"
     (.name "FiltAll")
     (.op
       "~>"
       [.op
          "\\notin"
          [.name "p", .name "done"],
        .op
          "\\in"
          [.name "p", .name "done"]])]),
      ("MapAll", [], .bind
  (.map)
  "q"
  (.name "Procs")
  (.op "<<>>" [.name "q"])),
      ("MapNext", [], .bind
  (.ex)
  "p"
  (.name "MapAll")
  (.op "Finish" [.name "p"])),
      ("MapSpec", [], .op
  "/\\"
  [.op
     "/\\"
     [.name "Init",
      .op
        "[]"
        [.op
           "[A]_"
           [.name "MapNext", .name "vars"]]],
   .bind
     (.all)
     "p"
     (.name "MapAll")
     (.op
       "WF_"
       [.name "vars",
        .op "Finish" [.name "p"]])]),
      ("Map", [], .op
  "=>"
  [.name "MapSpec",
   .bind
     (.all)
     "p"
     (.name "MapAll")
     (.op
       "~>"
       [.op
          "\\notin"
          [.name "p", .name "done"],
        .op
          "\\in"
          [.name "p", .name "done"]])])] }

def mods : List Module := [
  { name := "TLAPS", extends_ := [], consts := [], vars := [],
    arities := [], locals := [], declAt := [],
    instances := [],
    assumes := [],
    defs := [
      ("PTL", [], .bool true),
      ("SMT", [], .bool true),
      ("Zenon", [], .bool true)] }]

/-- The constants, of the module and those it extends. -/
def cnames : List _root_.String := ["Procs"]

/-- The operator constants, of the module and those it extends. -/
def onames : List _root_.String := []

/-- The constants, each `c`'s value or operator of values. -/
noncomputable def κ {U : Type} (M : Model U) (c : Consts U) : Scope U :=
  M.constsScope cnames onames c

/-- What `e` means in the module as written. -/
noncomputable def sem {U : Type} (M : Model U) (c : Consts U) (e : Expr) : Exp U :=
  M.modSem mods (mods.length + 1) m (κ M c) e

/-- The definitions of the module and of those it extends, in order. -/
def D : List (_root_.String × List _root_.String × Expr) := flatPlain mods (mods.length + 1) m

/-- Each expression: a plain module means each as its definitions do. -/
def ok (e : Expr) : Bool := true

/-- The scope they make. -/
noncomputable def S {U : Type} (M : Model U) (c : Consts U) : Scope U :=
  M.scopeOf (κ M c ++ M.preludeScope) D

/-- Each definition uses only what is defined before it, and no name twice:
checked once, as each lemma below needs both. -/
theorem D_later_26 : laterUses? (D.drop 26) = true := by decide +kernel
theorem D_later_25 : laterUses? (D.drop 25) = true := laterUses?_at (by decide +kernel) D_later_26
theorem D_later_24 : laterUses? (D.drop 24) = true := laterUses?_at (by decide +kernel) D_later_25
theorem D_later_23 : laterUses? (D.drop 23) = true := laterUses?_at (by decide +kernel) D_later_24
theorem D_later_22 : laterUses? (D.drop 22) = true := laterUses?_at (by decide +kernel) D_later_23
theorem D_later_21 : laterUses? (D.drop 21) = true := laterUses?_at (by decide +kernel) D_later_22
theorem D_later_20 : laterUses? (D.drop 20) = true := laterUses?_at (by decide +kernel) D_later_21
theorem D_later_19 : laterUses? (D.drop 19) = true := laterUses?_at (by decide +kernel) D_later_20
theorem D_later_18 : laterUses? (D.drop 18) = true := laterUses?_at (by decide +kernel) D_later_19
theorem D_later_17 : laterUses? (D.drop 17) = true := laterUses?_at (by decide +kernel) D_later_18
theorem D_later_16 : laterUses? (D.drop 16) = true := laterUses?_at (by decide +kernel) D_later_17
theorem D_later_15 : laterUses? (D.drop 15) = true := laterUses?_at (by decide +kernel) D_later_16
theorem D_later_14 : laterUses? (D.drop 14) = true := laterUses?_at (by decide +kernel) D_later_15
theorem D_later_13 : laterUses? (D.drop 13) = true := laterUses?_at (by decide +kernel) D_later_14
theorem D_later_12 : laterUses? (D.drop 12) = true := laterUses?_at (by decide +kernel) D_later_13
theorem D_later_11 : laterUses? (D.drop 11) = true := laterUses?_at (by decide +kernel) D_later_12
theorem D_later_10 : laterUses? (D.drop 10) = true := laterUses?_at (by decide +kernel) D_later_11
theorem D_later_9 : laterUses? (D.drop 9) = true := laterUses?_at (by decide +kernel) D_later_10
theorem D_later_8 : laterUses? (D.drop 8) = true := laterUses?_at (by decide +kernel) D_later_9
theorem D_later_7 : laterUses? (D.drop 7) = true := laterUses?_at (by decide +kernel) D_later_8
theorem D_later_6 : laterUses? (D.drop 6) = true := laterUses?_at (by decide +kernel) D_later_7
theorem D_later_5 : laterUses? (D.drop 5) = true := laterUses?_at (by decide +kernel) D_later_6
theorem D_later_4 : laterUses? (D.drop 4) = true := laterUses?_at (by decide +kernel) D_later_5
theorem D_later_3 : laterUses? (D.drop 3) = true := laterUses?_at (by decide +kernel) D_later_4
theorem D_later_2 : laterUses? (D.drop 2) = true := laterUses?_at (by decide +kernel) D_later_3
theorem D_later_1 : laterUses? (D.drop 1) = true := laterUses?_at (by decide +kernel) D_later_2
theorem D_later_0 : laterUses? (D.drop 0) = true := laterUses?_at (by decide +kernel) D_later_1

theorem D_later : Later D := laterUses?_sound D_later_0

theorem D_nodup : (D.map (·.1)).Nodup := nodup_of_keys (by decide +kernel)

/-- The module as written means what its definitions do. -/
theorem sem_eq {U : Type} (M : Model U) (c : Consts U) (e : Expr) (he : ok e = true) :
    sem M c e = M.den (S M c) e := by
  rw [sem, M.modSem_flat (plain?_sound (by decide +kernel)) D_nodup (scoped?_sound (by rw [scoped?_fast]; decide +kernel))
    D_later, show flatPlain mods (mods.length + 1) m = D from rfl, Model.sem, scopeRec_flat D_later]
  rfl

/-- PTL == TRUE -/
theorem «lookup_PTL» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "PTL" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 0) rfl)
    (by decide +kernel)

/-- SMT == TRUE -/
theorem «lookup_SMT» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "SMT" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 1) rfl)
    (by decide +kernel)

/-- Zenon == TRUE -/
theorem «lookup_Zenon» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Zenon" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 2) rfl)
    (by decide +kernel)

/-- vars == <<done>> -/
theorem «lookup_vars» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "vars" = some (.exp (M.den (S M c) (.op "<<>>" [.name "done"]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 3) rfl)
    (by decide +kernel)

/-- Init == done = {} -/
theorem «lookup_Init» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Init" = some (.exp (M.den (S M c) (.op "=" [.name "done", .op "{}" []]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 4) rfl)
    (by decide +kernel)

/-- Finish(p) == p \notin done /\ done' = done \cup {p} -/
theorem «lookup_Finish» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Finish" = some (.op fun as => M.den (M.bindParams ["p"] as ++ S M c) (.op
  "/\\"
  [.op "\\notin" [.name "p", .name "done"],
   .op
     "="
     [.op "'" [.name "done"],
      .op
        "\\cup"
        [.name "done", .op "{}" [.name "p"]]]])) :=
  lookup_flat (D := D) (ps := ["p"]) D_later D_nodup (List.mem_of_getElem? (i := 5) rfl)
    (by decide +kernel)

/-- CupAll == Procs \cup {0} -/
theorem «lookup_CupAll» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "CupAll" = some (.exp (M.den (S M c) (.op
  "\\cup"
  [.name "Procs", .op "{}" [.int 0]]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 6) rfl)
    (by decide +kernel)

/-- CupNext == \E p \in CupAll : Finish(p) -/
theorem «lookup_CupNext» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "CupNext" = some (.exp (M.den (S M c) (.bind
  (.ex)
  "p"
  (.name "CupAll")
  (.op "Finish" [.name "p"])))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 7) rfl)
    (by decide +kernel)

/-- CupSpec == Init /\ [] [CupNext]_vars /\ \A p \in CupAll : WF_vars(Finish(p)) -/
theorem «lookup_CupSpec» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "CupSpec" = some (.exp (M.den (S M c) (.op
  "/\\"
  [.op
     "/\\"
     [.name "Init",
      .op
        "[]"
        [.op
           "[A]_"
           [.name "CupNext", .name "vars"]]],
   .bind
     (.all)
     "p"
     (.name "CupAll")
     (.op
       "WF_"
       [.name "vars",
        .op "Finish" [.name "p"]])]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 8) rfl)
    (by decide +kernel)

/-- Cup == CupSpec => \A p \in CupAll : p \notin done ~> p \in done -/
theorem «lookup_Cup» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Cup" = some (.exp (M.den (S M c) (.op
  "=>"
  [.name "CupSpec",
   .bind
     (.all)
     "p"
     (.name "CupAll")
     (.op
       "~>"
       [.op
          "\\notin"
          [.name "p", .name "done"],
        .op
          "\\in"
          [.name "p", .name "done"]])]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 9) rfl)
    (by decide +kernel)

/-- CrossAll == Procs \X Procs -/
theorem «lookup_CrossAll» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "CrossAll" = some (.exp (M.den (S M c) (.op "\\X" [.name "Procs", .name "Procs"]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 10) rfl)
    (by decide +kernel)

/-- CrossNext == \E p \in CrossAll : Finish(p) -/
theorem «lookup_CrossNext» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "CrossNext" = some (.exp (M.den (S M c) (.bind
  (.ex)
  "p"
  (.name "CrossAll")
  (.op "Finish" [.name "p"])))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 11) rfl)
    (by decide +kernel)

/-- CrossSpec == Init /\ [] [CrossNext]_vars /\ \A p \in CrossAll : WF_vars(Finish(p)) -/
theorem «lookup_CrossSpec» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "CrossSpec" = some (.exp (M.den (S M c) (.op
  "/\\"
  [.op
     "/\\"
     [.name "Init",
      .op
        "[]"
        [.op
           "[A]_"
           [.name "CrossNext", .name "vars"]]],
   .bind
     (.all)
     "p"
     (.name "CrossAll")
     (.op
       "WF_"
       [.name "vars",
        .op "Finish" [.name "p"]])]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 12) rfl)
    (by decide +kernel)

/-- Cross == CrossSpec => \A p \in CrossAll : p \notin done ~> p \in done -/
theorem «lookup_Cross» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Cross" = some (.exp (M.den (S M c) (.op
  "=>"
  [.name "CrossSpec",
   .bind
     (.all)
     "p"
     (.name "CrossAll")
     (.op
       "~>"
       [.op
          "\\notin"
          [.name "p", .name "done"],
        .op
          "\\in"
          [.name "p", .name "done"]])]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 13) rfl)
    (by decide +kernel)

/-- SubAll == SUBSET Procs -/
theorem «lookup_SubAll» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "SubAll" = some (.exp (M.den (S M c) (.op "SUBSET" [.name "Procs"]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 14) rfl)
    (by decide +kernel)

/-- SubNext == \E p \in SubAll : Finish(p) -/
theorem «lookup_SubNext» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "SubNext" = some (.exp (M.den (S M c) (.bind
  (.ex)
  "p"
  (.name "SubAll")
  (.op "Finish" [.name "p"])))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 15) rfl)
    (by decide +kernel)

/-- SubSpec == Init /\ [] [SubNext]_vars /\ \A p \in SubAll : WF_vars(Finish(p)) -/
theorem «lookup_SubSpec» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "SubSpec" = some (.exp (M.den (S M c) (.op
  "/\\"
  [.op
     "/\\"
     [.name "Init",
      .op
        "[]"
        [.op
           "[A]_"
           [.name "SubNext", .name "vars"]]],
   .bind
     (.all)
     "p"
     (.name "SubAll")
     (.op
       "WF_"
       [.name "vars",
        .op "Finish" [.name "p"]])]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 16) rfl)
    (by decide +kernel)

/-- Sub == SubSpec => \A p \in SubAll : p \notin done ~> p \in done -/
theorem «lookup_Sub» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Sub" = some (.exp (M.den (S M c) (.op
  "=>"
  [.name "SubSpec",
   .bind
     (.all)
     "p"
     (.name "SubAll")
     (.op
       "~>"
       [.op
          "\\notin"
          [.name "p", .name "done"],
        .op
          "\\in"
          [.name "p", .name "done"]])]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 17) rfl)
    (by decide +kernel)

/-- FiltAll == {q \in Procs : q # 0} -/
theorem «lookup_FiltAll» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "FiltAll" = some (.exp (M.den (S M c) (.bind
  (.filter)
  "q"
  (.name "Procs")
  (.op "#" [.name "q", .int 0])))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 18) rfl)
    (by decide +kernel)

/-- FiltNext == \E p \in FiltAll : Finish(p) -/
theorem «lookup_FiltNext» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "FiltNext" = some (.exp (M.den (S M c) (.bind
  (.ex)
  "p"
  (.name "FiltAll")
  (.op "Finish" [.name "p"])))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 19) rfl)
    (by decide +kernel)

/-- FiltSpec == Init /\ [] [FiltNext]_vars /\ \A p \in FiltAll : WF_vars(Finish(p)) -/
theorem «lookup_FiltSpec» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "FiltSpec" = some (.exp (M.den (S M c) (.op
  "/\\"
  [.op
     "/\\"
     [.name "Init",
      .op
        "[]"
        [.op
           "[A]_"
           [.name "FiltNext", .name "vars"]]],
   .bind
     (.all)
     "p"
     (.name "FiltAll")
     (.op
       "WF_"
       [.name "vars",
        .op "Finish" [.name "p"]])]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 20) rfl)
    (by decide +kernel)

/-- Filt == FiltSpec => \A p \in FiltAll : p \notin done ~> p \in done -/
theorem «lookup_Filt» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Filt" = some (.exp (M.den (S M c) (.op
  "=>"
  [.name "FiltSpec",
   .bind
     (.all)
     "p"
     (.name "FiltAll")
     (.op
       "~>"
       [.op
          "\\notin"
          [.name "p", .name "done"],
        .op
          "\\in"
          [.name "p", .name "done"]])]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 21) rfl)
    (by decide +kernel)

/-- MapAll == {<<q>> : q \in Procs} -/
theorem «lookup_MapAll» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "MapAll" = some (.exp (M.den (S M c) (.bind
  (.map)
  "q"
  (.name "Procs")
  (.op "<<>>" [.name "q"])))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 22) rfl)
    (by decide +kernel)

/-- MapNext == \E p \in MapAll : Finish(p) -/
theorem «lookup_MapNext» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "MapNext" = some (.exp (M.den (S M c) (.bind
  (.ex)
  "p"
  (.name "MapAll")
  (.op "Finish" [.name "p"])))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 23) rfl)
    (by decide +kernel)

/-- MapSpec == Init /\ [] [MapNext]_vars /\ \A p \in MapAll : WF_vars(Finish(p)) -/
theorem «lookup_MapSpec» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "MapSpec" = some (.exp (M.den (S M c) (.op
  "/\\"
  [.op
     "/\\"
     [.name "Init",
      .op
        "[]"
        [.op
           "[A]_"
           [.name "MapNext", .name "vars"]]],
   .bind
     (.all)
     "p"
     (.name "MapAll")
     (.op
       "WF_"
       [.name "vars",
        .op "Finish" [.name "p"]])]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 24) rfl)
    (by decide +kernel)

/-- Map == MapSpec => \A p \in MapAll : p \notin done ~> p \in done -/
theorem «lookup_Map» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Map" = some (.exp (M.den (S M c) (.op
  "=>"
  [.name "MapSpec",
   .bind
     (.all)
     "p"
     (.name "MapAll")
     (.op
       "~>"
       [.op
          "\\notin"
          [.name "p", .name "done"],
        .op
          "\\in"
          [.name "p", .name "done"]])]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 25) rfl)
    (by decide +kernel)


/-- A name neither the module defines, nor a constant, nor the prelude:
a variable, or an operator TLAPS has. -/
theorem S_none {U : Type} (M : Model U) (c : Consts U) (x : _root_.String)
    (h : (D.map (·.1) ++ (cnames ++ onames) ++ prelude.map (·.1)).contains x = false) : (S M c).lookup x = none :=
  constsScope_none h

/-- `e` holds of every two states, in the module's definitions. -/
def Valid {U : Type} (M : Model U) (c : Consts U) (e : Expr) : Prop :=
  ∀ s t, M.holds (M.den (S M c) e { cur := s, nxt := t })

/-- The assumptions hold. -/
def Assumed {U : Type} (M : Model U) (c : Consts U) : Prop :=
  True

/-- INV1: `Init /\ [][Next]_v => []P` of an invariant `Inv` of `Init`
and of `[Next]_v` that gives `P`, `Inv` a state predicate. -/
theorem inv1 {U : Type} (M : Model U) (c : Consts U) {i n v p : Expr} (Inv : Expr)
    (hI : stateOkR? D.reverse Inv = true) (h1 : Valid M c (.op "=>" [i, Inv]))
    (h2 : Valid M c (.op "=>" [.op "/\\" [Inv, .op "[A]_" [n, v]], .op "'" [Inv]]))
    (h3 : Valid M c (.op "=>" [Inv, p])) :
    ∀ b, M.holds (M.den (S M c) i (stepAt b 0)) → (∀ k, M.holds (M.den (S M c) (.op "[A]_" [n, v]) (stepAt b k))) →
      ∀ k, M.holds (M.den (S M c) p (stepAt b k)) := by
  intro b h0 hb k
  have hv : ∀ e, Valid M c e → ∀ s t, M.holds (M.den (S M c) e { cur := s, nxt := t }) :=
    fun e hv => hv
  have hs : ∀ o ∈ ["=>", "/\\", "'", "[A]_"], (D.map (·.1) ++ (cnames ++ onames) ++ prelude.map (·.1)).contains o = false := by
    decide +kernel
  exact inv_rule_den (fun o ho => S_none M c o (hs o ho)) (by unfold S; exact statePred_of_scope (constsScope_state _ _ _) hI)
    (hv _ h1) (hv _ h2) (hv _ h3) b h0 hb k

/-- Refinement: `Init /\\ [][N]_v => AInit /\\ [][AN]_w` of an
invariant `Inv` under which `[N]_v`'s steps are `[AN]_w`'s. -/
theorem refine {U : Type} (M : Model U) (c : Consts U) {i n v ai an w : Expr} (Inv : Expr)
    (hI : stateOkR? D.reverse Inv = true) (h1 : Valid M c (.op "=>" [i, ai])) (h2 : Valid M c (.op "=>" [i, Inv]))
    (h3 : Valid M c (.op "=>" [.op "/\\" [Inv, .op "[A]_" [n, v]], .op "'" [Inv]]))
    (h4 : Valid M c (.op "=>" [.op "/\\" [Inv, .op "[A]_" [n, v]], .op "[A]_" [an, w]])) :
    ∀ b, M.holds (M.den (S M c) i (stepAt b 0)) → (∀ k, M.holds (M.den (S M c) (.op "[A]_" [n, v]) (stepAt b k))) →
      M.holds (M.den (S M c) ai (stepAt b 0)) ∧ ∀ k, M.holds (M.den (S M c) (.op "[A]_" [an, w]) (stepAt b k)) := by
  intro b h0 hb
  have hv : ∀ e, Valid M c e → ∀ s t, M.holds (M.den (S M c) e { cur := s, nxt := t }) :=
    fun e hv => hv
  have hs : ∀ o ∈ ["=>", "/\\", "'", "[A]_"], (D.map (·.1) ++ (cnames ++ onames) ++ prelude.map (·.1)).contains o = false := by
    decide +kernel
  exact refine_den (fun o ho => S_none M c o (hs o ho)) (by unfold S; exact statePred_of_scope (constsScope_state _ _ _) hI)
    (hv _ h1) (hv _ h2) (hv _ h3) (hv _ h4) b h0 hb

/-- The progress rule of `<<A>>_v` taken where `P` holds from some state on,
`P` and `Q` state predicates. -/
theorem progress {U : Type} (M : Model U) (c : Consts U) {n v a p q : Expr}
    (hP : stateOkR? D.reverse p = true) (hQ : stateOkR? D.reverse q = true)
    (h1 : Valid M c (.op "=>" [.op "/\\" [p, .op "[A]_" [n, v]], .op "\\/" [.op "'" [p], .op "'" [q]]]))
    (h2 : Valid M c (.op "=>" [.op "/\\" [p, .op "<<A>>_" [.op "/\\" [n, a], v]], .op "'" [q]]))
    (b : _root_.Nat → _root_.String → U) (hb : ∀ k, M.holds (M.den (S M c) (.op "[A]_" [n, v]) (stepAt b k)))
    (hfair : ∀ i, (∀ j, i ≤ j → M.holds (M.den (S M c) p (stepAt b j))) →
      ∃ j, i ≤ j ∧ M.holds (M.prim "<<A>>_" [M.den (S M c) a, M.den (S M c) v] (stepAt b j))) :
    M.LeadsTo (M.den (S M c) p) (M.den (S M c) q) b := by
  have hs : ∀ o ∈ ["=>", "/\\", "\\/", "'", "[A]_", "<<A>>_"],
      (D.map (·.1) ++ (cnames ++ onames) ++ prelude.map (·.1)).contains o = false := by
    decide +kernel
  exact progress_den (fun o ho => S_none M c o (hs o ho)) (by unfold S; exact statePred_of_scope (constsScope_state _ _ _) hP)
    (by unfold S; exact statePred_of_scope (constsScope_state _ _ _) hQ) h1 h2 b hb hfair

/-- `ENABLED <<A>>_v` of the module's definitions: the prelude's. -/
theorem den_enabled {U : Type} (M : Model U) (c : Consts U) (a v : Expr) :
    M.den (S M c) (.op "ENABLED" [.op "<<A>>_" [a, v]]) =
      M.prim "ENABLED" [M.prim "<<A>>_" [M.den (S M c) a, M.den (S M c) v]] := by
  rw [den_prim1 (S_none M c _ (by decide +kernel)), den_prim2 (S_none M c _ (by decide +kernel))]

/-- WF1: `[][N]_v /\\ WF_v(A) => (P ~> Q)` of its three premises. -/
theorem wf1 {U : Type} (M : Model U) (c : Consts U) {n v a p q : Expr}
    (hP : stateOkR? D.reverse p = true) (hQ : stateOkR? D.reverse q = true)
    (h1 : Valid M c (.op "=>" [.op "/\\" [p, .op "[A]_" [n, v]], .op "\\/" [.op "'" [p], .op "'" [q]]]))
    (h2 : Valid M c (.op "=>" [.op "/\\" [p, .op "<<A>>_" [.op "/\\" [n, a], v]], .op "'" [q]]))
    (h3 : Valid M c (.op "=>" [p, .op "ENABLED" [.op "<<A>>_" [a, v]]]))
    (b : _root_.Nat → _root_.String → U) (hb : ∀ k, M.holds (M.den (S M c) (.op "[A]_" [n, v]) (stepAt b k)))
    (hwf : M.WF (M.den (S M c) a) (M.den (S M c) v) b) :
    ∀ k, M.holds (M.den (S M c) p (stepAt b k)) → ∃ j, k ≤ j ∧ M.holds (M.den (S M c) q (stepAt b j)) :=
  progress M c hP hQ h1 h2 b hb (fair_wf (fun s t hp => by
    rw [← den_enabled]
    have h3 := h3 s t
    rw [den_prim2 (S_none M c "=>" (by decide +kernel))] at h3
    exact holds_imp.1 h3 hp) hwf)

/-- SF1, of `P => ENABLED <<A>>_v`. -/
theorem sf1 {U : Type} (M : Model U) (c : Consts U) {n v a p q : Expr}
    (hP : stateOkR? D.reverse p = true) (hQ : stateOkR? D.reverse q = true)
    (h1 : Valid M c (.op "=>" [.op "/\\" [p, .op "[A]_" [n, v]], .op "\\/" [.op "'" [p], .op "'" [q]]]))
    (h2 : Valid M c (.op "=>" [.op "/\\" [p, .op "<<A>>_" [.op "/\\" [n, a], v]], .op "'" [q]]))
    (h3 : Valid M c (.op "=>" [p, .op "ENABLED" [.op "<<A>>_" [a, v]]]))
    (b : _root_.Nat → _root_.String → U) (hb : ∀ k, M.holds (M.den (S M c) (.op "[A]_" [n, v]) (stepAt b k)))
    (hsf : M.SF (M.den (S M c) a) (M.den (S M c) v) b) :
    ∀ k, M.holds (M.den (S M c) p (stepAt b k)) → ∃ j, k ≤ j ∧ M.holds (M.den (S M c) q (stepAt b j)) :=
  wf1 M c hP hQ h1 h2 h3 b hb (sf_wf hsf)

/-- SF1: `[][N]_v /\\ SF_v(A) => (P ~> Q)`, its third premise
`P ~> ENABLED <<A>>_v`. -/
theorem sf1lt {U : Type} (M : Model U) (c : Consts U) {n v a p q : Expr}
    (hP : stateOkR? D.reverse p = true) (hQ : stateOkR? D.reverse q = true)
    (h1 : Valid M c (.op "=>" [.op "/\\" [p, .op "[A]_" [n, v]], .op "\\/" [.op "'" [p], .op "'" [q]]]))
    (h2 : Valid M c (.op "=>" [.op "/\\" [p, .op "<<A>>_" [.op "/\\" [n, a], v]], .op "'" [q]]))
    (b : _root_.Nat → _root_.String → U) (hb : ∀ k, M.holds (M.den (S M c) (.op "[A]_" [n, v]) (stepAt b k)))
    (hsf : M.SF (M.den (S M c) a) (M.den (S M c) v) b)
    (h3 : ∀ k, M.holds (M.den (S M c) p (stepAt b k)) →
      ∃ j, k ≤ j ∧ M.holds (M.den (S M c) (.op "ENABLED" [.op "<<A>>_" [a, v]]) (stepAt b j))) :
    ∀ k, M.holds (M.den (S M c) p (stepAt b k)) → ∃ j, k ≤ j ∧ M.holds (M.den (S M c) q (stepAt b j)) :=
  progress M c hP hQ h1 h2 b hb (fair_sf (by rw [← den_enabled]; exact h3) hsf)

/-- WF1 of each `x \in s`: its premises of each, and a fairness condition of each. -/
theorem wf1a {U : Type} (M : Model U) (c : Consts U) {x : _root_.String} {s n v a p q : Expr}
    (hP : stateOkR? D.reverse p = true) (hQ : stateOkR? D.reverse q = true)
    (hx : x ∉ ["=>", "/\\", "\\/", "'", "[A]_", "<<A>>_", "ENABLED"])
    (hNv : x ∉ allNames (.op "[A]_" [n, v]))
    (h1 : Valid M c (.bind .all x s (.op "=>" [.op "/\\" [p, .op "[A]_" [n, v]], .op "\\/" [.op "'" [p], .op "'" [q]]])))
    (h2 : Valid M c (.bind .all x s (.op "=>" [.op "/\\" [p, .op "<<A>>_" [.op "/\\" [n, a], v]], .op "'" [q]])))
    (h3 : Valid M c (.bind .all x s (.op "=>" [p, .op "ENABLED" [.op "<<A>>_" [a, v]]])))
    (b : _root_.Nat → _root_.String → U) (hb : ∀ k, M.holds (M.den (S M c) (.op "[A]_" [n, v]) (stepAt b k)))
    (hwf : ∀ u, (∀ m, M.holds (M.mem u (M.den (S M c) s m))) →
      M.WF (M.den ((x, .exp fun _ => u) :: S M c) a) (M.den ((x, .exp fun _ => u) :: S M c) v) b) :
    ∀ u, (∀ m, M.holds (M.mem u (M.den (S M c) s m))) →
      M.LeadsTo (M.den ((x, .exp fun _ => u) :: S M c) p) (M.den ((x, .exp fun _ => u) :: S M c) q) b := by
  have hs : ∀ o ∈ ["=>", "/\\", "\\/", "'", "[A]_", "<<A>>_", "ENABLED"],
      (D.map (·.1) ++ (cnames ++ onames) ++ prelude.map (·.1)).contains o = false := by
    decide +kernel
  exact wf1_all (fun o ho => S_none M c o (hs o ho)) hx
    (fun u => by unfold S; exact statePred_cons_of_scope (constsScope_state _ _ _) hP x u)
    (fun u => by unfold S; exact statePred_cons_of_scope (constsScope_state _ _ _) hQ x u) hNv h1 h2 h3 b hb hwf

/-- SF1 of each `x \in s`. -/
theorem sf1a {U : Type} (M : Model U) (c : Consts U) {x : _root_.String} {s n v a p q : Expr}
    (hP : stateOkR? D.reverse p = true) (hQ : stateOkR? D.reverse q = true)
    (hx : x ∉ ["=>", "/\\", "\\/", "'", "[A]_", "<<A>>_", "ENABLED"])
    (hNv : x ∉ allNames (.op "[A]_" [n, v]))
    (h1 : Valid M c (.bind .all x s (.op "=>" [.op "/\\" [p, .op "[A]_" [n, v]], .op "\\/" [.op "'" [p], .op "'" [q]]])))
    (h2 : Valid M c (.bind .all x s (.op "=>" [.op "/\\" [p, .op "<<A>>_" [.op "/\\" [n, a], v]], .op "'" [q]])))
    (h3 : Valid M c (.bind .all x s (.op "=>" [p, .op "ENABLED" [.op "<<A>>_" [a, v]]])))
    (b : _root_.Nat → _root_.String → U) (hb : ∀ k, M.holds (M.den (S M c) (.op "[A]_" [n, v]) (stepAt b k)))
    (hsf : ∀ u, (∀ m, M.holds (M.mem u (M.den (S M c) s m))) →
      M.SF (M.den ((x, .exp fun _ => u) :: S M c) a) (M.den ((x, .exp fun _ => u) :: S M c) v) b) :
    ∀ u, (∀ m, M.holds (M.mem u (M.den (S M c) s m))) →
      M.LeadsTo (M.den ((x, .exp fun _ => u) :: S M c) p) (M.den ((x, .exp fun _ => u) :: S M c) q) b :=
  wf1a M c hP hQ hx hNv h1 h2 h3 b hb fun u hu => sf_wf (hsf u hu)

/-- `a => a`, of a context `hs`. -/
theorem self_imp {U : Type} (M : Model U) (c : Consts U) (hs : List Hyp) (a : Expr)
    (hx : (hs.all fun | .new x _ => x != "=>" | .fact _ => true) = true) : Valid M c (closeE hs (.op "=>" [a, a])) :=
  fun _ _ => closeE_imp_self (S_none M c "=>" (by decide +kernel)) (fun x s hm => by
    have := List.all_eq_true.1 hx _ hm; simpa using this) _

/-- `PICK xs : p`, of a context `hs`. -/
theorem pick {U : Type} (M : Model U) (c : Consts U) (hs : List Hyp) (xs : List (_root_.String × Expr)) (p g : Expr)
    (hx : (hs.all fun | .new x _ => x != "=>" | .fact _ => true) = true)
    (hxs : (xs.all fun q => q.1 != "=>" && !(allNames g).contains q.1) = true)
    (h1 : Valid M c (closeE hs (xs.foldr (fun q e => .bind .ex q.1 q.2 e) p)))
    (h2 : Valid M c (closeE hs (xs.foldr (fun q e => .bind .all q.1 q.2 e) (.op "=>" [p, g])))) :
    Valid M c (closeE hs g) :=
  fun s' t => closeE_pick (S_none M c "=>" (by decide +kernel)) (fun x s hm => by
    have := List.all_eq_true.1 hx _ hm; simpa using this) (fun q hq => by
    simpa using List.all_eq_true.1 hxs q hq) _ (h1 s' t) (h2 s' t)

/-- Modus ponens, of a context `hs`. -/
theorem mp {U : Type} (M : Model U) (c : Consts U) (hs : List Hyp) (a g : Expr)
    (hx : (hs.all fun | .new x _ => x != "=>" | .fact _ => true) = true)
    (h1 : Valid M c (closeE hs (.op "=>" [a, g]))) (h2 : Valid M c (closeE hs a)) : Valid M c (closeE hs g) :=
  fun s t => closeE_mp (S_none M c "=>" (by decide +kernel)) (fun x s hm => by
    have := List.all_eq_true.1 hx _ hm; simpa using this) _ (h1 s t) (h2 s t)

/-- `P => Q` gives `P ~> Q`. -/
theorem imp_lt {U : Type} (M : Model U) (c : Consts U) {p q : Expr}
    (h : Valid M c (.op "=>" [p, q])) (b : _root_.Nat → _root_.String → U) :
    ∀ k, M.holds (M.den (S M c) p (stepAt b k)) → ∃ j, k ≤ j ∧ M.holds (M.den (S M c) q (stepAt b j)) :=
  fun k hk => ⟨k, Nat.le_refl _, by
    have h := h (b k) (b (k + 1))
    rw [den_prim2 (S_none M c "=>" (by decide +kernel))] at h
    exact holds_imp.1 h hk⟩

/-- `P \\/ Q` of the module's definitions: the prelude's. -/
theorem or_lt {U : Type} (M : Model U) (c : Consts U) {p q : Expr}
    (hs : (D.map (·.1) ++ (cnames ++ onames) ++ prelude.map (·.1)).contains "\\/" = false) (b : _root_.Nat → _root_.String → U) (k : _root_.Nat)
    (h : M.holds (M.den (S M c) (.op "\\/" [p, q]) (stepAt b k))) :
    M.holds (M.den (S M c) p (stepAt b k)) ∨ M.holds (M.den (S M c) q (stepAt b k)) := by
  rw [den_prim2 (S_none M c _ hs)] at h
  exact holds_disj.1 h

theorem const_Procs {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Procs" = some (.exp fun _ => c.val "Procs") :=
  constsScope_const (by decide +kernel) (by decide +kernel)

/-- <<>> -/
theorem none_1 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "<<>>" = none := S_none M c _ (by decide +kernel)

/-- done -/
theorem none_2 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "done" = none := S_none M c _ (by decide +kernel)

/-- = -/
theorem none_3 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "=" = none := S_none M c _ (by decide +kernel)

/-- {} -/
theorem none_4 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "{}" = none := S_none M c _ (by decide +kernel)

/-- /\ -/
theorem none_5 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "/\\" = none := S_none M c _ (by decide +kernel)

/-- \notin -/
theorem none_6 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "\\notin" = none := S_none M c _ (by decide +kernel)

/-- ' -/
theorem none_7 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "'" = none := S_none M c _ (by decide +kernel)

/-- \cup -/
theorem none_8 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "\\cup" = none := S_none M c _ (by decide +kernel)

/-- [] -/
theorem none_9 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "[]" = none := S_none M c _ (by decide +kernel)

/-- [A]_ -/
theorem none_10 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "[A]_" = none := S_none M c _ (by decide +kernel)

/-- WF_ -/
theorem none_11 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "WF_" = none := S_none M c _ (by decide +kernel)

/-- => -/
theorem none_12 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "=>" = none := S_none M c _ (by decide +kernel)

/-- ~> -/
theorem none_13 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "~>" = none := S_none M c _ (by decide +kernel)

/-- \in -/
theorem none_14 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "\\in" = none := S_none M c _ (by decide +kernel)

/-- \X -/
theorem none_15 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "\\X" = none := S_none M c _ (by decide +kernel)

/-- SUBSET -/
theorem none_16 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "SUBSET" = none := S_none M c _ (by decide +kernel)

/-- # -/
theorem none_17 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "#" = none := S_none M c _ (by decide +kernel)

/-- \/ -/
theorem none_18 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "\\/" = none := S_none M c _ (by decide +kernel)

/-- <<A>>_ -/
theorem none_19 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "<<A>>_" = none := S_none M c _ (by decide +kernel)

/-- ENABLED -/
theorem none_20 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "ENABLED" = none := S_none M c _ (by decide +kernel)

/-- <1>1. ASSUME ... PROVE p \notin done /\ [CupNext]_vars => (p \notin done)' \/ (p \in done)' -/
def claim_Cup_11 : Expr :=
  .bind
  (.all)
  "p"
  (.name "CupAll")
  (.op
    "=>"
    [.op
       "/\\"
       [.op
          "\\notin"
          [.name "p", .name "done"],
        .op
          "[A]_"
          [.name "CupNext", .name "vars"]],
     .op
       "\\/"
       [.op
          "'"
          [.op
             "\\notin"
             [.name "p", .name "done"]],
        .op
          "'"
          [.op
             "\\in"
             [.name "p", .name "done"]]]])

/-- <1>2. ASSUME ... PROVE p \notin done /\ <<CupNext /\ Finish(p)>>_vars => (p \in done)' -/
def claim_Cup_12 : Expr :=
  .bind
  (.all)
  "p"
  (.name "CupAll")
  (.op
    "=>"
    [.op
       "/\\"
       [.op
          "\\notin"
          [.name "p", .name "done"],
        .op
          "<<A>>_"
          [.op
             "/\\"
             [.name "CupNext",
              .op "Finish" [.name "p"]],
           .name "vars"]],
     .op
       "'"
       [.op
          "\\in"
          [.name "p", .name "done"]]])

/-- <1>3. ASSUME ... PROVE p \notin done => ENABLED <<Finish(p)>>_vars -/
def claim_Cup_13 : Expr :=
  .bind
  (.all)
  "p"
  (.name "CupAll")
  (.op
    "=>"
    [.op "\\notin" [.name "p", .name "done"],
     .op
       "ENABLED"
       [.op
          "<<A>>_"
          [.op "Finish" [.name "p"],
           .name "vars"]]])

/-- <1> QED of THEOREM CupSpec => \A p \in CupAll : p \notin done ~> p \in done -/
def claim_Cup_qed : Expr :=
  .op
  "=>"
  [.name "CupSpec",
   .bind
     (.all)
     "p"
     (.name "CupAll")
     (.op
       "~>"
       [.op
          "\\notin"
          [.name "p", .name "done"],
        .op
          "\\in"
          [.name "p", .name "done"]])]

/-- <1>1. ASSUME ... PROVE p \notin done /\ [CrossNext]_vars => (p \notin done)' \/ (p \in done)' -/
def claim_Cross_11 : Expr :=
  .bind
  (.all)
  "p"
  (.name "CrossAll")
  (.op
    "=>"
    [.op
       "/\\"
       [.op
          "\\notin"
          [.name "p", .name "done"],
        .op
          "[A]_"
          [.name "CrossNext", .name "vars"]],
     .op
       "\\/"
       [.op
          "'"
          [.op
             "\\notin"
             [.name "p", .name "done"]],
        .op
          "'"
          [.op
             "\\in"
             [.name "p", .name "done"]]]])

/-- <1>2. ASSUME ... PROVE p \notin done /\ <<CrossNext /\ Finish(p)>>_vars => (p \in done)' -/
def claim_Cross_12 : Expr :=
  .bind
  (.all)
  "p"
  (.name "CrossAll")
  (.op
    "=>"
    [.op
       "/\\"
       [.op
          "\\notin"
          [.name "p", .name "done"],
        .op
          "<<A>>_"
          [.op
             "/\\"
             [.name "CrossNext",
              .op "Finish" [.name "p"]],
           .name "vars"]],
     .op
       "'"
       [.op
          "\\in"
          [.name "p", .name "done"]]])

/-- <1>3. ASSUME ... PROVE p \notin done => ENABLED <<Finish(p)>>_vars -/
def claim_Cross_13 : Expr :=
  .bind
  (.all)
  "p"
  (.name "CrossAll")
  (.op
    "=>"
    [.op "\\notin" [.name "p", .name "done"],
     .op
       "ENABLED"
       [.op
          "<<A>>_"
          [.op "Finish" [.name "p"],
           .name "vars"]]])

/-- <1> QED of THEOREM CrossSpec => \A p \in CrossAll : p \notin done ~> p \in done -/
def claim_Cross_qed : Expr :=
  .op
  "=>"
  [.name "CrossSpec",
   .bind
     (.all)
     "p"
     (.name "CrossAll")
     (.op
       "~>"
       [.op
          "\\notin"
          [.name "p", .name "done"],
        .op
          "\\in"
          [.name "p", .name "done"]])]

/-- <1>1. ASSUME ... PROVE p \notin done /\ [SubNext]_vars => (p \notin done)' \/ (p \in done)' -/
def claim_Sub_11 : Expr :=
  .bind
  (.all)
  "p"
  (.name "SubAll")
  (.op
    "=>"
    [.op
       "/\\"
       [.op
          "\\notin"
          [.name "p", .name "done"],
        .op
          "[A]_"
          [.name "SubNext", .name "vars"]],
     .op
       "\\/"
       [.op
          "'"
          [.op
             "\\notin"
             [.name "p", .name "done"]],
        .op
          "'"
          [.op
             "\\in"
             [.name "p", .name "done"]]]])

/-- <1>2. ASSUME ... PROVE p \notin done /\ <<SubNext /\ Finish(p)>>_vars => (p \in done)' -/
def claim_Sub_12 : Expr :=
  .bind
  (.all)
  "p"
  (.name "SubAll")
  (.op
    "=>"
    [.op
       "/\\"
       [.op
          "\\notin"
          [.name "p", .name "done"],
        .op
          "<<A>>_"
          [.op
             "/\\"
             [.name "SubNext",
              .op "Finish" [.name "p"]],
           .name "vars"]],
     .op
       "'"
       [.op
          "\\in"
          [.name "p", .name "done"]]])

/-- <1>3. ASSUME ... PROVE p \notin done => ENABLED <<Finish(p)>>_vars -/
def claim_Sub_13 : Expr :=
  .bind
  (.all)
  "p"
  (.name "SubAll")
  (.op
    "=>"
    [.op "\\notin" [.name "p", .name "done"],
     .op
       "ENABLED"
       [.op
          "<<A>>_"
          [.op "Finish" [.name "p"],
           .name "vars"]]])

/-- <1> QED of THEOREM SubSpec => \A p \in SubAll : p \notin done ~> p \in done -/
def claim_Sub_qed : Expr :=
  .op
  "=>"
  [.name "SubSpec",
   .bind
     (.all)
     "p"
     (.name "SubAll")
     (.op
       "~>"
       [.op
          "\\notin"
          [.name "p", .name "done"],
        .op
          "\\in"
          [.name "p", .name "done"]])]

/-- <1>1. ASSUME ... PROVE p \notin done /\ [FiltNext]_vars => (p \notin done)' \/ (p \in done)' -/
def claim_Filt_11 : Expr :=
  .bind
  (.all)
  "p"
  (.name "FiltAll")
  (.op
    "=>"
    [.op
       "/\\"
       [.op
          "\\notin"
          [.name "p", .name "done"],
        .op
          "[A]_"
          [.name "FiltNext", .name "vars"]],
     .op
       "\\/"
       [.op
          "'"
          [.op
             "\\notin"
             [.name "p", .name "done"]],
        .op
          "'"
          [.op
             "\\in"
             [.name "p", .name "done"]]]])

/-- <1>2. ASSUME ... PROVE p \notin done /\ <<FiltNext /\ Finish(p)>>_vars => (p \in done)' -/
def claim_Filt_12 : Expr :=
  .bind
  (.all)
  "p"
  (.name "FiltAll")
  (.op
    "=>"
    [.op
       "/\\"
       [.op
          "\\notin"
          [.name "p", .name "done"],
        .op
          "<<A>>_"
          [.op
             "/\\"
             [.name "FiltNext",
              .op "Finish" [.name "p"]],
           .name "vars"]],
     .op
       "'"
       [.op
          "\\in"
          [.name "p", .name "done"]]])

/-- <1>3. ASSUME ... PROVE p \notin done => ENABLED <<Finish(p)>>_vars -/
def claim_Filt_13 : Expr :=
  .bind
  (.all)
  "p"
  (.name "FiltAll")
  (.op
    "=>"
    [.op "\\notin" [.name "p", .name "done"],
     .op
       "ENABLED"
       [.op
          "<<A>>_"
          [.op "Finish" [.name "p"],
           .name "vars"]]])

/-- <1> QED of THEOREM FiltSpec => \A p \in FiltAll : p \notin done ~> p \in done -/
def claim_Filt_qed : Expr :=
  .op
  "=>"
  [.name "FiltSpec",
   .bind
     (.all)
     "p"
     (.name "FiltAll")
     (.op
       "~>"
       [.op
          "\\notin"
          [.name "p", .name "done"],
        .op
          "\\in"
          [.name "p", .name "done"]])]

/-- <1>1. ASSUME ... PROVE p \notin done /\ [MapNext]_vars => (p \notin done)' \/ (p \in done)' -/
def claim_Map_11 : Expr :=
  .bind
  (.all)
  "p"
  (.name "MapAll")
  (.op
    "=>"
    [.op
       "/\\"
       [.op
          "\\notin"
          [.name "p", .name "done"],
        .op
          "[A]_"
          [.name "MapNext", .name "vars"]],
     .op
       "\\/"
       [.op
          "'"
          [.op
             "\\notin"
             [.name "p", .name "done"]],
        .op
          "'"
          [.op
             "\\in"
             [.name "p", .name "done"]]]])

/-- <1>2. ASSUME ... PROVE p \notin done /\ <<MapNext /\ Finish(p)>>_vars => (p \in done)' -/
def claim_Map_12 : Expr :=
  .bind
  (.all)
  "p"
  (.name "MapAll")
  (.op
    "=>"
    [.op
       "/\\"
       [.op
          "\\notin"
          [.name "p", .name "done"],
        .op
          "<<A>>_"
          [.op
             "/\\"
             [.name "MapNext",
              .op "Finish" [.name "p"]],
           .name "vars"]],
     .op
       "'"
       [.op
          "\\in"
          [.name "p", .name "done"]]])

/-- <1>3. ASSUME ... PROVE p \notin done => ENABLED <<Finish(p)>>_vars -/
def claim_Map_13 : Expr :=
  .bind
  (.all)
  "p"
  (.name "MapAll")
  (.op
    "=>"
    [.op "\\notin" [.name "p", .name "done"],
     .op
       "ENABLED"
       [.op
          "<<A>>_"
          [.op "Finish" [.name "p"],
           .name "vars"]]])

/-- <1> QED of THEOREM MapSpec => \A p \in MapAll : p \notin done ~> p \in done -/
def claim_Map_qed : Expr :=
  .op
  "=>"
  [.name "MapSpec",
   .bind
     (.all)
     "p"
     (.name "MapAll")
     (.op
       "~>"
       [.op
          "\\notin"
          [.name "p", .name "done"],
        .op
          "\\in"
          [.name "p", .name "done"]])]

/-- Unfolds the claims, TLAPS's operators, and the definitions whose
`lookup_X` it is given: the others stay as they are, as `DEF` has it. -/
syntax "unfold_defs" " [" Lean.Parser.Tactic.simpLemma,* "]" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| unfold_defs [$ls,*] $[$loc]?) =>
    `(tactic| simp (config := { decide := true }) only [↓ Model.den_record, ↓ Model.den_recordSet, Valid, Model.den, Model.denList, Model.denArgs, List.lookup, List.map, String.reduceBEq, ite_true, ite_false, prim_other, actOps, free_var, free_Nat, free_Int, free_BOOLEAN, free_STRING, prim_prime, prim_unchanged, prim_box, prim_angle, prim_enabled, prime_step, Model.bindParams, List.zip, List.zipWith_cons_cons, List.zipWith_nil_left, List.zipWith_nil_right, List.length_cons, List.length_nil, List.replicate_zero, List.cons_append, List.nil_append, List.append_nil, List.map_cons, List.map_nil, Nat.reduceAdd, Nat.reduceSub, Model.Arg.toExp, Model.denUpdates, List.foldl_cons, List.foldl_nil, claim_Cup_11, claim_Cup_12, claim_Cup_13, claim_Cup_qed, claim_Cross_11, claim_Cross_12, claim_Cross_13, claim_Cross_qed, claim_Sub_11, claim_Sub_12, claim_Sub_13, claim_Sub_qed, claim_Filt_11, claim_Filt_12, claim_Filt_13, claim_Filt_qed, claim_Map_11, claim_Map_12, claim_Map_13, claim_Map_qed, const_Procs, none_1, none_2, none_3, none_4, none_5, none_6, none_7, none_8, none_9, none_10, none_11, none_12, none_13, none_14, none_15, none_16, none_17, none_18, none_19, none_20, tla_enum, tla_tuple, tla_product, tla_if, tla_not, tla_conj, tla_disj, tla_imp, tla_iff, tla_eq, tla_neq, tla_mem, tla_notin, tla_subseteq, tla_subset, tla_supseteq, tla_supset, tla_cup, tla_cap, tla_setminus, tla_SUBSET, tla_UNION, tla_DOMAIN, tla_app, tla_funcSet, tla_oneArg, tla_extend, tla_Seq, tla_Len, tla_add, tla_sub, tla_mul, tla_div, tla_mod, tla_neg, tla_le, tla_ge, tla_lt, tla_gt, tla_intvl, $ls,*] $[$loc]?)

/-- A step's goal, and the steps it cites, unfolded (of the definitions
given) and closed by `grind`. -/
syntax "tla" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| tla [$ls,*]) => `(tactic| (unfold_defs [$ls,*] at *; tla_close h))

/-- CupAll, of constant level: one value, opaque where no `DEF` names it. -/
noncomputable def «value_CupAll» {U : Type} (M : Model U) (c : Consts U) : U :=
  M.den (S M c) (.op
  "\\cup"
  [.name "Procs", .op "{}" [.int 0]]) ⟨fun _ => M.default, fun _ => M.default, false⟩

theorem «constant_CupAll» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "CupAll" = some (.exp fun _ => «value_CupAll» M c) := by
  first
    | (rw [«lookup_CupAll»]
       refine Spec.Meaning.exp_const (fun m m' => ?_) _
       unfold_defs []
       done)
    | sorry

/-- CrossAll, of constant level: one value, opaque where no `DEF` names it. -/
noncomputable def «value_CrossAll» {U : Type} (M : Model U) (c : Consts U) : U :=
  M.den (S M c) (.op "\\X" [.name "Procs", .name "Procs"]) ⟨fun _ => M.default, fun _ => M.default, false⟩

theorem «constant_CrossAll» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "CrossAll" = some (.exp fun _ => «value_CrossAll» M c) := by
  first
    | (rw [«lookup_CrossAll»]
       refine Spec.Meaning.exp_const (fun m m' => ?_) _
       unfold_defs []
       done)
    | sorry

/-- SubAll, of constant level: one value, opaque where no `DEF` names it. -/
noncomputable def «value_SubAll» {U : Type} (M : Model U) (c : Consts U) : U :=
  M.den (S M c) (.op "SUBSET" [.name "Procs"]) ⟨fun _ => M.default, fun _ => M.default, false⟩

theorem «constant_SubAll» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "SubAll" = some (.exp fun _ => «value_SubAll» M c) := by
  first
    | (rw [«lookup_SubAll»]
       refine Spec.Meaning.exp_const (fun m m' => ?_) _
       unfold_defs []
       done)
    | sorry

/-- FiltAll, of constant level: one value, opaque where no `DEF` names it. -/
noncomputable def «value_FiltAll» {U : Type} (M : Model U) (c : Consts U) : U :=
  M.den (S M c) (.bind
  (.filter)
  "q"
  (.name "Procs")
  (.op "#" [.name "q", .int 0])) ⟨fun _ => M.default, fun _ => M.default, false⟩

theorem «constant_FiltAll» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "FiltAll" = some (.exp fun _ => «value_FiltAll» M c) := by
  first
    | (rw [«lookup_FiltAll»]
       refine Spec.Meaning.exp_const (fun m m' => ?_) _
       unfold_defs []
       done)
    | sorry

/-- MapAll, of constant level: one value, opaque where no `DEF` names it. -/
noncomputable def «value_MapAll» {U : Type} (M : Model U) (c : Consts U) : U :=
  M.den (S M c) (.bind
  (.map)
  "q"
  (.name "Procs")
  (.op "<<>>" [.name "q"])) ⟨fun _ => M.default, fun _ => M.default, false⟩

theorem «constant_MapAll» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "MapAll" = some (.exp fun _ => «value_MapAll» M c) := by
  first
    | (rw [«lookup_MapAll»]
       refine Spec.Meaning.exp_const (fun m m' => ?_) _
       unfold_defs []
       done)
    | sorry

set_option maxHeartbeats 4000000 in
theorem Cup_11 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Cup_11 { cur := s, nxt := t }) := by
  first | tla [«lookup_vars», «lookup_Finish», «lookup_CupNext»] | (sorry_free «constant_CupAll»; tla_bounded 400000 (first | tla [«lookup_vars», «lookup_Finish», «lookup_CupNext», «constant_CupAll»])) | sorry

set_option maxHeartbeats 4000000 in
theorem Cup_12 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Cup_12 { cur := s, nxt := t }) := by
  first | tla [«lookup_vars», «lookup_Finish»] | (sorry_free «constant_CupAll»; tla_bounded 400000 (first | tla [«lookup_vars», «lookup_Finish», «constant_CupAll»])) | sorry

set_option maxHeartbeats 4000000 in
theorem Cup_13 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Cup_13 { cur := s, nxt := t }) := by
  first | tla [«lookup_vars», «lookup_Finish»] | (sorry_free «constant_CupAll»; tla_bounded 400000 (first | tla [«lookup_vars», «lookup_Finish», «constant_CupAll»])) | sorry

theorem Cup_qed {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_Cup_11 : ∀ s t, M.holds (M.den (S M c) claim_Cup_11 { cur := s, nxt := t }))
    (h_Cup_12 : ∀ s t, M.holds (M.den (S M c) claim_Cup_12 { cur := s, nxt := t }))
    (h_Cup_13 : ∀ s t, M.holds (M.den (S M c) claim_Cup_13 { cur := s, nxt := t })) :
    ∀ b, M.holds (M.den (S M c) (.name "Init") (stepAt b 0)) →
      (∀ k, M.holds (M.den (S M c) (.op "[A]_" [.name "CupNext", .name "vars"]) (stepAt b k))) →
      (∀ u, (∀ m, M.holds (M.mem u (M.den (S M c) (.name "CupAll") m))) → M.WF (M.den (("p", .exp fun _ => u) :: S M c) (.op "Finish" [.name "p"])) (M.den (("p", .exp fun _ => u) :: S M c) (.name "vars")) b) →
      ∀ u, (∀ m, M.holds (M.mem u (M.den (S M c) (.name "CupAll") m))) → ∀ k, M.holds (M.den (("p", .exp fun _ => u) :: S M c) (.op "\\notin" [.name "p", .name "done"]) (stepAt b k)) → ∃ j, k ≤ j ∧ M.holds (M.den (("p", .exp fun _ => u) :: S M c) (.op "\\in" [.name "p", .name "done"]) (stepAt b j)) := by
  intro b H0 Hb F0
  exact wf1a M c (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) h_Cup_11 h_Cup_12 h_Cup_13 b Hb F0

/-- Cup, of its steps, in the module's definitions. -/
theorem Cup_steps {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ b, M.holds (M.den (S M c) (.name "Init") (stepAt b 0)) →
      (∀ k, M.holds (M.den (S M c) (.op "[A]_" [.name "CupNext", .name "vars"]) (stepAt b k))) →
      (∀ u, (∀ m, M.holds (M.mem u (M.den (S M c) (.name "CupAll") m))) → M.WF (M.den (("p", .exp fun _ => u) :: S M c) (.op "Finish" [.name "p"])) (M.den (("p", .exp fun _ => u) :: S M c) (.name "vars")) b) →
      ∀ u, (∀ m, M.holds (M.mem u (M.den (S M c) (.name "CupAll") m))) → ∀ k, M.holds (M.den (("p", .exp fun _ => u) :: S M c) (.op "\\notin" [.name "p", .name "done"]) (stepAt b k)) → ∃ j, k ≤ j ∧ M.holds (M.den (("p", .exp fun _ => u) :: S M c) (.op "\\in" [.name "p", .name "done"]) (stepAt b j)) :=
  (Cup_qed M c h hA (Cup_11 M c h hA) (Cup_12 M c h hA) (Cup_13 M c h hA))

/-- Cup, in the module as written. -/
theorem Cup_holds {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ b, (Ltl.atom (sem M c (.name "Init")) true).Sat (stepI M) b →
      (ltlBox (sem M c (.op "[A]_" [.name "CupNext", .name "vars"]))).Sat (stepI M) b →
      (∀ u, (∀ m, M.holds (M.mem u (sem M c (.name "CupAll") m))) → (ltlWF M (M.den (("p", .exp fun _ => u) :: S M c) (.op "Finish" [.name "p"])) (M.den (("p", .exp fun _ => u) :: S M c) (.name "vars"))).Sat (stepI M) b) →
      ∀ u, (∀ m, M.holds (M.mem u (sem M c (.name "CupAll") m))) → (ltlLeadsTo (M.den (("p", .exp fun _ => u) :: S M c) (.op "\\notin" [.name "p", .name "done"])) (M.den (("p", .exp fun _ => u) :: S M c) (.op "\\in" [.name "p", .name "done"]))).Sat (stepI M) b := by
  rw [sem_eq M c (.name "Init") (by decide +kernel), sem_eq M c (.op "[A]_" [.name "CupNext", .name "vars"]) (by decide +kernel), sem_eq M c (.name "CupAll") (by decide +kernel)]
  simpa only [atom_sat, box_sat, wf_sat, sf_sat, leadsTo_sat, and_sat] using Cup_steps M c h hA

/-- The checker's context of the module's definitions, its constants
given `Γ`'s values, evaluating `n` deep, `states` and `enabled` what it has
found. -/
def toLtlWorld (Γ : List (_root_.String × Val)) (n : _root_.Nat) (states : Option (List State))
    (enabled : Option (State → Env → Expr → Manyanlib.Ref.M Bool)) : Ctx :=
  tie Oracle.exec { modWorld Γ D ["done"] with states, enabled } n

theorem toLtlWorld_w (Γ n states enabled) :
    (toLtlWorld Γ n states enabled).w = { modWorld Γ D ["done"] with states, enabled } := by
  cases n <;> rfl

/-- Its temporal definitions. -/
def temporals : List _root_.String := ["CupSpec", "Cup", "CrossSpec", "Cross", "SubSpec", "Sub", "FiltSpec", "Filt", "MapSpec", "Map"]

theorem calm_world (Γ n states enabled) : CalmWorld (toLtlWorld Γ n states enabled) temporals :=
  calmWorld_of (D := D) (vars := ["done"]) (by rw [toLtlWorld_w]) (by decide +kernel)

/-- The scope `atomIn` reads an expression in, of this module, is `S`. -/
theorem sem_D {U : Type} (M : Model U) (c : Consts U) (e : Expr) : M.sem (κ M c) D e = M.den (S M c) e := by
  rw [Model.sem, scopeRec_flat D_later]
  rfl

/-- The operators' parameters and sets, as ref's `kindsOf` guesses them of
the module without its temporal definitions: `modOk?` checks them. -/
def fragKinds : Kinds :=
  { params := fun x => (([("Finish", [false])] : List (_root_.String × List Bool)).lookup x).getD []
    sets := fun x => ([] : List _root_.String).contains x
    recs := fun x => ([] : List _root_.String).contains x }

/-- Cup, of the formula `toLtl` writes of it in a context of the module's
definitions, its constants of any values `v`: each behavior satisfies it,
its atoms read as the checker's `atomIn` has them, the constants the same
values' (`constScope`, as `specSys`'s). -/
theorem Cup_spec {U : Type} (M : Model U) (h : M.Axioms) (ι : _root_.String → U)
    (v0 : Val) (vs_CupAll : List Val) (n : _root_.Nat) (states : Option (List State))
    (enabled : Option (State → Env → Expr → Manyanlib.Ref.M Bool))
    (h_v_CupAll : (toLtlWorld [("Procs", v0)] n states enabled).ev .empty [] (.name "CupAll") = .ok (.set vs_CupAll))
    (hι : M.Fresh ι)
    (h_ok : modOk? fragKinds [("Procs", v0)] (timeless temporals D) ["done"] ["CrossAll", "SubAll"] [] = true)
    (h_ev_CupAll : (tie Oracle.exec (modWorld [("Procs", v0)] (timeless temporals D) ["done"]) n).ev (.mk [] none true) [] (.name "CupAll") = .ok (.set vs_CupAll)) :
    ∃ f, toLtl (toLtlWorld [("Procs", v0)] n states enabled) [] true (.op
  "=>"
  [.name "CupSpec",
   .bind
     (.all)
     "p"
     (.name "CupAll")
     (.op
       "~>"
       [.op
          "\\notin"
          [.name "p", .name "done"],
        .op
          "\\in"
          [.name "p", .name "done"]])]) 0 = .ok f ∧
      ∀ b : _root_.Nat → _root_.String → U, f.Sat (fun a => stepI M (M.atomIn ι (M.constScope ι [("Procs", v0)]) D a.2 a.1)) b := by
  let c : Consts U := ⟨cOf M ι [("Procs", v0)], fun _ _ => M.default⟩
  have hκ : M.constScope ι [("Procs", v0)] = κ M c := by rw [constScope_eq (by simp)]; rfl
  rw [hκ]
  have calm_world := calm_world [("Procs", v0)] n states enabled
  have hd : (toLtlWorld [("Procs", v0)] n states enabled).w.defs = (modWorld [("Procs", v0)] D ["done"]).defs := by rw [toLtlWorld_w]
  have lk : ∀ x v, (modWorld [("Procs", v0)] D ["done"]).defs.lookup x = some v → (toLtlWorld [("Procs", v0)] n states enabled).lookup [] x = some v :=
    fun x v h => by simp [Ctx.lookup, hd, h]
  have lk_none : ∀ x, (modWorld [("Procs", v0)] D ["done"]).defs.lookup x = none → (toLtlWorld [("Procs", v0)] n states enabled).lookup [] x = none :=
    fun x h => by simp [Ctx.lookup, hd, h]
  have nf : ∀ ρ e, (toLtlWorld [("Procs", v0)] 0 none none).constLevel 100 ρ e = false → constBool (toLtlWorld [("Procs", v0)] n states enabled) ρ e = none :=
    fun ρ e h => constBool_none (by rw [toLtlWorld_w, toLtlWorld_w]) (by rw [toLtlWorld_w, toLtlWorld_w]) h
  have hA : Assumed M c := trivial
  have hr : ∀ e, (∀ y, e = .op "ENABLED" [y] → enabledMarks y = none) → M.atomIn ι (κ M c) D [] e = M.den (S M c) e :=
    fun e he => (atomIn_reads e he).trans (sem_D M c e)
  have hS : M.scopeRec (κ M c ++ M.preludeScope) D = S M c := by
    rw [scopeRec_flat D_later]; rfl
  have hr_in : ∀ ρ e, (∀ y, e = .op "ENABLED" [y] → enabledMarks y = none) →
      M.atomIn ι (κ M c) D ρ e = M.den (M.constScope ι (vals ρ) ++ S M c) e :=
    fun ρ e he => by rw [atomIn_of_none he, semIn, hS]
  have lk_in : ∀ x w y, (y == x) = false → (modWorld [("Procs", v0)] D ["done"]).defs.lookup y = none →
      (toLtlWorld [("Procs", v0)] n states enabled).lookup [(x, .val w)] y = none :=
    fun x w y hy h => by simp [Ctx.lookup, List.lookup, hy, hd, h]
  have hA_CupAll : ∀ m, M.den (S M c) (.name "CupAll") m = M.ofVal ι (.set vs_CupAll) :=
    fun m => by
      unfold S; rw [← hκ]
      exact den_set_of_ev (T := temporals) h hι h_ok (.name (by decide) (by decide) (by decide)) (by decide +kernel) (by decide +kernel) (by decide +kernel) h_ev_CupAll m
  exact sat_of_writes (r := fun a => M.atomIn ι (κ M c) D a.2 a.1) (ρ := []) (k := 64)
    (writes_imp (temporal_hot calm_world (.left (by decide) (.name (d := .op
  "/\\"
  [.op
     "/\\"
     [.name "Init",
      .op
        "[]"
        [.op
           "[A]_"
           [.name "CupNext", .name "vars"]]],
   .bind
     (.all)
     "p"
     (.name "CupAll")
     (.op
       "WF_"
       [.name "vars",
        .op "Finish" [.name "p"]])]) (by decide +kernel) (by decide) (.inl (lk _ _ rfl)) (.left (by decide) (.right (by decide) (by decide +kernel) (.op (n := 0) (by decide)))))) (by decide)) (writes_name (temporal_hot calm_world (.name (d := .op
  "/\\"
  [.op
     "/\\"
     [.name "Init",
      .op
        "[]"
        [.op
           "[A]_"
           [.name "CupNext", .name "vars"]]],
   .bind
     (.all)
     "p"
     (.name "CupAll")
     (.op
       "WF_"
       [.name "vars",
        .op "Finish" [.name "p"]])]) (by decide +kernel) (by decide) (.inl (lk _ _ rfl)) (.left (by decide) (.right (by decide) (by decide +kernel) (.op (n := 0) (by decide))))) (by decide)) (.inl (lk _ _ rfl)) (writes_and (temporal_hot calm_world (.left (by decide) (.right (by decide) (by decide +kernel) (.op (n := 0) (by decide)))) (by decide)) (writes_and (temporal_hot calm_world (.right (by decide) (by decide +kernel) (.op (n := 0) (by decide))) (by decide)) (writes_atom (temporal_calm calm_world (by decide +kernel) 64) (reads_of_atom (nf _ _ (by with_unfolding_all rfl)) (hr _ (fun _ h => by simp at h)))) (writes_box (temporal_calm calm_world (by decide +kernel) 64) (reads_of_atom (nf _ _ (by with_unfolding_all rfl)) (hr _ (fun _ h => by simp at h))))) (writes_all (x := "p") (s := .name "CupAll") h_v_CupAll (temporal_all calm_world (by decide +kernel) (by decide) 64) (fun w _ => writes_wf_den (Δ := ("p", .exp fun _ => M.ofVal ι w) :: S M c) (S_none M c "ENABLED" (by decide +kernel)) (S_none M c "<<A>>_" (by decide +kernel)) (hr_in [("p", .val w)]) rfl rfl (lk_in "p" w "ENABLED" rfl rfl) (lk_in "p" w "<<A>>_" rfl rfl))))) (writes_all (x := "p") (s := .name "CupAll") h_v_CupAll (temporal_all calm_world (by decide +kernel) (by decide) 64) (fun w _ => writes_leadsTo (temporal_calm_values calm_world (Temporal.values_cons Temporal.values_nil _ _) (by decide +kernel) 64) (temporal_calm_values calm_world (Temporal.values_cons Temporal.values_nil _ _) (by decide +kernel) 64) (reads_of_atom (nf _ _ (by with_unfolding_all rfl)) (hr_in _ _ (fun _ h => by simp at h))) (reads_of_atom (nf _ _ (by with_unfolding_all rfl)) (hr_in _ _ (fun _ h => by simp at h))))))
    (by decide) (fun b ⟨⟨H0, Hb⟩, F0⟩ => fun w hw => leadsTo_sat.2 ((forall_set h ι hA_CupAll _).2 (Cup_steps M c h hA b (atom_sat.1 H0) (box_sat.1 Hb) ((forall_set h ι hA_CupAll _).1 (fun w hw => wf_sat.1 (F0 w hw)))) w hw))

set_option maxHeartbeats 4000000 in
theorem Cross_11 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Cross_11 { cur := s, nxt := t }) := by
  first | tla [«lookup_vars», «lookup_Finish», «lookup_CrossNext»] | (sorry_free «constant_CrossAll»; tla_bounded 400000 (first | tla [«lookup_vars», «lookup_Finish», «lookup_CrossNext», «constant_CrossAll»])) | sorry

set_option maxHeartbeats 4000000 in
theorem Cross_12 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Cross_12 { cur := s, nxt := t }) := by
  first | tla [«lookup_vars», «lookup_Finish»] | (sorry_free «constant_CrossAll»; tla_bounded 400000 (first | tla [«lookup_vars», «lookup_Finish», «constant_CrossAll»])) | sorry

set_option maxHeartbeats 4000000 in
theorem Cross_13 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Cross_13 { cur := s, nxt := t }) := by
  first | tla [«lookup_vars», «lookup_Finish»] | (sorry_free «constant_CrossAll»; tla_bounded 400000 (first | tla [«lookup_vars», «lookup_Finish», «constant_CrossAll»])) | sorry

theorem Cross_qed {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_Cross_11 : ∀ s t, M.holds (M.den (S M c) claim_Cross_11 { cur := s, nxt := t }))
    (h_Cross_12 : ∀ s t, M.holds (M.den (S M c) claim_Cross_12 { cur := s, nxt := t }))
    (h_Cross_13 : ∀ s t, M.holds (M.den (S M c) claim_Cross_13 { cur := s, nxt := t })) :
    ∀ b, M.holds (M.den (S M c) (.name "Init") (stepAt b 0)) →
      (∀ k, M.holds (M.den (S M c) (.op "[A]_" [.name "CrossNext", .name "vars"]) (stepAt b k))) →
      (∀ u, (∀ m, M.holds (M.mem u (M.den (S M c) (.name "CrossAll") m))) → M.WF (M.den (("p", .exp fun _ => u) :: S M c) (.op "Finish" [.name "p"])) (M.den (("p", .exp fun _ => u) :: S M c) (.name "vars")) b) →
      ∀ u, (∀ m, M.holds (M.mem u (M.den (S M c) (.name "CrossAll") m))) → ∀ k, M.holds (M.den (("p", .exp fun _ => u) :: S M c) (.op "\\notin" [.name "p", .name "done"]) (stepAt b k)) → ∃ j, k ≤ j ∧ M.holds (M.den (("p", .exp fun _ => u) :: S M c) (.op "\\in" [.name "p", .name "done"]) (stepAt b j)) := by
  intro b H0 Hb F0
  exact wf1a M c (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) h_Cross_11 h_Cross_12 h_Cross_13 b Hb F0

/-- Cross, of its steps, in the module's definitions. -/
theorem Cross_steps {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ b, M.holds (M.den (S M c) (.name "Init") (stepAt b 0)) →
      (∀ k, M.holds (M.den (S M c) (.op "[A]_" [.name "CrossNext", .name "vars"]) (stepAt b k))) →
      (∀ u, (∀ m, M.holds (M.mem u (M.den (S M c) (.name "CrossAll") m))) → M.WF (M.den (("p", .exp fun _ => u) :: S M c) (.op "Finish" [.name "p"])) (M.den (("p", .exp fun _ => u) :: S M c) (.name "vars")) b) →
      ∀ u, (∀ m, M.holds (M.mem u (M.den (S M c) (.name "CrossAll") m))) → ∀ k, M.holds (M.den (("p", .exp fun _ => u) :: S M c) (.op "\\notin" [.name "p", .name "done"]) (stepAt b k)) → ∃ j, k ≤ j ∧ M.holds (M.den (("p", .exp fun _ => u) :: S M c) (.op "\\in" [.name "p", .name "done"]) (stepAt b j)) :=
  (Cross_qed M c h hA (Cross_11 M c h hA) (Cross_12 M c h hA) (Cross_13 M c h hA))

/-- Cross, in the module as written. -/
theorem Cross_holds {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ b, (Ltl.atom (sem M c (.name "Init")) true).Sat (stepI M) b →
      (ltlBox (sem M c (.op "[A]_" [.name "CrossNext", .name "vars"]))).Sat (stepI M) b →
      (∀ u, (∀ m, M.holds (M.mem u (sem M c (.name "CrossAll") m))) → (ltlWF M (M.den (("p", .exp fun _ => u) :: S M c) (.op "Finish" [.name "p"])) (M.den (("p", .exp fun _ => u) :: S M c) (.name "vars"))).Sat (stepI M) b) →
      ∀ u, (∀ m, M.holds (M.mem u (sem M c (.name "CrossAll") m))) → (ltlLeadsTo (M.den (("p", .exp fun _ => u) :: S M c) (.op "\\notin" [.name "p", .name "done"])) (M.den (("p", .exp fun _ => u) :: S M c) (.op "\\in" [.name "p", .name "done"]))).Sat (stepI M) b := by
  rw [sem_eq M c (.name "Init") (by decide +kernel), sem_eq M c (.op "[A]_" [.name "CrossNext", .name "vars"]) (by decide +kernel), sem_eq M c (.name "CrossAll") (by decide +kernel)]
  simpa only [atom_sat, box_sat, wf_sat, sf_sat, leadsTo_sat, and_sat] using Cross_steps M c h hA

/-- Cross, of the formula `toLtl` writes of it in a context of the module's
definitions, its constants of any values `v`: each behavior satisfies it,
its atoms read as the checker's `atomIn` has them, the constants the same
values' (`constScope`, as `specSys`'s). -/
theorem Cross_spec {U : Type} (M : Model U) (h : M.Axioms) (ι : _root_.String → U)
    (v0 : Val) (vs_CrossAll : List Val) (n : _root_.Nat) (states : Option (List State))
    (enabled : Option (State → Env → Expr → Manyanlib.Ref.M Bool))
    (h_v_CrossAll : (toLtlWorld [("Procs", v0)] n states enabled).ev .empty [] (.name "CrossAll") = .ok (.set vs_CrossAll))
    (hι : M.Fresh ι)
    (h_ok : modOk? fragKinds [("Procs", v0)] (timeless temporals D) ["done"] ["CrossAll", "SubAll"] [] = true)
    (h_ev_CrossAll : (tie Oracle.exec (modWorld [("Procs", v0)] (timeless temporals D) ["done"]) n).ev (.mk [] none true) [] (.name "CrossAll") = .ok (.set vs_CrossAll)) :
    ∃ f, toLtl (toLtlWorld [("Procs", v0)] n states enabled) [] true (.op
  "=>"
  [.name "CrossSpec",
   .bind
     (.all)
     "p"
     (.name "CrossAll")
     (.op
       "~>"
       [.op
          "\\notin"
          [.name "p", .name "done"],
        .op
          "\\in"
          [.name "p", .name "done"]])]) 0 = .ok f ∧
      ∀ b : _root_.Nat → _root_.String → U, f.Sat (fun a => stepI M (M.atomIn ι (M.constScope ι [("Procs", v0)]) D a.2 a.1)) b := by
  let c : Consts U := ⟨cOf M ι [("Procs", v0)], fun _ _ => M.default⟩
  have hκ : M.constScope ι [("Procs", v0)] = κ M c := by rw [constScope_eq (by simp)]; rfl
  rw [hκ]
  have calm_world := calm_world [("Procs", v0)] n states enabled
  have hd : (toLtlWorld [("Procs", v0)] n states enabled).w.defs = (modWorld [("Procs", v0)] D ["done"]).defs := by rw [toLtlWorld_w]
  have lk : ∀ x v, (modWorld [("Procs", v0)] D ["done"]).defs.lookup x = some v → (toLtlWorld [("Procs", v0)] n states enabled).lookup [] x = some v :=
    fun x v h => by simp [Ctx.lookup, hd, h]
  have lk_none : ∀ x, (modWorld [("Procs", v0)] D ["done"]).defs.lookup x = none → (toLtlWorld [("Procs", v0)] n states enabled).lookup [] x = none :=
    fun x h => by simp [Ctx.lookup, hd, h]
  have nf : ∀ ρ e, (toLtlWorld [("Procs", v0)] 0 none none).constLevel 100 ρ e = false → constBool (toLtlWorld [("Procs", v0)] n states enabled) ρ e = none :=
    fun ρ e h => constBool_none (by rw [toLtlWorld_w, toLtlWorld_w]) (by rw [toLtlWorld_w, toLtlWorld_w]) h
  have hA : Assumed M c := trivial
  have hr : ∀ e, (∀ y, e = .op "ENABLED" [y] → enabledMarks y = none) → M.atomIn ι (κ M c) D [] e = M.den (S M c) e :=
    fun e he => (atomIn_reads e he).trans (sem_D M c e)
  have hS : M.scopeRec (κ M c ++ M.preludeScope) D = S M c := by
    rw [scopeRec_flat D_later]; rfl
  have hr_in : ∀ ρ e, (∀ y, e = .op "ENABLED" [y] → enabledMarks y = none) →
      M.atomIn ι (κ M c) D ρ e = M.den (M.constScope ι (vals ρ) ++ S M c) e :=
    fun ρ e he => by rw [atomIn_of_none he, semIn, hS]
  have lk_in : ∀ x w y, (y == x) = false → (modWorld [("Procs", v0)] D ["done"]).defs.lookup y = none →
      (toLtlWorld [("Procs", v0)] n states enabled).lookup [(x, .val w)] y = none :=
    fun x w y hy h => by simp [Ctx.lookup, List.lookup, hy, hd, h]
  have hA_CrossAll : ∀ m, M.den (S M c) (.name "CrossAll") m = M.ofVal ι (.set vs_CrossAll) :=
    fun m => by
      unfold S; rw [← hκ]
      exact den_set_of_ev (T := temporals) h hι h_ok (.name (by decide) (by decide) (by decide)) (by decide +kernel) (by decide +kernel) (by decide +kernel) h_ev_CrossAll m
  exact sat_of_writes (r := fun a => M.atomIn ι (κ M c) D a.2 a.1) (ρ := []) (k := 64)
    (writes_imp (temporal_hot calm_world (.left (by decide) (.name (d := .op
  "/\\"
  [.op
     "/\\"
     [.name "Init",
      .op
        "[]"
        [.op
           "[A]_"
           [.name "CrossNext", .name "vars"]]],
   .bind
     (.all)
     "p"
     (.name "CrossAll")
     (.op
       "WF_"
       [.name "vars",
        .op "Finish" [.name "p"]])]) (by decide +kernel) (by decide) (.inl (lk _ _ rfl)) (.left (by decide) (.right (by decide) (by decide +kernel) (.op (n := 0) (by decide)))))) (by decide)) (writes_name (temporal_hot calm_world (.name (d := .op
  "/\\"
  [.op
     "/\\"
     [.name "Init",
      .op
        "[]"
        [.op
           "[A]_"
           [.name "CrossNext", .name "vars"]]],
   .bind
     (.all)
     "p"
     (.name "CrossAll")
     (.op
       "WF_"
       [.name "vars",
        .op "Finish" [.name "p"]])]) (by decide +kernel) (by decide) (.inl (lk _ _ rfl)) (.left (by decide) (.right (by decide) (by decide +kernel) (.op (n := 0) (by decide))))) (by decide)) (.inl (lk _ _ rfl)) (writes_and (temporal_hot calm_world (.left (by decide) (.right (by decide) (by decide +kernel) (.op (n := 0) (by decide)))) (by decide)) (writes_and (temporal_hot calm_world (.right (by decide) (by decide +kernel) (.op (n := 0) (by decide))) (by decide)) (writes_atom (temporal_calm calm_world (by decide +kernel) 64) (reads_of_atom (nf _ _ (by with_unfolding_all rfl)) (hr _ (fun _ h => by simp at h)))) (writes_box (temporal_calm calm_world (by decide +kernel) 64) (reads_of_atom (nf _ _ (by with_unfolding_all rfl)) (hr _ (fun _ h => by simp at h))))) (writes_all (x := "p") (s := .name "CrossAll") h_v_CrossAll (temporal_all calm_world (by decide +kernel) (by decide) 64) (fun w _ => writes_wf_den (Δ := ("p", .exp fun _ => M.ofVal ι w) :: S M c) (S_none M c "ENABLED" (by decide +kernel)) (S_none M c "<<A>>_" (by decide +kernel)) (hr_in [("p", .val w)]) rfl rfl (lk_in "p" w "ENABLED" rfl rfl) (lk_in "p" w "<<A>>_" rfl rfl))))) (writes_all (x := "p") (s := .name "CrossAll") h_v_CrossAll (temporal_all calm_world (by decide +kernel) (by decide) 64) (fun w _ => writes_leadsTo (temporal_calm_values calm_world (Temporal.values_cons Temporal.values_nil _ _) (by decide +kernel) 64) (temporal_calm_values calm_world (Temporal.values_cons Temporal.values_nil _ _) (by decide +kernel) 64) (reads_of_atom (nf _ _ (by with_unfolding_all rfl)) (hr_in _ _ (fun _ h => by simp at h))) (reads_of_atom (nf _ _ (by with_unfolding_all rfl)) (hr_in _ _ (fun _ h => by simp at h))))))
    (by decide) (fun b ⟨⟨H0, Hb⟩, F0⟩ => fun w hw => leadsTo_sat.2 ((forall_set h ι hA_CrossAll _).2 (Cross_steps M c h hA b (atom_sat.1 H0) (box_sat.1 Hb) ((forall_set h ι hA_CrossAll _).1 (fun w hw => wf_sat.1 (F0 w hw)))) w hw))

set_option maxHeartbeats 4000000 in
theorem Sub_11 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Sub_11 { cur := s, nxt := t }) := by
  first | tla [«lookup_vars», «lookup_Finish», «lookup_SubNext»] | (sorry_free «constant_SubAll»; tla_bounded 400000 (first | tla [«lookup_vars», «lookup_Finish», «lookup_SubNext», «constant_SubAll»])) | sorry

set_option maxHeartbeats 4000000 in
theorem Sub_12 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Sub_12 { cur := s, nxt := t }) := by
  first | tla [«lookup_vars», «lookup_Finish»] | (sorry_free «constant_SubAll»; tla_bounded 400000 (first | tla [«lookup_vars», «lookup_Finish», «constant_SubAll»])) | sorry

set_option maxHeartbeats 4000000 in
theorem Sub_13 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Sub_13 { cur := s, nxt := t }) := by
  first | tla [«lookup_vars», «lookup_Finish»] | (sorry_free «constant_SubAll»; tla_bounded 400000 (first | tla [«lookup_vars», «lookup_Finish», «constant_SubAll»])) | sorry

theorem Sub_qed {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_Sub_11 : ∀ s t, M.holds (M.den (S M c) claim_Sub_11 { cur := s, nxt := t }))
    (h_Sub_12 : ∀ s t, M.holds (M.den (S M c) claim_Sub_12 { cur := s, nxt := t }))
    (h_Sub_13 : ∀ s t, M.holds (M.den (S M c) claim_Sub_13 { cur := s, nxt := t })) :
    ∀ b, M.holds (M.den (S M c) (.name "Init") (stepAt b 0)) →
      (∀ k, M.holds (M.den (S M c) (.op "[A]_" [.name "SubNext", .name "vars"]) (stepAt b k))) →
      (∀ u, (∀ m, M.holds (M.mem u (M.den (S M c) (.name "SubAll") m))) → M.WF (M.den (("p", .exp fun _ => u) :: S M c) (.op "Finish" [.name "p"])) (M.den (("p", .exp fun _ => u) :: S M c) (.name "vars")) b) →
      ∀ u, (∀ m, M.holds (M.mem u (M.den (S M c) (.name "SubAll") m))) → ∀ k, M.holds (M.den (("p", .exp fun _ => u) :: S M c) (.op "\\notin" [.name "p", .name "done"]) (stepAt b k)) → ∃ j, k ≤ j ∧ M.holds (M.den (("p", .exp fun _ => u) :: S M c) (.op "\\in" [.name "p", .name "done"]) (stepAt b j)) := by
  intro b H0 Hb F0
  exact wf1a M c (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) h_Sub_11 h_Sub_12 h_Sub_13 b Hb F0

/-- Sub, of its steps, in the module's definitions. -/
theorem Sub_steps {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ b, M.holds (M.den (S M c) (.name "Init") (stepAt b 0)) →
      (∀ k, M.holds (M.den (S M c) (.op "[A]_" [.name "SubNext", .name "vars"]) (stepAt b k))) →
      (∀ u, (∀ m, M.holds (M.mem u (M.den (S M c) (.name "SubAll") m))) → M.WF (M.den (("p", .exp fun _ => u) :: S M c) (.op "Finish" [.name "p"])) (M.den (("p", .exp fun _ => u) :: S M c) (.name "vars")) b) →
      ∀ u, (∀ m, M.holds (M.mem u (M.den (S M c) (.name "SubAll") m))) → ∀ k, M.holds (M.den (("p", .exp fun _ => u) :: S M c) (.op "\\notin" [.name "p", .name "done"]) (stepAt b k)) → ∃ j, k ≤ j ∧ M.holds (M.den (("p", .exp fun _ => u) :: S M c) (.op "\\in" [.name "p", .name "done"]) (stepAt b j)) :=
  (Sub_qed M c h hA (Sub_11 M c h hA) (Sub_12 M c h hA) (Sub_13 M c h hA))

/-- Sub, in the module as written. -/
theorem Sub_holds {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ b, (Ltl.atom (sem M c (.name "Init")) true).Sat (stepI M) b →
      (ltlBox (sem M c (.op "[A]_" [.name "SubNext", .name "vars"]))).Sat (stepI M) b →
      (∀ u, (∀ m, M.holds (M.mem u (sem M c (.name "SubAll") m))) → (ltlWF M (M.den (("p", .exp fun _ => u) :: S M c) (.op "Finish" [.name "p"])) (M.den (("p", .exp fun _ => u) :: S M c) (.name "vars"))).Sat (stepI M) b) →
      ∀ u, (∀ m, M.holds (M.mem u (sem M c (.name "SubAll") m))) → (ltlLeadsTo (M.den (("p", .exp fun _ => u) :: S M c) (.op "\\notin" [.name "p", .name "done"])) (M.den (("p", .exp fun _ => u) :: S M c) (.op "\\in" [.name "p", .name "done"]))).Sat (stepI M) b := by
  rw [sem_eq M c (.name "Init") (by decide +kernel), sem_eq M c (.op "[A]_" [.name "SubNext", .name "vars"]) (by decide +kernel), sem_eq M c (.name "SubAll") (by decide +kernel)]
  simpa only [atom_sat, box_sat, wf_sat, sf_sat, leadsTo_sat, and_sat] using Sub_steps M c h hA

/-- Sub, of the formula `toLtl` writes of it in a context of the module's
definitions, its constants of any values `v`: each behavior satisfies it,
its atoms read as the checker's `atomIn` has them, the constants the same
values' (`constScope`, as `specSys`'s). -/
theorem Sub_spec {U : Type} (M : Model U) (h : M.Axioms) (ι : _root_.String → U)
    (v0 : Val) (vs_SubAll : List Val) (n : _root_.Nat) (states : Option (List State))
    (enabled : Option (State → Env → Expr → Manyanlib.Ref.M Bool))
    (h_v_SubAll : (toLtlWorld [("Procs", v0)] n states enabled).ev .empty [] (.name "SubAll") = .ok (.set vs_SubAll))
    (hι : M.Fresh ι)
    (h_ok : modOk? fragKinds [("Procs", v0)] (timeless temporals D) ["done"] ["CrossAll", "SubAll"] [] = true)
    (h_ev_SubAll : (tie Oracle.exec (modWorld [("Procs", v0)] (timeless temporals D) ["done"]) n).ev (.mk [] none true) [] (.name "SubAll") = .ok (.set vs_SubAll)) :
    ∃ f, toLtl (toLtlWorld [("Procs", v0)] n states enabled) [] true (.op
  "=>"
  [.name "SubSpec",
   .bind
     (.all)
     "p"
     (.name "SubAll")
     (.op
       "~>"
       [.op
          "\\notin"
          [.name "p", .name "done"],
        .op
          "\\in"
          [.name "p", .name "done"]])]) 0 = .ok f ∧
      ∀ b : _root_.Nat → _root_.String → U, f.Sat (fun a => stepI M (M.atomIn ι (M.constScope ι [("Procs", v0)]) D a.2 a.1)) b := by
  let c : Consts U := ⟨cOf M ι [("Procs", v0)], fun _ _ => M.default⟩
  have hκ : M.constScope ι [("Procs", v0)] = κ M c := by rw [constScope_eq (by simp)]; rfl
  rw [hκ]
  have calm_world := calm_world [("Procs", v0)] n states enabled
  have hd : (toLtlWorld [("Procs", v0)] n states enabled).w.defs = (modWorld [("Procs", v0)] D ["done"]).defs := by rw [toLtlWorld_w]
  have lk : ∀ x v, (modWorld [("Procs", v0)] D ["done"]).defs.lookup x = some v → (toLtlWorld [("Procs", v0)] n states enabled).lookup [] x = some v :=
    fun x v h => by simp [Ctx.lookup, hd, h]
  have lk_none : ∀ x, (modWorld [("Procs", v0)] D ["done"]).defs.lookup x = none → (toLtlWorld [("Procs", v0)] n states enabled).lookup [] x = none :=
    fun x h => by simp [Ctx.lookup, hd, h]
  have nf : ∀ ρ e, (toLtlWorld [("Procs", v0)] 0 none none).constLevel 100 ρ e = false → constBool (toLtlWorld [("Procs", v0)] n states enabled) ρ e = none :=
    fun ρ e h => constBool_none (by rw [toLtlWorld_w, toLtlWorld_w]) (by rw [toLtlWorld_w, toLtlWorld_w]) h
  have hA : Assumed M c := trivial
  have hr : ∀ e, (∀ y, e = .op "ENABLED" [y] → enabledMarks y = none) → M.atomIn ι (κ M c) D [] e = M.den (S M c) e :=
    fun e he => (atomIn_reads e he).trans (sem_D M c e)
  have hS : M.scopeRec (κ M c ++ M.preludeScope) D = S M c := by
    rw [scopeRec_flat D_later]; rfl
  have hr_in : ∀ ρ e, (∀ y, e = .op "ENABLED" [y] → enabledMarks y = none) →
      M.atomIn ι (κ M c) D ρ e = M.den (M.constScope ι (vals ρ) ++ S M c) e :=
    fun ρ e he => by rw [atomIn_of_none he, semIn, hS]
  have lk_in : ∀ x w y, (y == x) = false → (modWorld [("Procs", v0)] D ["done"]).defs.lookup y = none →
      (toLtlWorld [("Procs", v0)] n states enabled).lookup [(x, .val w)] y = none :=
    fun x w y hy h => by simp [Ctx.lookup, List.lookup, hy, hd, h]
  have hA_SubAll : ∀ m, M.den (S M c) (.name "SubAll") m = M.ofVal ι (.set vs_SubAll) :=
    fun m => by
      unfold S; rw [← hκ]
      exact den_set_of_ev (T := temporals) h hι h_ok (.name (by decide) (by decide) (by decide)) (by decide +kernel) (by decide +kernel) (by decide +kernel) h_ev_SubAll m
  exact sat_of_writes (r := fun a => M.atomIn ι (κ M c) D a.2 a.1) (ρ := []) (k := 64)
    (writes_imp (temporal_hot calm_world (.left (by decide) (.name (d := .op
  "/\\"
  [.op
     "/\\"
     [.name "Init",
      .op
        "[]"
        [.op
           "[A]_"
           [.name "SubNext", .name "vars"]]],
   .bind
     (.all)
     "p"
     (.name "SubAll")
     (.op
       "WF_"
       [.name "vars",
        .op "Finish" [.name "p"]])]) (by decide +kernel) (by decide) (.inl (lk _ _ rfl)) (.left (by decide) (.right (by decide) (by decide +kernel) (.op (n := 0) (by decide)))))) (by decide)) (writes_name (temporal_hot calm_world (.name (d := .op
  "/\\"
  [.op
     "/\\"
     [.name "Init",
      .op
        "[]"
        [.op
           "[A]_"
           [.name "SubNext", .name "vars"]]],
   .bind
     (.all)
     "p"
     (.name "SubAll")
     (.op
       "WF_"
       [.name "vars",
        .op "Finish" [.name "p"]])]) (by decide +kernel) (by decide) (.inl (lk _ _ rfl)) (.left (by decide) (.right (by decide) (by decide +kernel) (.op (n := 0) (by decide))))) (by decide)) (.inl (lk _ _ rfl)) (writes_and (temporal_hot calm_world (.left (by decide) (.right (by decide) (by decide +kernel) (.op (n := 0) (by decide)))) (by decide)) (writes_and (temporal_hot calm_world (.right (by decide) (by decide +kernel) (.op (n := 0) (by decide))) (by decide)) (writes_atom (temporal_calm calm_world (by decide +kernel) 64) (reads_of_atom (nf _ _ (by with_unfolding_all rfl)) (hr _ (fun _ h => by simp at h)))) (writes_box (temporal_calm calm_world (by decide +kernel) 64) (reads_of_atom (nf _ _ (by with_unfolding_all rfl)) (hr _ (fun _ h => by simp at h))))) (writes_all (x := "p") (s := .name "SubAll") h_v_SubAll (temporal_all calm_world (by decide +kernel) (by decide) 64) (fun w _ => writes_wf_den (Δ := ("p", .exp fun _ => M.ofVal ι w) :: S M c) (S_none M c "ENABLED" (by decide +kernel)) (S_none M c "<<A>>_" (by decide +kernel)) (hr_in [("p", .val w)]) rfl rfl (lk_in "p" w "ENABLED" rfl rfl) (lk_in "p" w "<<A>>_" rfl rfl))))) (writes_all (x := "p") (s := .name "SubAll") h_v_SubAll (temporal_all calm_world (by decide +kernel) (by decide) 64) (fun w _ => writes_leadsTo (temporal_calm_values calm_world (Temporal.values_cons Temporal.values_nil _ _) (by decide +kernel) 64) (temporal_calm_values calm_world (Temporal.values_cons Temporal.values_nil _ _) (by decide +kernel) 64) (reads_of_atom (nf _ _ (by with_unfolding_all rfl)) (hr_in _ _ (fun _ h => by simp at h))) (reads_of_atom (nf _ _ (by with_unfolding_all rfl)) (hr_in _ _ (fun _ h => by simp at h))))))
    (by decide) (fun b ⟨⟨H0, Hb⟩, F0⟩ => fun w hw => leadsTo_sat.2 ((forall_set h ι hA_SubAll _).2 (Sub_steps M c h hA b (atom_sat.1 H0) (box_sat.1 Hb) ((forall_set h ι hA_SubAll _).1 (fun w hw => wf_sat.1 (F0 w hw)))) w hw))

set_option maxHeartbeats 4000000 in
theorem Filt_11 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Filt_11 { cur := s, nxt := t }) := by
  first | tla [«lookup_vars», «lookup_Finish», «lookup_FiltNext»] | (sorry_free «constant_FiltAll»; tla_bounded 400000 (first | tla [«lookup_vars», «lookup_Finish», «lookup_FiltNext», «constant_FiltAll»])) | sorry

set_option maxHeartbeats 4000000 in
theorem Filt_12 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Filt_12 { cur := s, nxt := t }) := by
  first | tla [«lookup_vars», «lookup_Finish»] | (sorry_free «constant_FiltAll»; tla_bounded 400000 (first | tla [«lookup_vars», «lookup_Finish», «constant_FiltAll»])) | sorry

set_option maxHeartbeats 4000000 in
theorem Filt_13 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Filt_13 { cur := s, nxt := t }) := by
  first | tla [«lookup_vars», «lookup_Finish»] | (sorry_free «constant_FiltAll»; tla_bounded 400000 (first | tla [«lookup_vars», «lookup_Finish», «constant_FiltAll»])) | sorry

theorem Filt_qed {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_Filt_11 : ∀ s t, M.holds (M.den (S M c) claim_Filt_11 { cur := s, nxt := t }))
    (h_Filt_12 : ∀ s t, M.holds (M.den (S M c) claim_Filt_12 { cur := s, nxt := t }))
    (h_Filt_13 : ∀ s t, M.holds (M.den (S M c) claim_Filt_13 { cur := s, nxt := t })) :
    ∀ b, M.holds (M.den (S M c) (.name "Init") (stepAt b 0)) →
      (∀ k, M.holds (M.den (S M c) (.op "[A]_" [.name "FiltNext", .name "vars"]) (stepAt b k))) →
      (∀ u, (∀ m, M.holds (M.mem u (M.den (S M c) (.name "FiltAll") m))) → M.WF (M.den (("p", .exp fun _ => u) :: S M c) (.op "Finish" [.name "p"])) (M.den (("p", .exp fun _ => u) :: S M c) (.name "vars")) b) →
      ∀ u, (∀ m, M.holds (M.mem u (M.den (S M c) (.name "FiltAll") m))) → ∀ k, M.holds (M.den (("p", .exp fun _ => u) :: S M c) (.op "\\notin" [.name "p", .name "done"]) (stepAt b k)) → ∃ j, k ≤ j ∧ M.holds (M.den (("p", .exp fun _ => u) :: S M c) (.op "\\in" [.name "p", .name "done"]) (stepAt b j)) := by
  intro b H0 Hb F0
  exact wf1a M c (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) h_Filt_11 h_Filt_12 h_Filt_13 b Hb F0

/-- Filt, of its steps, in the module's definitions. -/
theorem Filt_steps {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ b, M.holds (M.den (S M c) (.name "Init") (stepAt b 0)) →
      (∀ k, M.holds (M.den (S M c) (.op "[A]_" [.name "FiltNext", .name "vars"]) (stepAt b k))) →
      (∀ u, (∀ m, M.holds (M.mem u (M.den (S M c) (.name "FiltAll") m))) → M.WF (M.den (("p", .exp fun _ => u) :: S M c) (.op "Finish" [.name "p"])) (M.den (("p", .exp fun _ => u) :: S M c) (.name "vars")) b) →
      ∀ u, (∀ m, M.holds (M.mem u (M.den (S M c) (.name "FiltAll") m))) → ∀ k, M.holds (M.den (("p", .exp fun _ => u) :: S M c) (.op "\\notin" [.name "p", .name "done"]) (stepAt b k)) → ∃ j, k ≤ j ∧ M.holds (M.den (("p", .exp fun _ => u) :: S M c) (.op "\\in" [.name "p", .name "done"]) (stepAt b j)) :=
  (Filt_qed M c h hA (Filt_11 M c h hA) (Filt_12 M c h hA) (Filt_13 M c h hA))

/-- Filt, in the module as written. -/
theorem Filt_holds {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ b, (Ltl.atom (sem M c (.name "Init")) true).Sat (stepI M) b →
      (ltlBox (sem M c (.op "[A]_" [.name "FiltNext", .name "vars"]))).Sat (stepI M) b →
      (∀ u, (∀ m, M.holds (M.mem u (sem M c (.name "FiltAll") m))) → (ltlWF M (M.den (("p", .exp fun _ => u) :: S M c) (.op "Finish" [.name "p"])) (M.den (("p", .exp fun _ => u) :: S M c) (.name "vars"))).Sat (stepI M) b) →
      ∀ u, (∀ m, M.holds (M.mem u (sem M c (.name "FiltAll") m))) → (ltlLeadsTo (M.den (("p", .exp fun _ => u) :: S M c) (.op "\\notin" [.name "p", .name "done"])) (M.den (("p", .exp fun _ => u) :: S M c) (.op "\\in" [.name "p", .name "done"]))).Sat (stepI M) b := by
  rw [sem_eq M c (.name "Init") (by decide +kernel), sem_eq M c (.op "[A]_" [.name "FiltNext", .name "vars"]) (by decide +kernel), sem_eq M c (.name "FiltAll") (by decide +kernel)]
  simpa only [atom_sat, box_sat, wf_sat, sf_sat, leadsTo_sat, and_sat] using Filt_steps M c h hA

/-- Filt, of the formula `toLtl` writes of it in a context of the module's
definitions, its constants of any values `v`: each behavior satisfies it,
its atoms read as the checker's `atomIn` has them, the constants the same
values' (`constScope`, as `specSys`'s). -/
theorem Filt_spec {U : Type} (M : Model U) (h : M.Axioms) (ι : _root_.String → U)
    (v0 : Val) (vs_FiltAll : List Val) (n : _root_.Nat) (states : Option (List State))
    (enabled : Option (State → Env → Expr → Manyanlib.Ref.M Bool))
    (h_v_FiltAll : (toLtlWorld [("Procs", v0)] n states enabled).ev .empty [] (.name "FiltAll") = .ok (.set vs_FiltAll))
    (hι : M.Fresh ι)
    (h_ok : modOk? fragKinds [("Procs", v0)] (timeless temporals D) ["done"] ["CrossAll", "SubAll"] [] = true)
    (h_ev_FiltAll : (tie Oracle.exec (modWorld [("Procs", v0)] (timeless temporals D) ["done"]) n).ev (.mk [] none true) [] (.name "FiltAll") = .ok (.set vs_FiltAll)) :
    ∃ f, toLtl (toLtlWorld [("Procs", v0)] n states enabled) [] true (.op
  "=>"
  [.name "FiltSpec",
   .bind
     (.all)
     "p"
     (.name "FiltAll")
     (.op
       "~>"
       [.op
          "\\notin"
          [.name "p", .name "done"],
        .op
          "\\in"
          [.name "p", .name "done"]])]) 0 = .ok f ∧
      ∀ b : _root_.Nat → _root_.String → U, f.Sat (fun a => stepI M (M.atomIn ι (M.constScope ι [("Procs", v0)]) D a.2 a.1)) b := by
  let c : Consts U := ⟨cOf M ι [("Procs", v0)], fun _ _ => M.default⟩
  have hκ : M.constScope ι [("Procs", v0)] = κ M c := by rw [constScope_eq (by simp)]; rfl
  rw [hκ]
  have calm_world := calm_world [("Procs", v0)] n states enabled
  have hd : (toLtlWorld [("Procs", v0)] n states enabled).w.defs = (modWorld [("Procs", v0)] D ["done"]).defs := by rw [toLtlWorld_w]
  have lk : ∀ x v, (modWorld [("Procs", v0)] D ["done"]).defs.lookup x = some v → (toLtlWorld [("Procs", v0)] n states enabled).lookup [] x = some v :=
    fun x v h => by simp [Ctx.lookup, hd, h]
  have lk_none : ∀ x, (modWorld [("Procs", v0)] D ["done"]).defs.lookup x = none → (toLtlWorld [("Procs", v0)] n states enabled).lookup [] x = none :=
    fun x h => by simp [Ctx.lookup, hd, h]
  have nf : ∀ ρ e, (toLtlWorld [("Procs", v0)] 0 none none).constLevel 100 ρ e = false → constBool (toLtlWorld [("Procs", v0)] n states enabled) ρ e = none :=
    fun ρ e h => constBool_none (by rw [toLtlWorld_w, toLtlWorld_w]) (by rw [toLtlWorld_w, toLtlWorld_w]) h
  have hA : Assumed M c := trivial
  have hr : ∀ e, (∀ y, e = .op "ENABLED" [y] → enabledMarks y = none) → M.atomIn ι (κ M c) D [] e = M.den (S M c) e :=
    fun e he => (atomIn_reads e he).trans (sem_D M c e)
  have hS : M.scopeRec (κ M c ++ M.preludeScope) D = S M c := by
    rw [scopeRec_flat D_later]; rfl
  have hr_in : ∀ ρ e, (∀ y, e = .op "ENABLED" [y] → enabledMarks y = none) →
      M.atomIn ι (κ M c) D ρ e = M.den (M.constScope ι (vals ρ) ++ S M c) e :=
    fun ρ e he => by rw [atomIn_of_none he, semIn, hS]
  have lk_in : ∀ x w y, (y == x) = false → (modWorld [("Procs", v0)] D ["done"]).defs.lookup y = none →
      (toLtlWorld [("Procs", v0)] n states enabled).lookup [(x, .val w)] y = none :=
    fun x w y hy h => by simp [Ctx.lookup, List.lookup, hy, hd, h]
  have hA_FiltAll : ∀ m, M.den (S M c) (.name "FiltAll") m = M.ofVal ι (.set vs_FiltAll) :=
    fun m => by
      unfold S; rw [← hκ]
      exact den_set_of_ev (T := temporals) h hι h_ok (.name (by decide) (by decide) (by decide)) (by decide +kernel) (by decide +kernel) (by decide +kernel) h_ev_FiltAll m
  exact sat_of_writes (r := fun a => M.atomIn ι (κ M c) D a.2 a.1) (ρ := []) (k := 64)
    (writes_imp (temporal_hot calm_world (.left (by decide) (.name (d := .op
  "/\\"
  [.op
     "/\\"
     [.name "Init",
      .op
        "[]"
        [.op
           "[A]_"
           [.name "FiltNext", .name "vars"]]],
   .bind
     (.all)
     "p"
     (.name "FiltAll")
     (.op
       "WF_"
       [.name "vars",
        .op "Finish" [.name "p"]])]) (by decide +kernel) (by decide) (.inl (lk _ _ rfl)) (.left (by decide) (.right (by decide) (by decide +kernel) (.op (n := 0) (by decide)))))) (by decide)) (writes_name (temporal_hot calm_world (.name (d := .op
  "/\\"
  [.op
     "/\\"
     [.name "Init",
      .op
        "[]"
        [.op
           "[A]_"
           [.name "FiltNext", .name "vars"]]],
   .bind
     (.all)
     "p"
     (.name "FiltAll")
     (.op
       "WF_"
       [.name "vars",
        .op "Finish" [.name "p"]])]) (by decide +kernel) (by decide) (.inl (lk _ _ rfl)) (.left (by decide) (.right (by decide) (by decide +kernel) (.op (n := 0) (by decide))))) (by decide)) (.inl (lk _ _ rfl)) (writes_and (temporal_hot calm_world (.left (by decide) (.right (by decide) (by decide +kernel) (.op (n := 0) (by decide)))) (by decide)) (writes_and (temporal_hot calm_world (.right (by decide) (by decide +kernel) (.op (n := 0) (by decide))) (by decide)) (writes_atom (temporal_calm calm_world (by decide +kernel) 64) (reads_of_atom (nf _ _ (by with_unfolding_all rfl)) (hr _ (fun _ h => by simp at h)))) (writes_box (temporal_calm calm_world (by decide +kernel) 64) (reads_of_atom (nf _ _ (by with_unfolding_all rfl)) (hr _ (fun _ h => by simp at h))))) (writes_all (x := "p") (s := .name "FiltAll") h_v_FiltAll (temporal_all calm_world (by decide +kernel) (by decide) 64) (fun w _ => writes_wf_den (Δ := ("p", .exp fun _ => M.ofVal ι w) :: S M c) (S_none M c "ENABLED" (by decide +kernel)) (S_none M c "<<A>>_" (by decide +kernel)) (hr_in [("p", .val w)]) rfl rfl (lk_in "p" w "ENABLED" rfl rfl) (lk_in "p" w "<<A>>_" rfl rfl))))) (writes_all (x := "p") (s := .name "FiltAll") h_v_FiltAll (temporal_all calm_world (by decide +kernel) (by decide) 64) (fun w _ => writes_leadsTo (temporal_calm_values calm_world (Temporal.values_cons Temporal.values_nil _ _) (by decide +kernel) 64) (temporal_calm_values calm_world (Temporal.values_cons Temporal.values_nil _ _) (by decide +kernel) 64) (reads_of_atom (nf _ _ (by with_unfolding_all rfl)) (hr_in _ _ (fun _ h => by simp at h))) (reads_of_atom (nf _ _ (by with_unfolding_all rfl)) (hr_in _ _ (fun _ h => by simp at h))))))
    (by decide) (fun b ⟨⟨H0, Hb⟩, F0⟩ => fun w hw => leadsTo_sat.2 ((forall_set h ι hA_FiltAll _).2 (Filt_steps M c h hA b (atom_sat.1 H0) (box_sat.1 Hb) ((forall_set h ι hA_FiltAll _).1 (fun w hw => wf_sat.1 (F0 w hw)))) w hw))

set_option maxHeartbeats 4000000 in
theorem Map_11 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Map_11 { cur := s, nxt := t }) := by
  first | tla [«lookup_vars», «lookup_Finish», «lookup_MapNext»] | (sorry_free «constant_MapAll»; tla_bounded 400000 (first | tla [«lookup_vars», «lookup_Finish», «lookup_MapNext», «constant_MapAll»])) | sorry

set_option maxHeartbeats 4000000 in
theorem Map_12 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Map_12 { cur := s, nxt := t }) := by
  first | tla [«lookup_vars», «lookup_Finish»] | (sorry_free «constant_MapAll»; tla_bounded 400000 (first | tla [«lookup_vars», «lookup_Finish», «constant_MapAll»])) | sorry

set_option maxHeartbeats 4000000 in
theorem Map_13 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Map_13 { cur := s, nxt := t }) := by
  first | tla [«lookup_vars», «lookup_Finish»] | (sorry_free «constant_MapAll»; tla_bounded 400000 (first | tla [«lookup_vars», «lookup_Finish», «constant_MapAll»])) | sorry

theorem Map_qed {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_Map_11 : ∀ s t, M.holds (M.den (S M c) claim_Map_11 { cur := s, nxt := t }))
    (h_Map_12 : ∀ s t, M.holds (M.den (S M c) claim_Map_12 { cur := s, nxt := t }))
    (h_Map_13 : ∀ s t, M.holds (M.den (S M c) claim_Map_13 { cur := s, nxt := t })) :
    ∀ b, M.holds (M.den (S M c) (.name "Init") (stepAt b 0)) →
      (∀ k, M.holds (M.den (S M c) (.op "[A]_" [.name "MapNext", .name "vars"]) (stepAt b k))) →
      (∀ u, (∀ m, M.holds (M.mem u (M.den (S M c) (.name "MapAll") m))) → M.WF (M.den (("p", .exp fun _ => u) :: S M c) (.op "Finish" [.name "p"])) (M.den (("p", .exp fun _ => u) :: S M c) (.name "vars")) b) →
      ∀ u, (∀ m, M.holds (M.mem u (M.den (S M c) (.name "MapAll") m))) → ∀ k, M.holds (M.den (("p", .exp fun _ => u) :: S M c) (.op "\\notin" [.name "p", .name "done"]) (stepAt b k)) → ∃ j, k ≤ j ∧ M.holds (M.den (("p", .exp fun _ => u) :: S M c) (.op "\\in" [.name "p", .name "done"]) (stepAt b j)) := by
  intro b H0 Hb F0
  exact wf1a M c (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) h_Map_11 h_Map_12 h_Map_13 b Hb F0

/-- Map, of its steps, in the module's definitions. -/
theorem Map_steps {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ b, M.holds (M.den (S M c) (.name "Init") (stepAt b 0)) →
      (∀ k, M.holds (M.den (S M c) (.op "[A]_" [.name "MapNext", .name "vars"]) (stepAt b k))) →
      (∀ u, (∀ m, M.holds (M.mem u (M.den (S M c) (.name "MapAll") m))) → M.WF (M.den (("p", .exp fun _ => u) :: S M c) (.op "Finish" [.name "p"])) (M.den (("p", .exp fun _ => u) :: S M c) (.name "vars")) b) →
      ∀ u, (∀ m, M.holds (M.mem u (M.den (S M c) (.name "MapAll") m))) → ∀ k, M.holds (M.den (("p", .exp fun _ => u) :: S M c) (.op "\\notin" [.name "p", .name "done"]) (stepAt b k)) → ∃ j, k ≤ j ∧ M.holds (M.den (("p", .exp fun _ => u) :: S M c) (.op "\\in" [.name "p", .name "done"]) (stepAt b j)) :=
  (Map_qed M c h hA (Map_11 M c h hA) (Map_12 M c h hA) (Map_13 M c h hA))

/-- Map, in the module as written. -/
theorem Map_holds {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ b, (Ltl.atom (sem M c (.name "Init")) true).Sat (stepI M) b →
      (ltlBox (sem M c (.op "[A]_" [.name "MapNext", .name "vars"]))).Sat (stepI M) b →
      (∀ u, (∀ m, M.holds (M.mem u (sem M c (.name "MapAll") m))) → (ltlWF M (M.den (("p", .exp fun _ => u) :: S M c) (.op "Finish" [.name "p"])) (M.den (("p", .exp fun _ => u) :: S M c) (.name "vars"))).Sat (stepI M) b) →
      ∀ u, (∀ m, M.holds (M.mem u (sem M c (.name "MapAll") m))) → (ltlLeadsTo (M.den (("p", .exp fun _ => u) :: S M c) (.op "\\notin" [.name "p", .name "done"])) (M.den (("p", .exp fun _ => u) :: S M c) (.op "\\in" [.name "p", .name "done"]))).Sat (stepI M) b := by
  rw [sem_eq M c (.name "Init") (by decide +kernel), sem_eq M c (.op "[A]_" [.name "MapNext", .name "vars"]) (by decide +kernel), sem_eq M c (.name "MapAll") (by decide +kernel)]
  simpa only [atom_sat, box_sat, wf_sat, sf_sat, leadsTo_sat, and_sat] using Map_steps M c h hA

/-- Map, of the formula `toLtl` writes of it in a context of the module's
definitions, its constants of any values `v`: each behavior satisfies it,
its atoms read as the checker's `atomIn` has them, the constants the same
values' (`constScope`, as `specSys`'s). -/
theorem Map_spec {U : Type} (M : Model U) (h : M.Axioms) (ι : _root_.String → U)
    (v0 : Val) (vs_MapAll : List Val) (n : _root_.Nat) (states : Option (List State))
    (enabled : Option (State → Env → Expr → Manyanlib.Ref.M Bool))
    (h_v_MapAll : (toLtlWorld [("Procs", v0)] n states enabled).ev .empty [] (.name "MapAll") = .ok (.set vs_MapAll))
    (hι : M.Fresh ι)
    (h_ok : modOk? fragKinds [("Procs", v0)] (timeless temporals D) ["done"] ["CrossAll", "SubAll"] [] = true)
    (h_ev_MapAll : (tie Oracle.exec (modWorld [("Procs", v0)] (timeless temporals D) ["done"]) n).ev (.mk [] none true) [] (.name "MapAll") = .ok (.set vs_MapAll)) :
    ∃ f, toLtl (toLtlWorld [("Procs", v0)] n states enabled) [] true (.op
  "=>"
  [.name "MapSpec",
   .bind
     (.all)
     "p"
     (.name "MapAll")
     (.op
       "~>"
       [.op
          "\\notin"
          [.name "p", .name "done"],
        .op
          "\\in"
          [.name "p", .name "done"]])]) 0 = .ok f ∧
      ∀ b : _root_.Nat → _root_.String → U, f.Sat (fun a => stepI M (M.atomIn ι (M.constScope ι [("Procs", v0)]) D a.2 a.1)) b := by
  let c : Consts U := ⟨cOf M ι [("Procs", v0)], fun _ _ => M.default⟩
  have hκ : M.constScope ι [("Procs", v0)] = κ M c := by rw [constScope_eq (by simp)]; rfl
  rw [hκ]
  have calm_world := calm_world [("Procs", v0)] n states enabled
  have hd : (toLtlWorld [("Procs", v0)] n states enabled).w.defs = (modWorld [("Procs", v0)] D ["done"]).defs := by rw [toLtlWorld_w]
  have lk : ∀ x v, (modWorld [("Procs", v0)] D ["done"]).defs.lookup x = some v → (toLtlWorld [("Procs", v0)] n states enabled).lookup [] x = some v :=
    fun x v h => by simp [Ctx.lookup, hd, h]
  have lk_none : ∀ x, (modWorld [("Procs", v0)] D ["done"]).defs.lookup x = none → (toLtlWorld [("Procs", v0)] n states enabled).lookup [] x = none :=
    fun x h => by simp [Ctx.lookup, hd, h]
  have nf : ∀ ρ e, (toLtlWorld [("Procs", v0)] 0 none none).constLevel 100 ρ e = false → constBool (toLtlWorld [("Procs", v0)] n states enabled) ρ e = none :=
    fun ρ e h => constBool_none (by rw [toLtlWorld_w, toLtlWorld_w]) (by rw [toLtlWorld_w, toLtlWorld_w]) h
  have hA : Assumed M c := trivial
  have hr : ∀ e, (∀ y, e = .op "ENABLED" [y] → enabledMarks y = none) → M.atomIn ι (κ M c) D [] e = M.den (S M c) e :=
    fun e he => (atomIn_reads e he).trans (sem_D M c e)
  have hS : M.scopeRec (κ M c ++ M.preludeScope) D = S M c := by
    rw [scopeRec_flat D_later]; rfl
  have hr_in : ∀ ρ e, (∀ y, e = .op "ENABLED" [y] → enabledMarks y = none) →
      M.atomIn ι (κ M c) D ρ e = M.den (M.constScope ι (vals ρ) ++ S M c) e :=
    fun ρ e he => by rw [atomIn_of_none he, semIn, hS]
  have lk_in : ∀ x w y, (y == x) = false → (modWorld [("Procs", v0)] D ["done"]).defs.lookup y = none →
      (toLtlWorld [("Procs", v0)] n states enabled).lookup [(x, .val w)] y = none :=
    fun x w y hy h => by simp [Ctx.lookup, List.lookup, hy, hd, h]
  have hA_MapAll : ∀ m, M.den (S M c) (.name "MapAll") m = M.ofVal ι (.set vs_MapAll) :=
    fun m => by
      unfold S; rw [← hκ]
      exact den_set_of_ev (T := temporals) h hι h_ok (.name (by decide) (by decide) (by decide)) (by decide +kernel) (by decide +kernel) (by decide +kernel) h_ev_MapAll m
  exact sat_of_writes (r := fun a => M.atomIn ι (κ M c) D a.2 a.1) (ρ := []) (k := 64)
    (writes_imp (temporal_hot calm_world (.left (by decide) (.name (d := .op
  "/\\"
  [.op
     "/\\"
     [.name "Init",
      .op
        "[]"
        [.op
           "[A]_"
           [.name "MapNext", .name "vars"]]],
   .bind
     (.all)
     "p"
     (.name "MapAll")
     (.op
       "WF_"
       [.name "vars",
        .op "Finish" [.name "p"]])]) (by decide +kernel) (by decide) (.inl (lk _ _ rfl)) (.left (by decide) (.right (by decide) (by decide +kernel) (.op (n := 0) (by decide)))))) (by decide)) (writes_name (temporal_hot calm_world (.name (d := .op
  "/\\"
  [.op
     "/\\"
     [.name "Init",
      .op
        "[]"
        [.op
           "[A]_"
           [.name "MapNext", .name "vars"]]],
   .bind
     (.all)
     "p"
     (.name "MapAll")
     (.op
       "WF_"
       [.name "vars",
        .op "Finish" [.name "p"]])]) (by decide +kernel) (by decide) (.inl (lk _ _ rfl)) (.left (by decide) (.right (by decide) (by decide +kernel) (.op (n := 0) (by decide))))) (by decide)) (.inl (lk _ _ rfl)) (writes_and (temporal_hot calm_world (.left (by decide) (.right (by decide) (by decide +kernel) (.op (n := 0) (by decide)))) (by decide)) (writes_and (temporal_hot calm_world (.right (by decide) (by decide +kernel) (.op (n := 0) (by decide))) (by decide)) (writes_atom (temporal_calm calm_world (by decide +kernel) 64) (reads_of_atom (nf _ _ (by with_unfolding_all rfl)) (hr _ (fun _ h => by simp at h)))) (writes_box (temporal_calm calm_world (by decide +kernel) 64) (reads_of_atom (nf _ _ (by with_unfolding_all rfl)) (hr _ (fun _ h => by simp at h))))) (writes_all (x := "p") (s := .name "MapAll") h_v_MapAll (temporal_all calm_world (by decide +kernel) (by decide) 64) (fun w _ => writes_wf_den (Δ := ("p", .exp fun _ => M.ofVal ι w) :: S M c) (S_none M c "ENABLED" (by decide +kernel)) (S_none M c "<<A>>_" (by decide +kernel)) (hr_in [("p", .val w)]) rfl rfl (lk_in "p" w "ENABLED" rfl rfl) (lk_in "p" w "<<A>>_" rfl rfl))))) (writes_all (x := "p") (s := .name "MapAll") h_v_MapAll (temporal_all calm_world (by decide +kernel) (by decide) 64) (fun w _ => writes_leadsTo (temporal_calm_values calm_world (Temporal.values_cons Temporal.values_nil _ _) (by decide +kernel) 64) (temporal_calm_values calm_world (Temporal.values_cons Temporal.values_nil _ _) (by decide +kernel) 64) (reads_of_atom (nf _ _ (by with_unfolding_all rfl)) (hr_in _ _ (fun _ h => by simp at h))) (reads_of_atom (nf _ _ (by with_unfolding_all rfl)) (hr_in _ _ (fun _ h => by simp at h))))))
    (by decide) (fun b ⟨⟨H0, Hb⟩, F0⟩ => fun w hw => leadsTo_sat.2 ((forall_set h ι hA_MapAll _).2 (Map_steps M c h hA b (atom_sat.1 H0) (box_sat.1 Hb) ((forall_set h ι hA_MapAll _).1 (fun w hw => wf_sat.1 (F0 w hw)))) w hw))

end FairSet
