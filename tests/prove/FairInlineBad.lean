import Manyanlib.Ref.Spec.ProveFlat
import Manyanlib.Ref.Spec.OpenOnError
import Manyanlib.Ref.Spec.Induction
import Manyanlib.Ref.Spec.Tla
import Manyanlib.Ref.Spec.Liveness
import Manyanlib.Ref.Spec.ToLtl
import Manyanlib.Ref.Spec.ToLtlSet

/-! Goals of the theorems of module FairInlineBad, one for each step of their
proofs: of every model of TLAPS's axioms, each constant of any value (`c`)
the assumptions hold of. Written by `manyan-sem prove`. -/

set_option linter.unusedVariables false
set_option autoImplicit false


namespace FairInlineBad
open Manyanlib.Ref Manyanlib.Ref.Spec Manyanlib.Ref.Spec.Model
-- a theorem whose proof fails is left open, and the file builds
open Manyanlib.Ref.OpenOnError

def m : Module :=
  { name := "FairInlineBad", extends_ := ["TLAPS", "Naturals"], consts := ["Procs", "N"], vars := ["done"],
    arities := [], locals := [], declAt := [("Procs", 0), ("N", 0), ("done", 0)],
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
      ("Noop", ["p"], .op "UNCHANGED" [.name "done"]),
      ("CupNext", [], .bind
  (.ex)
  "p"
  (.op
    "\\cup"
    [.name "Procs", .op "{}" [.int 0]])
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
     (.op
       "\\cup"
       [.name "Procs", .op "{}" [.int 0]])
     (.op
       "WF_"
       [.name "vars",
        .op "Noop" [.name "p"]])]),
      ("Cup", [], .op
  "=>"
  [.name "CupSpec",
   .bind
     (.all)
     "p"
     (.op
       "\\cup"
       [.name "Procs", .op "{}" [.int 0]])
     (.op
       "~>"
       [.op
          "\\notin"
          [.name "p", .name "done"],
        .op
          "\\in"
          [.name "p", .name "done"]])]),
      ("CrossNext", [], .bind
  (.ex)
  "p"
  (.op "\\X" [.name "Procs", .name "Procs"])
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
     (.op
       "\\X"
       [.name "Procs", .name "Procs"])
     (.op
       "WF_"
       [.name "vars",
        .op "Noop" [.name "p"]])]),
      ("Cross", [], .op
  "=>"
  [.name "CrossSpec",
   .bind
     (.all)
     "p"
     (.op
       "\\X"
       [.name "Procs", .name "Procs"])
     (.op
       "~>"
       [.op
          "\\notin"
          [.name "p", .name "done"],
        .op
          "\\in"
          [.name "p", .name "done"]])]),
      ("RangeNext", [], .bind
  (.ex)
  "p"
  (.op ".." [.int 1, .name "N"])
  (.op "Finish" [.name "p"])),
      ("RangeSpec", [], .op
  "/\\"
  [.op
     "/\\"
     [.name "Init",
      .op
        "[]"
        [.op
           "[A]_"
           [.name "RangeNext", .name "vars"]]],
   .bind
     (.all)
     "p"
     (.op ".." [.int 1, .name "N"])
     (.op
       "WF_"
       [.name "vars",
        .op "Noop" [.name "p"]])]),
      ("Range", [], .op
  "=>"
  [.name "RangeSpec",
   .bind
     (.all)
     "p"
     (.op ".." [.int 1, .name "N"])
     (.op
       "~>"
       [.op
          "\\notin"
          [.name "p", .name "done"],
        .op
          "\\in"
          [.name "p", .name "done"]])]),
      ("FiltNext", [], .bind
  (.ex)
  "p"
  (.bind
    (.filter)
    "q"
    (.name "Procs")
    (.op "#" [.name "q", .int 0]))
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
     (.bind
       (.filter)
       "q"
       (.name "Procs")
       (.op "#" [.name "q", .int 0]))
     (.op
       "WF_"
       [.name "vars",
        .op "Noop" [.name "p"]])]),
      ("Filt", [], .op
  "=>"
  [.name "FiltSpec",
   .bind
     (.all)
     "p"
     (.bind
       (.filter)
       "q"
       (.name "Procs")
       (.op "#" [.name "q", .int 0]))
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
def cnames : List _root_.String := ["Procs", "N"]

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
theorem D_later_19 : laterUses? (D.drop 19) = true := by decide +kernel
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

set_option maxHeartbeats 4000000 in
/-- The module as written means what its definitions do. -/
theorem sem_eq {U : Type} (M : Model U) (c : Consts U) (e : Expr) (he : ok e = true) :
    sem M c e = M.den (S M c) e := by
  rw [sem, M.modSem_flat (plain?_sound (by kdecide)) D_nodup (scoped?_sound (by rw [scoped?_fast]; kdecide))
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

/-- Noop(p) == UNCHANGED done -/
theorem «lookup_Noop» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Noop" = some (.op fun as => M.den (M.bindParams ["p"] as ++ S M c) (.op "UNCHANGED" [.name "done"])) :=
  lookup_flat (D := D) (ps := ["p"]) D_later D_nodup (List.mem_of_getElem? (i := 6) rfl)
    (by decide +kernel)

/-- CupNext == \E p \in Procs \cup {0} : Finish(p) -/
theorem «lookup_CupNext» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "CupNext" = some (.exp (M.den (S M c) (.bind
  (.ex)
  "p"
  (.op
    "\\cup"
    [.name "Procs", .op "{}" [.int 0]])
  (.op "Finish" [.name "p"])))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 7) rfl)
    (by decide +kernel)

/-- CupSpec == Init /\ [] [CupNext]_vars /\ \A p \in Procs \cup {0} : WF_vars(Noop(p)) -/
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
     (.op
       "\\cup"
       [.name "Procs", .op "{}" [.int 0]])
     (.op
       "WF_"
       [.name "vars",
        .op "Noop" [.name "p"]])]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 8) rfl)
    (by decide +kernel)

/-- Cup == CupSpec => \A p \in Procs \cup {0} : p \notin done ~> p \in done -/
theorem «lookup_Cup» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Cup" = some (.exp (M.den (S M c) (.op
  "=>"
  [.name "CupSpec",
   .bind
     (.all)
     "p"
     (.op
       "\\cup"
       [.name "Procs", .op "{}" [.int 0]])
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

/-- CrossNext == \E p \in Procs \X Procs : Finish(p) -/
theorem «lookup_CrossNext» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "CrossNext" = some (.exp (M.den (S M c) (.bind
  (.ex)
  "p"
  (.op "\\X" [.name "Procs", .name "Procs"])
  (.op "Finish" [.name "p"])))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 10) rfl)
    (by decide +kernel)

/-- CrossSpec == Init /\ [] [CrossNext]_vars /\ \A p \in Procs \X Procs : WF_vars(Noop(p)) -/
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
     (.op
       "\\X"
       [.name "Procs", .name "Procs"])
     (.op
       "WF_"
       [.name "vars",
        .op "Noop" [.name "p"]])]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 11) rfl)
    (by decide +kernel)

/-- Cross == CrossSpec => \A p \in Procs \X Procs : p \notin done ~> p \in done -/
theorem «lookup_Cross» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Cross" = some (.exp (M.den (S M c) (.op
  "=>"
  [.name "CrossSpec",
   .bind
     (.all)
     "p"
     (.op
       "\\X"
       [.name "Procs", .name "Procs"])
     (.op
       "~>"
       [.op
          "\\notin"
          [.name "p", .name "done"],
        .op
          "\\in"
          [.name "p", .name "done"]])]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 12) rfl)
    (by decide +kernel)

/-- RangeNext == \E p \in 1 .. N : Finish(p) -/
theorem «lookup_RangeNext» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "RangeNext" = some (.exp (M.den (S M c) (.bind
  (.ex)
  "p"
  (.op ".." [.int 1, .name "N"])
  (.op "Finish" [.name "p"])))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 13) rfl)
    (by decide +kernel)

/-- RangeSpec == Init /\ [] [RangeNext]_vars /\ \A p \in 1 .. N : WF_vars(Noop(p)) -/
theorem «lookup_RangeSpec» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "RangeSpec" = some (.exp (M.den (S M c) (.op
  "/\\"
  [.op
     "/\\"
     [.name "Init",
      .op
        "[]"
        [.op
           "[A]_"
           [.name "RangeNext", .name "vars"]]],
   .bind
     (.all)
     "p"
     (.op ".." [.int 1, .name "N"])
     (.op
       "WF_"
       [.name "vars",
        .op "Noop" [.name "p"]])]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 14) rfl)
    (by decide +kernel)

/-- Range == RangeSpec => \A p \in 1 .. N : p \notin done ~> p \in done -/
theorem «lookup_Range» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Range" = some (.exp (M.den (S M c) (.op
  "=>"
  [.name "RangeSpec",
   .bind
     (.all)
     "p"
     (.op ".." [.int 1, .name "N"])
     (.op
       "~>"
       [.op
          "\\notin"
          [.name "p", .name "done"],
        .op
          "\\in"
          [.name "p", .name "done"]])]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 15) rfl)
    (by decide +kernel)

/-- FiltNext == \E p \in {q \in Procs : q # 0} : Finish(p) -/
theorem «lookup_FiltNext» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "FiltNext" = some (.exp (M.den (S M c) (.bind
  (.ex)
  "p"
  (.bind
    (.filter)
    "q"
    (.name "Procs")
    (.op "#" [.name "q", .int 0]))
  (.op "Finish" [.name "p"])))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 16) rfl)
    (by decide +kernel)

/-- FiltSpec == Init /\ [] [FiltNext]_vars /\ \A p \in {q \in Procs : q # 0} : WF_vars(Noop(p)) -/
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
     (.bind
       (.filter)
       "q"
       (.name "Procs")
       (.op "#" [.name "q", .int 0]))
     (.op
       "WF_"
       [.name "vars",
        .op "Noop" [.name "p"]])]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 17) rfl)
    (by decide +kernel)

/-- Filt == FiltSpec => \A p \in {q \in Procs : q # 0} : p \notin done ~> p \in done -/
theorem «lookup_Filt» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Filt" = some (.exp (M.den (S M c) (.op
  "=>"
  [.name "FiltSpec",
   .bind
     (.all)
     "p"
     (.bind
       (.filter)
       "q"
       (.name "Procs")
       (.op "#" [.name "q", .int 0]))
     (.op
       "~>"
       [.op
          "\\notin"
          [.name "p", .name "done"],
        .op
          "\\in"
          [.name "p", .name "done"]])]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 18) rfl)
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

theorem const_N {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "N" = some (.exp fun _ => c.val "N") :=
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

/-- UNCHANGED -/
theorem none_9 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "UNCHANGED" = none := S_none M c _ (by decide +kernel)

/-- [] -/
theorem none_10 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "[]" = none := S_none M c _ (by decide +kernel)

/-- [A]_ -/
theorem none_11 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "[A]_" = none := S_none M c _ (by decide +kernel)

/-- WF_ -/
theorem none_12 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "WF_" = none := S_none M c _ (by decide +kernel)

/-- => -/
theorem none_13 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "=>" = none := S_none M c _ (by decide +kernel)

/-- ~> -/
theorem none_14 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "~>" = none := S_none M c _ (by decide +kernel)

/-- \in -/
theorem none_15 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "\\in" = none := S_none M c _ (by decide +kernel)

/-- \X -/
theorem none_16 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "\\X" = none := S_none M c _ (by decide +kernel)

/-- .. -/
theorem none_17 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup ".." = none := S_none M c _ (by decide +kernel)

/-- # -/
theorem none_18 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "#" = none := S_none M c _ (by decide +kernel)

/-- \/ -/
theorem none_19 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "\\/" = none := S_none M c _ (by decide +kernel)

/-- <<A>>_ -/
theorem none_20 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "<<A>>_" = none := S_none M c _ (by decide +kernel)

/-- ENABLED -/
theorem none_21 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "ENABLED" = none := S_none M c _ (by decide +kernel)

/-- <1>1. ASSUME ... PROVE p \notin done /\ [CupNext]_vars => (p \notin done)' \/ (p \in done)' -/
def claim_Cup_11 : Expr :=
  .bind
  (.all)
  "p"
  (.op
    "\\cup"
    [.name "Procs", .op "{}" [.int 0]])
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
  (.op
    "\\cup"
    [.name "Procs", .op "{}" [.int 0]])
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
  (.op
    "\\cup"
    [.name "Procs", .op "{}" [.int 0]])
  (.op
    "=>"
    [.op "\\notin" [.name "p", .name "done"],
     .op
       "ENABLED"
       [.op
          "<<A>>_"
          [.op "Finish" [.name "p"],
           .name "vars"]]])

/-- <1> QED of THEOREM CupSpec => \A p \in Procs \cup {0} : p \notin done ~> p \in done -/
def claim_Cup_qed : Expr :=
  .op
  "=>"
  [.name "CupSpec",
   .bind
     (.all)
     "p"
     (.op
       "\\cup"
       [.name "Procs", .op "{}" [.int 0]])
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
  (.op "\\X" [.name "Procs", .name "Procs"])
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
  (.op "\\X" [.name "Procs", .name "Procs"])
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
  (.op "\\X" [.name "Procs", .name "Procs"])
  (.op
    "=>"
    [.op "\\notin" [.name "p", .name "done"],
     .op
       "ENABLED"
       [.op
          "<<A>>_"
          [.op "Finish" [.name "p"],
           .name "vars"]]])

/-- <1> QED of THEOREM CrossSpec => \A p \in Procs \X Procs : p \notin done ~> p \in done -/
def claim_Cross_qed : Expr :=
  .op
  "=>"
  [.name "CrossSpec",
   .bind
     (.all)
     "p"
     (.op
       "\\X"
       [.name "Procs", .name "Procs"])
     (.op
       "~>"
       [.op
          "\\notin"
          [.name "p", .name "done"],
        .op
          "\\in"
          [.name "p", .name "done"]])]

/-- <1>1. ASSUME ... PROVE p \notin done /\ [RangeNext]_vars => (p \notin done)' \/ (p \in done)' -/
def claim_Range_11 : Expr :=
  .bind
  (.all)
  "p"
  (.op ".." [.int 1, .name "N"])
  (.op
    "=>"
    [.op
       "/\\"
       [.op
          "\\notin"
          [.name "p", .name "done"],
        .op
          "[A]_"
          [.name "RangeNext", .name "vars"]],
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

/-- <1>2. ASSUME ... PROVE p \notin done /\ <<RangeNext /\ Finish(p)>>_vars => (p \in done)' -/
def claim_Range_12 : Expr :=
  .bind
  (.all)
  "p"
  (.op ".." [.int 1, .name "N"])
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
             [.name "RangeNext",
              .op "Finish" [.name "p"]],
           .name "vars"]],
     .op
       "'"
       [.op
          "\\in"
          [.name "p", .name "done"]]])

/-- <1>3. ASSUME ... PROVE p \notin done => ENABLED <<Finish(p)>>_vars -/
def claim_Range_13 : Expr :=
  .bind
  (.all)
  "p"
  (.op ".." [.int 1, .name "N"])
  (.op
    "=>"
    [.op "\\notin" [.name "p", .name "done"],
     .op
       "ENABLED"
       [.op
          "<<A>>_"
          [.op "Finish" [.name "p"],
           .name "vars"]]])

/-- <1> QED of THEOREM RangeSpec => \A p \in 1 .. N : p \notin done ~> p \in done -/
def claim_Range_qed : Expr :=
  .op
  "=>"
  [.name "RangeSpec",
   .bind
     (.all)
     "p"
     (.op ".." [.int 1, .name "N"])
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
  (.bind
    (.filter)
    "q"
    (.name "Procs")
    (.op "#" [.name "q", .int 0]))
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
  (.bind
    (.filter)
    "q"
    (.name "Procs")
    (.op "#" [.name "q", .int 0]))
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
  (.bind
    (.filter)
    "q"
    (.name "Procs")
    (.op "#" [.name "q", .int 0]))
  (.op
    "=>"
    [.op "\\notin" [.name "p", .name "done"],
     .op
       "ENABLED"
       [.op
          "<<A>>_"
          [.op "Finish" [.name "p"],
           .name "vars"]]])

/-- <1> QED of THEOREM FiltSpec => \A p \in {q \in Procs : q # 0} : p \notin done ~> p \in done -/
def claim_Filt_qed : Expr :=
  .op
  "=>"
  [.name "FiltSpec",
   .bind
     (.all)
     "p"
     (.bind
       (.filter)
       "q"
       (.name "Procs")
       (.op "#" [.name "q", .int 0]))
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
syntax (name := unfoldDefs) "unfold_defs" " [" Lean.Parser.Tactic.simpLemma,* "]" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| unfold_defs [$ls,*] $[$loc]?) => do
    -- the names as data: a quotation that lists them nests one level for each,
    -- past `maxRecDepth` for a long proof's
    let ds ← #[`Valid, `Model.den, `Model.denList, `Model.denArgs, `List.lookup, `List.map, `String.reduceBEq, `ite_true, `ite_false, `prim_other, `actOps, `free_var, `free_Nat, `free_Int, `free_BOOLEAN, `free_STRING, `prim_prime, `prim_unchanged, `prim_box, `prim_angle, `prim_enabled, `prime_step, `Model.bindParams, `List.zip, `List.zipWith_cons_cons, `List.zipWith_nil_left, `List.zipWith_nil_right, `List.length_cons, `List.length_nil, `List.replicate_zero, `List.cons_append, `List.nil_append, `List.append_nil, `List.map_cons, `List.map_nil, `Nat.reduceAdd, `Nat.reduceSub, `Model.Arg.toExp, `Model.denUpdates, `List.foldl_cons, `List.foldl_nil, `claim_Cup_11, `claim_Cup_12, `claim_Cup_13, `claim_Cup_qed, `claim_Cross_11, `claim_Cross_12, `claim_Cross_13, `claim_Cross_qed, `claim_Range_11, `claim_Range_12, `claim_Range_13, `claim_Range_qed, `claim_Filt_11, `claim_Filt_12, `claim_Filt_13, `claim_Filt_qed, `const_Procs, `const_N, `none_1, `none_2, `none_3, `none_4, `none_5, `none_6, `none_7, `none_8, `none_9, `none_10, `none_11, `none_12, `none_13, `none_14, `none_15, `none_16, `none_17, `none_18, `none_19, `none_20, `none_21, `tla_enum, `tla_tuple, `tla_product, `tla_if, `tla_not, `tla_conj, `tla_disj, `tla_imp, `tla_iff, `tla_eq, `tla_neq, `tla_mem, `tla_notin, `tla_subseteq, `tla_subset, `tla_supseteq, `tla_supset, `tla_cup, `tla_cap, `tla_setminus, `tla_SUBSET, `tla_UNION, `tla_DOMAIN, `tla_app, `tla_funcSet, `tla_oneArg, `tla_extend, `tla_Seq, `tla_Len, `tla_add, `tla_sub, `tla_mul, `tla_div, `tla_mod, `tla_neg, `tla_le, `tla_ge, `tla_lt, `tla_gt, `tla_intvl].mapM fun n =>
      `(Lean.Parser.Tactic.simpLemma| $(Lean.mkIdent n):ident)
    `(tactic| simp (config := { decide := true }) only [↓ Model.den_record, ↓ Model.den_recordSet, $ds,*, $ls,*] $[$loc]?)
#require_macro unfoldDefs

/-- A step's goal, and the steps it cites, unfolded (of the definitions
given) and closed by `grind`. -/
syntax "tla" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| tla [$ls,*]) => `(tactic| (unfold_defs [$ls,*] at *; tla_close h))

set_option maxHeartbeats 9000000 in
theorem Cup_11 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Cup_11 { cur := s, nxt := t }) := by
  first | tla_bounded 2000000 (tla [«lookup_vars», «lookup_Finish», «lookup_CupNext»]) | sorry

set_option maxHeartbeats 9000000 in
theorem Cup_12 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Cup_12 { cur := s, nxt := t }) := by
  first | tla_bounded 2000000 (tla [«lookup_vars», «lookup_Finish»]) | sorry

set_option maxHeartbeats 9000000 in
theorem Cup_13 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Cup_13 { cur := s, nxt := t }) := by
  first | tla_bounded 2000000 (tla [«lookup_vars», «lookup_Finish»]) | sorry

theorem Cup_qed {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_Cup_11 : ∀ s t, M.holds (M.den (S M c) claim_Cup_11 { cur := s, nxt := t }))
    (h_Cup_12 : ∀ s t, M.holds (M.den (S M c) claim_Cup_12 { cur := s, nxt := t }))
    (h_Cup_13 : ∀ s t, M.holds (M.den (S M c) claim_Cup_13 { cur := s, nxt := t })) :
    ∀ b, M.holds (M.den (S M c) (.name "Init") (stepAt b 0)) →
      (∀ k, M.holds (M.den (S M c) (.op "[A]_" [.name "CupNext", .name "vars"]) (stepAt b k))) →
      (∀ u, (∀ m, M.holds (M.mem u (M.den (S M c) (.op
  "\\cup"
  [.name "Procs", .op "{}" [.int 0]]) m))) → M.WF (M.den (("p", .exp fun _ => u) :: S M c) (.op "Noop" [.name "p"])) (M.den (("p", .exp fun _ => u) :: S M c) (.name "vars")) b) →
      ∀ u, (∀ m, M.holds (M.mem u (M.den (S M c) (.op
  "\\cup"
  [.name "Procs", .op "{}" [.int 0]]) m))) → ∀ k, M.holds (M.den (("p", .exp fun _ => u) :: S M c) (.op "\\notin" [.name "p", .name "done"]) (stepAt b k)) → ∃ j, k ≤ j ∧ M.holds (M.den (("p", .exp fun _ => u) :: S M c) (.op "\\in" [.name "p", .name "done"]) (stepAt b j)) := by
  sorry

/-- Cup, of its steps, in the module's definitions. -/
theorem Cup_steps {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ b, M.holds (M.den (S M c) (.name "Init") (stepAt b 0)) →
      (∀ k, M.holds (M.den (S M c) (.op "[A]_" [.name "CupNext", .name "vars"]) (stepAt b k))) →
      (∀ u, (∀ m, M.holds (M.mem u (M.den (S M c) (.op
  "\\cup"
  [.name "Procs", .op "{}" [.int 0]]) m))) → M.WF (M.den (("p", .exp fun _ => u) :: S M c) (.op "Noop" [.name "p"])) (M.den (("p", .exp fun _ => u) :: S M c) (.name "vars")) b) →
      ∀ u, (∀ m, M.holds (M.mem u (M.den (S M c) (.op
  "\\cup"
  [.name "Procs", .op "{}" [.int 0]]) m))) → ∀ k, M.holds (M.den (("p", .exp fun _ => u) :: S M c) (.op "\\notin" [.name "p", .name "done"]) (stepAt b k)) → ∃ j, k ≤ j ∧ M.holds (M.den (("p", .exp fun _ => u) :: S M c) (.op "\\in" [.name "p", .name "done"]) (stepAt b j)) :=
  (Cup_qed M c h hA (Cup_11 M c h hA) (Cup_12 M c h hA) (Cup_13 M c h hA))

/-- Cup, in the module as written. -/
theorem Cup_holds {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ b, (Ltl.atom (sem M c (.name "Init")) true).Sat (stepI M) b →
      (ltlBox (sem M c (.op "[A]_" [.name "CupNext", .name "vars"]))).Sat (stepI M) b →
      (∀ u, (∀ m, M.holds (M.mem u (sem M c (.op
  "\\cup"
  [.name "Procs", .op "{}" [.int 0]]) m))) → (ltlWF M (M.den (("p", .exp fun _ => u) :: S M c) (.op "Noop" [.name "p"])) (M.den (("p", .exp fun _ => u) :: S M c) (.name "vars"))).Sat (stepI M) b) →
      ∀ u, (∀ m, M.holds (M.mem u (sem M c (.op
  "\\cup"
  [.name "Procs", .op "{}" [.int 0]]) m))) → (ltlLeadsTo (M.den (("p", .exp fun _ => u) :: S M c) (.op "\\notin" [.name "p", .name "done"])) (M.den (("p", .exp fun _ => u) :: S M c) (.op "\\in" [.name "p", .name "done"]))).Sat (stepI M) b := by
  rw [sem_eq M c (.name "Init") (by decide +kernel), sem_eq M c (.op "[A]_" [.name "CupNext", .name "vars"]) (by decide +kernel), sem_eq M c (.op
  "\\cup"
  [.name "Procs", .op "{}" [.int 0]]) (by decide +kernel)]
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
def temporals : List _root_.String := ["CupSpec", "Cup", "CrossSpec", "Cross", "RangeSpec", "Range", "FiltSpec", "Filt"]

theorem calm_world (Γ n states enabled) : CalmWorld (toLtlWorld Γ n states enabled) temporals :=
  calmWorld_of (D := D) (vars := ["done"]) (by rw [toLtlWorld_w]) (by decide +kernel)

/-- The scope `atomIn` reads an expression in, of this module, is `S`. -/
theorem sem_D {U : Type} (M : Model U) (c : Consts U) (e : Expr) : M.sem (κ M c) D e = M.den (S M c) e := by
  rw [Model.sem, scopeRec_flat D_later]
  rfl

/-- The operators' parameters and sets, as ref's `kindsOf` guesses them of
the module without its temporal definitions: `modOk?` checks them. -/
def fragKinds : Kinds :=
  { params := fun x => (([("Finish", [false]), ("Noop", [false])] : List (_root_.String × List Bool)).lookup x).getD []
    sets := fun x => ([] : List _root_.String).contains x
    recs := fun x => ([] : List _root_.String).contains x }

set_option maxRecDepth 8192 in
/-- Cup, of the formula `toLtl` writes of it in a context of the module's
definitions, its constants of any values `v`: each behavior satisfies it,
its atoms read as the checker's `atomIn` has them, the constants the same
values' (`constScope`, as `specSys`'s). -/
theorem Cup_spec {U : Type} (M : Model U) (h : M.Axioms) (ι : _root_.String → U)
    (v0 v1 : Val) (vs_CupAt1 : List Val) (n : _root_.Nat) (states : Option (List State))
    (enabled : Option (State → Env → Expr → Manyanlib.Ref.M Bool))
    (h_v_CupAt1 : (toLtlWorld [("Procs", v0), ("N", v1)] n states enabled).ev .empty [] (.op   "\\cup"   [.name "Procs", .op "{}" [.int 0]]) = .ok (.set vs_CupAt1))
    (hι : M.Fresh ι)
    (h_ok : modOk? fragKinds [("Procs", v0), ("N", v1)] (timeless temporals D) ["done"] [] [] = true)
    (h_set_CupAt1 : setE? fragKinds (opsOf (timeless temporals D) []) [] (.op   "\\cup"   [.name "Procs", .op "{}" [.int 0]]) = true)
    (h_ev_CupAt1 : (tie Oracle.exec (modWorld [("Procs", v0), ("N", v1)] (timeless temporals D) ["done"]) n).ev (.mk [] none true) [] (.op   "\\cup"   [.name "Procs", .op "{}" [.int 0]]) = .ok (.set vs_CupAt1)) :
    ∃ f, toLtl (toLtlWorld [("Procs", v0), ("N", v1)] n states enabled) [] true (.op
  "=>"
  [.name "CupSpec",
   .bind
     (.all)
     "p"
     (.op
       "\\cup"
       [.name "Procs", .op "{}" [.int 0]])
     (.op
       "~>"
       [.op
          "\\notin"
          [.name "p", .name "done"],
        .op
          "\\in"
          [.name "p", .name "done"]])]) 0 = .ok f ∧
      ∀ b : _root_.Nat → _root_.String → U, f.Sat (fun a => stepI M (M.atomIn ι (M.constScope ι [("Procs", v0), ("N", v1)]) D a.2 a.1)) b := by
  let c : Consts U := ⟨cOf M ι [("Procs", v0), ("N", v1)], fun _ _ => M.default⟩
  have hκ : M.constScope ι [("Procs", v0), ("N", v1)] = κ M c := by rw [constScope_eq (by simp)]; rfl
  rw [hκ]
  have calm_world := calm_world [("Procs", v0), ("N", v1)] n states enabled
  have hd : (toLtlWorld [("Procs", v0), ("N", v1)] n states enabled).w.defs = (modWorld [("Procs", v0), ("N", v1)] D ["done"]).defs := by rw [toLtlWorld_w]
  have lk : ∀ x v, (modWorld [("Procs", v0), ("N", v1)] D ["done"]).defs.lookup x = some v → (toLtlWorld [("Procs", v0), ("N", v1)] n states enabled).lookup [] x = some v :=
    fun x v h => by simp [Ctx.lookup, hd, h]
  have lk_none : ∀ x, (modWorld [("Procs", v0), ("N", v1)] D ["done"]).defs.lookup x = none → (toLtlWorld [("Procs", v0), ("N", v1)] n states enabled).lookup [] x = none :=
    fun x h => by simp [Ctx.lookup, hd, h]
  have nf : ∀ ρ e, (toLtlWorld [("Procs", v0), ("N", v1)] 0 none none).constLevel 100 ρ e = false → constBool (toLtlWorld [("Procs", v0), ("N", v1)] n states enabled) ρ e = none :=
    fun ρ e h => constBool_none (by rw [toLtlWorld_w, toLtlWorld_w]) (by rw [toLtlWorld_w, toLtlWorld_w]) h
  have hA : Assumed M c := trivial
  have hr : ∀ e, (∀ y, e = .op "ENABLED" [y] → enabledMarks y = none) → M.atomIn ι (κ M c) D [] e = M.den (S M c) e :=
    fun e he => (atomIn_reads e he).trans (sem_D M c e)
  have hS : M.scopeRec (κ M c ++ M.preludeScope) D = S M c := by
    rw [scopeRec_flat D_later]; rfl
  have hr_in : ∀ ρ e, (∀ y, e = .op "ENABLED" [y] → enabledMarks y = none) →
      M.atomIn ι (κ M c) D ρ e = M.den (M.constScope ι (vals ρ) ++ S M c) e :=
    fun ρ e he => by rw [atomIn_of_none he, semIn, hS]
  have lk_in : ∀ x w y, (y == x) = false → (modWorld [("Procs", v0), ("N", v1)] D ["done"]).defs.lookup y = none →
      (toLtlWorld [("Procs", v0), ("N", v1)] n states enabled).lookup [(x, .val w)] y = none :=
    fun x w y hy h => by simp [Ctx.lookup, List.lookup, hy, hd, h]
  have hA_CupAt1 : ∀ m, M.den (S M c) (.op   "\\cup"   [.name "Procs", .op "{}" [.int 0]]) m = M.ofVal ι (.set vs_CupAt1) :=
    fun m => by
      unfold S; rw [← hκ]
      exact den_set_of_ev (T := temporals) h hι h_ok (setE?_sound h_set_CupAt1) (by decide +kernel) (by decide +kernel) (by decide +kernel) h_ev_CupAt1 m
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
     (.op
       "\\cup"
       [.name "Procs", .op "{}" [.int 0]])
     (.op
       "WF_"
       [.name "vars",
        .op "Noop" [.name "p"]])]) (by decide +kernel) (by decide) (.inl (lk _ _ rfl)) (.left (by decide) (.right (by decide) (by decide +kernel) (.op (n := 0) (by decide)))))) (by decide)) (writes_name (temporal_hot calm_world (.name (d := .op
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
     (.op
       "\\cup"
       [.name "Procs", .op "{}" [.int 0]])
     (.op
       "WF_"
       [.name "vars",
        .op "Noop" [.name "p"]])]) (by decide +kernel) (by decide) (.inl (lk _ _ rfl)) (.left (by decide) (.right (by decide) (by decide +kernel) (.op (n := 0) (by decide))))) (by decide)) (.inl (lk _ _ rfl)) (writes_and (temporal_hot calm_world (.left (by decide) (.right (by decide) (by decide +kernel) (.op (n := 0) (by decide)))) (by decide)) (writes_and (temporal_hot calm_world (.right (by decide) (by decide +kernel) (.op (n := 0) (by decide))) (by decide)) (writes_atom (temporal_calm calm_world (by decide +kernel) 64) (reads_of_atom (nf _ _ (by with_unfolding_all rfl)) (hr _ (fun _ h => by simp at h)))) (writes_box (temporal_calm calm_world (by decide +kernel) 64) (reads_of_atom (nf _ _ (by with_unfolding_all rfl)) (hr _ (fun _ h => by simp at h))))) (writes_all (x := "p") (s := .op
  "\\cup"
  [.name "Procs", .op "{}" [.int 0]]) h_v_CupAt1 (temporal_all calm_world (by decide +kernel) (by decide) 64) (fun w _ => writes_wf_den (Δ := ("p", .exp fun _ => M.ofVal ι w) :: S M c) (S_none M c "ENABLED" (by decide +kernel)) (S_none M c "<<A>>_" (by decide +kernel)) (hr_in [("p", .val w)]) rfl rfl (lk_in "p" w "ENABLED" rfl rfl) (lk_in "p" w "<<A>>_" rfl rfl))))) (writes_all (x := "p") (s := .op
  "\\cup"
  [.name "Procs", .op "{}" [.int 0]]) h_v_CupAt1 (temporal_all calm_world (by decide +kernel) (by decide) 64) (fun w _ => writes_leadsTo (temporal_calm_values calm_world (Temporal.values_cons Temporal.values_nil _ _) (by decide +kernel) 64) (temporal_calm_values calm_world (Temporal.values_cons Temporal.values_nil _ _) (by decide +kernel) 64) (reads_of_atom (nf _ _ (by with_unfolding_all rfl)) (hr_in _ _ (fun _ h => by simp at h))) (reads_of_atom (nf _ _ (by with_unfolding_all rfl)) (hr_in _ _ (fun _ h => by simp at h))))))
    (by decide) (fun b ⟨⟨H0, Hb⟩, F0⟩ => fun w hw => leadsTo_sat.2 ((forall_set h ι hA_CupAt1 _).2 (Cup_steps M c h hA b (atom_sat.1 H0) (box_sat.1 Hb) ((forall_set h ι hA_CupAt1 _).1 (fun w hw => wf_sat.1 (F0 w hw)))) w hw))

set_option maxHeartbeats 9000000 in
theorem Cross_11 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Cross_11 { cur := s, nxt := t }) := by
  first | tla_bounded 2000000 (tla [«lookup_vars», «lookup_Finish», «lookup_CrossNext»]) | sorry

set_option maxHeartbeats 9000000 in
theorem Cross_12 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Cross_12 { cur := s, nxt := t }) := by
  first | tla_bounded 2000000 (tla [«lookup_vars», «lookup_Finish»]) | sorry

set_option maxHeartbeats 9000000 in
theorem Cross_13 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Cross_13 { cur := s, nxt := t }) := by
  first | tla_bounded 2000000 (tla [«lookup_vars», «lookup_Finish»]) | sorry

theorem Cross_qed {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_Cross_11 : ∀ s t, M.holds (M.den (S M c) claim_Cross_11 { cur := s, nxt := t }))
    (h_Cross_12 : ∀ s t, M.holds (M.den (S M c) claim_Cross_12 { cur := s, nxt := t }))
    (h_Cross_13 : ∀ s t, M.holds (M.den (S M c) claim_Cross_13 { cur := s, nxt := t })) :
    ∀ b, M.holds (M.den (S M c) (.name "Init") (stepAt b 0)) →
      (∀ k, M.holds (M.den (S M c) (.op "[A]_" [.name "CrossNext", .name "vars"]) (stepAt b k))) →
      (∀ u, (∀ m, M.holds (M.mem u (M.den (S M c) (.op "\\X" [.name "Procs", .name "Procs"]) m))) → M.WF (M.den (("p", .exp fun _ => u) :: S M c) (.op "Noop" [.name "p"])) (M.den (("p", .exp fun _ => u) :: S M c) (.name "vars")) b) →
      ∀ u, (∀ m, M.holds (M.mem u (M.den (S M c) (.op "\\X" [.name "Procs", .name "Procs"]) m))) → ∀ k, M.holds (M.den (("p", .exp fun _ => u) :: S M c) (.op "\\notin" [.name "p", .name "done"]) (stepAt b k)) → ∃ j, k ≤ j ∧ M.holds (M.den (("p", .exp fun _ => u) :: S M c) (.op "\\in" [.name "p", .name "done"]) (stepAt b j)) := by
  sorry

/-- Cross, of its steps, in the module's definitions. -/
theorem Cross_steps {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ b, M.holds (M.den (S M c) (.name "Init") (stepAt b 0)) →
      (∀ k, M.holds (M.den (S M c) (.op "[A]_" [.name "CrossNext", .name "vars"]) (stepAt b k))) →
      (∀ u, (∀ m, M.holds (M.mem u (M.den (S M c) (.op "\\X" [.name "Procs", .name "Procs"]) m))) → M.WF (M.den (("p", .exp fun _ => u) :: S M c) (.op "Noop" [.name "p"])) (M.den (("p", .exp fun _ => u) :: S M c) (.name "vars")) b) →
      ∀ u, (∀ m, M.holds (M.mem u (M.den (S M c) (.op "\\X" [.name "Procs", .name "Procs"]) m))) → ∀ k, M.holds (M.den (("p", .exp fun _ => u) :: S M c) (.op "\\notin" [.name "p", .name "done"]) (stepAt b k)) → ∃ j, k ≤ j ∧ M.holds (M.den (("p", .exp fun _ => u) :: S M c) (.op "\\in" [.name "p", .name "done"]) (stepAt b j)) :=
  (Cross_qed M c h hA (Cross_11 M c h hA) (Cross_12 M c h hA) (Cross_13 M c h hA))

/-- Cross, in the module as written. -/
theorem Cross_holds {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ b, (Ltl.atom (sem M c (.name "Init")) true).Sat (stepI M) b →
      (ltlBox (sem M c (.op "[A]_" [.name "CrossNext", .name "vars"]))).Sat (stepI M) b →
      (∀ u, (∀ m, M.holds (M.mem u (sem M c (.op "\\X" [.name "Procs", .name "Procs"]) m))) → (ltlWF M (M.den (("p", .exp fun _ => u) :: S M c) (.op "Noop" [.name "p"])) (M.den (("p", .exp fun _ => u) :: S M c) (.name "vars"))).Sat (stepI M) b) →
      ∀ u, (∀ m, M.holds (M.mem u (sem M c (.op "\\X" [.name "Procs", .name "Procs"]) m))) → (ltlLeadsTo (M.den (("p", .exp fun _ => u) :: S M c) (.op "\\notin" [.name "p", .name "done"])) (M.den (("p", .exp fun _ => u) :: S M c) (.op "\\in" [.name "p", .name "done"]))).Sat (stepI M) b := by
  rw [sem_eq M c (.name "Init") (by decide +kernel), sem_eq M c (.op "[A]_" [.name "CrossNext", .name "vars"]) (by decide +kernel), sem_eq M c (.op "\\X" [.name "Procs", .name "Procs"]) (by decide +kernel)]
  simpa only [atom_sat, box_sat, wf_sat, sf_sat, leadsTo_sat, and_sat] using Cross_steps M c h hA

set_option maxRecDepth 8192 in
/-- Cross, of the formula `toLtl` writes of it in a context of the module's
definitions, its constants of any values `v`: each behavior satisfies it,
its atoms read as the checker's `atomIn` has them, the constants the same
values' (`constScope`, as `specSys`'s). -/
theorem Cross_spec {U : Type} (M : Model U) (h : M.Axioms) (ι : _root_.String → U)
    (v0 v1 : Val) (vs_CrossAt1 : List Val) (n : _root_.Nat) (states : Option (List State))
    (enabled : Option (State → Env → Expr → Manyanlib.Ref.M Bool))
    (h_v_CrossAt1 : (toLtlWorld [("Procs", v0), ("N", v1)] n states enabled).ev .empty [] (.op "\\X" [.name "Procs", .name "Procs"]) = .ok (.set vs_CrossAt1))
    (hι : M.Fresh ι)
    (h_ok : modOk? fragKinds [("Procs", v0), ("N", v1)] (timeless temporals D) ["done"] [] [] = true)
    (h_set_CrossAt1 : setE? fragKinds (opsOf (timeless temporals D) []) [] (.op "\\X" [.name "Procs", .name "Procs"]) = true)
    (h_ev_CrossAt1 : (tie Oracle.exec (modWorld [("Procs", v0), ("N", v1)] (timeless temporals D) ["done"]) n).ev (.mk [] none true) [] (.op "\\X" [.name "Procs", .name "Procs"]) = .ok (.set vs_CrossAt1)) :
    ∃ f, toLtl (toLtlWorld [("Procs", v0), ("N", v1)] n states enabled) [] true (.op
  "=>"
  [.name "CrossSpec",
   .bind
     (.all)
     "p"
     (.op
       "\\X"
       [.name "Procs", .name "Procs"])
     (.op
       "~>"
       [.op
          "\\notin"
          [.name "p", .name "done"],
        .op
          "\\in"
          [.name "p", .name "done"]])]) 0 = .ok f ∧
      ∀ b : _root_.Nat → _root_.String → U, f.Sat (fun a => stepI M (M.atomIn ι (M.constScope ι [("Procs", v0), ("N", v1)]) D a.2 a.1)) b := by
  let c : Consts U := ⟨cOf M ι [("Procs", v0), ("N", v1)], fun _ _ => M.default⟩
  have hκ : M.constScope ι [("Procs", v0), ("N", v1)] = κ M c := by rw [constScope_eq (by simp)]; rfl
  rw [hκ]
  have calm_world := calm_world [("Procs", v0), ("N", v1)] n states enabled
  have hd : (toLtlWorld [("Procs", v0), ("N", v1)] n states enabled).w.defs = (modWorld [("Procs", v0), ("N", v1)] D ["done"]).defs := by rw [toLtlWorld_w]
  have lk : ∀ x v, (modWorld [("Procs", v0), ("N", v1)] D ["done"]).defs.lookup x = some v → (toLtlWorld [("Procs", v0), ("N", v1)] n states enabled).lookup [] x = some v :=
    fun x v h => by simp [Ctx.lookup, hd, h]
  have lk_none : ∀ x, (modWorld [("Procs", v0), ("N", v1)] D ["done"]).defs.lookup x = none → (toLtlWorld [("Procs", v0), ("N", v1)] n states enabled).lookup [] x = none :=
    fun x h => by simp [Ctx.lookup, hd, h]
  have nf : ∀ ρ e, (toLtlWorld [("Procs", v0), ("N", v1)] 0 none none).constLevel 100 ρ e = false → constBool (toLtlWorld [("Procs", v0), ("N", v1)] n states enabled) ρ e = none :=
    fun ρ e h => constBool_none (by rw [toLtlWorld_w, toLtlWorld_w]) (by rw [toLtlWorld_w, toLtlWorld_w]) h
  have hA : Assumed M c := trivial
  have hr : ∀ e, (∀ y, e = .op "ENABLED" [y] → enabledMarks y = none) → M.atomIn ι (κ M c) D [] e = M.den (S M c) e :=
    fun e he => (atomIn_reads e he).trans (sem_D M c e)
  have hS : M.scopeRec (κ M c ++ M.preludeScope) D = S M c := by
    rw [scopeRec_flat D_later]; rfl
  have hr_in : ∀ ρ e, (∀ y, e = .op "ENABLED" [y] → enabledMarks y = none) →
      M.atomIn ι (κ M c) D ρ e = M.den (M.constScope ι (vals ρ) ++ S M c) e :=
    fun ρ e he => by rw [atomIn_of_none he, semIn, hS]
  have lk_in : ∀ x w y, (y == x) = false → (modWorld [("Procs", v0), ("N", v1)] D ["done"]).defs.lookup y = none →
      (toLtlWorld [("Procs", v0), ("N", v1)] n states enabled).lookup [(x, .val w)] y = none :=
    fun x w y hy h => by simp [Ctx.lookup, List.lookup, hy, hd, h]
  have hA_CrossAt1 : ∀ m, M.den (S M c) (.op "\\X" [.name "Procs", .name "Procs"]) m = M.ofVal ι (.set vs_CrossAt1) :=
    fun m => by
      unfold S; rw [← hκ]
      exact den_set_of_ev (T := temporals) h hι h_ok (setE?_sound h_set_CrossAt1) (by decide +kernel) (by decide +kernel) (by decide +kernel) h_ev_CrossAt1 m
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
     (.op
       "\\X"
       [.name "Procs", .name "Procs"])
     (.op
       "WF_"
       [.name "vars",
        .op "Noop" [.name "p"]])]) (by decide +kernel) (by decide) (.inl (lk _ _ rfl)) (.left (by decide) (.right (by decide) (by decide +kernel) (.op (n := 0) (by decide)))))) (by decide)) (writes_name (temporal_hot calm_world (.name (d := .op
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
     (.op
       "\\X"
       [.name "Procs", .name "Procs"])
     (.op
       "WF_"
       [.name "vars",
        .op "Noop" [.name "p"]])]) (by decide +kernel) (by decide) (.inl (lk _ _ rfl)) (.left (by decide) (.right (by decide) (by decide +kernel) (.op (n := 0) (by decide))))) (by decide)) (.inl (lk _ _ rfl)) (writes_and (temporal_hot calm_world (.left (by decide) (.right (by decide) (by decide +kernel) (.op (n := 0) (by decide)))) (by decide)) (writes_and (temporal_hot calm_world (.right (by decide) (by decide +kernel) (.op (n := 0) (by decide))) (by decide)) (writes_atom (temporal_calm calm_world (by decide +kernel) 64) (reads_of_atom (nf _ _ (by with_unfolding_all rfl)) (hr _ (fun _ h => by simp at h)))) (writes_box (temporal_calm calm_world (by decide +kernel) 64) (reads_of_atom (nf _ _ (by with_unfolding_all rfl)) (hr _ (fun _ h => by simp at h))))) (writes_all (x := "p") (s := .op "\\X" [.name "Procs", .name "Procs"]) h_v_CrossAt1 (temporal_all calm_world (by decide +kernel) (by decide) 64) (fun w _ => writes_wf_den (Δ := ("p", .exp fun _ => M.ofVal ι w) :: S M c) (S_none M c "ENABLED" (by decide +kernel)) (S_none M c "<<A>>_" (by decide +kernel)) (hr_in [("p", .val w)]) rfl rfl (lk_in "p" w "ENABLED" rfl rfl) (lk_in "p" w "<<A>>_" rfl rfl))))) (writes_all (x := "p") (s := .op "\\X" [.name "Procs", .name "Procs"]) h_v_CrossAt1 (temporal_all calm_world (by decide +kernel) (by decide) 64) (fun w _ => writes_leadsTo (temporal_calm_values calm_world (Temporal.values_cons Temporal.values_nil _ _) (by decide +kernel) 64) (temporal_calm_values calm_world (Temporal.values_cons Temporal.values_nil _ _) (by decide +kernel) 64) (reads_of_atom (nf _ _ (by with_unfolding_all rfl)) (hr_in _ _ (fun _ h => by simp at h))) (reads_of_atom (nf _ _ (by with_unfolding_all rfl)) (hr_in _ _ (fun _ h => by simp at h))))))
    (by decide) (fun b ⟨⟨H0, Hb⟩, F0⟩ => fun w hw => leadsTo_sat.2 ((forall_set h ι hA_CrossAt1 _).2 (Cross_steps M c h hA b (atom_sat.1 H0) (box_sat.1 Hb) ((forall_set h ι hA_CrossAt1 _).1 (fun w hw => wf_sat.1 (F0 w hw)))) w hw))

set_option maxHeartbeats 9000000 in
theorem Range_11 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Range_11 { cur := s, nxt := t }) := by
  first | tla_bounded 2000000 (tla [«lookup_vars», «lookup_Finish», «lookup_RangeNext»]) | sorry

set_option maxHeartbeats 9000000 in
theorem Range_12 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Range_12 { cur := s, nxt := t }) := by
  first | tla_bounded 2000000 (tla [«lookup_vars», «lookup_Finish»]) | sorry

set_option maxHeartbeats 9000000 in
theorem Range_13 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Range_13 { cur := s, nxt := t }) := by
  first | tla_bounded 2000000 (tla [«lookup_vars», «lookup_Finish»]) | sorry

theorem Range_qed {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_Range_11 : ∀ s t, M.holds (M.den (S M c) claim_Range_11 { cur := s, nxt := t }))
    (h_Range_12 : ∀ s t, M.holds (M.den (S M c) claim_Range_12 { cur := s, nxt := t }))
    (h_Range_13 : ∀ s t, M.holds (M.den (S M c) claim_Range_13 { cur := s, nxt := t })) :
    ∀ b, M.holds (M.den (S M c) (.name "Init") (stepAt b 0)) →
      (∀ k, M.holds (M.den (S M c) (.op "[A]_" [.name "RangeNext", .name "vars"]) (stepAt b k))) →
      (∀ u, (∀ m, M.holds (M.mem u (M.den (S M c) (.op ".." [.int 1, .name "N"]) m))) → M.WF (M.den (("p", .exp fun _ => u) :: S M c) (.op "Noop" [.name "p"])) (M.den (("p", .exp fun _ => u) :: S M c) (.name "vars")) b) →
      ∀ u, (∀ m, M.holds (M.mem u (M.den (S M c) (.op ".." [.int 1, .name "N"]) m))) → ∀ k, M.holds (M.den (("p", .exp fun _ => u) :: S M c) (.op "\\notin" [.name "p", .name "done"]) (stepAt b k)) → ∃ j, k ≤ j ∧ M.holds (M.den (("p", .exp fun _ => u) :: S M c) (.op "\\in" [.name "p", .name "done"]) (stepAt b j)) := by
  sorry

/-- Range, of its steps, in the module's definitions. -/
theorem Range_steps {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ b, M.holds (M.den (S M c) (.name "Init") (stepAt b 0)) →
      (∀ k, M.holds (M.den (S M c) (.op "[A]_" [.name "RangeNext", .name "vars"]) (stepAt b k))) →
      (∀ u, (∀ m, M.holds (M.mem u (M.den (S M c) (.op ".." [.int 1, .name "N"]) m))) → M.WF (M.den (("p", .exp fun _ => u) :: S M c) (.op "Noop" [.name "p"])) (M.den (("p", .exp fun _ => u) :: S M c) (.name "vars")) b) →
      ∀ u, (∀ m, M.holds (M.mem u (M.den (S M c) (.op ".." [.int 1, .name "N"]) m))) → ∀ k, M.holds (M.den (("p", .exp fun _ => u) :: S M c) (.op "\\notin" [.name "p", .name "done"]) (stepAt b k)) → ∃ j, k ≤ j ∧ M.holds (M.den (("p", .exp fun _ => u) :: S M c) (.op "\\in" [.name "p", .name "done"]) (stepAt b j)) :=
  (Range_qed M c h hA (Range_11 M c h hA) (Range_12 M c h hA) (Range_13 M c h hA))

/-- Range, in the module as written. -/
theorem Range_holds {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ b, (Ltl.atom (sem M c (.name "Init")) true).Sat (stepI M) b →
      (ltlBox (sem M c (.op "[A]_" [.name "RangeNext", .name "vars"]))).Sat (stepI M) b →
      (∀ u, (∀ m, M.holds (M.mem u (sem M c (.op ".." [.int 1, .name "N"]) m))) → (ltlWF M (M.den (("p", .exp fun _ => u) :: S M c) (.op "Noop" [.name "p"])) (M.den (("p", .exp fun _ => u) :: S M c) (.name "vars"))).Sat (stepI M) b) →
      ∀ u, (∀ m, M.holds (M.mem u (sem M c (.op ".." [.int 1, .name "N"]) m))) → (ltlLeadsTo (M.den (("p", .exp fun _ => u) :: S M c) (.op "\\notin" [.name "p", .name "done"])) (M.den (("p", .exp fun _ => u) :: S M c) (.op "\\in" [.name "p", .name "done"]))).Sat (stepI M) b := by
  rw [sem_eq M c (.name "Init") (by decide +kernel), sem_eq M c (.op "[A]_" [.name "RangeNext", .name "vars"]) (by decide +kernel), sem_eq M c (.op ".." [.int 1, .name "N"]) (by decide +kernel)]
  simpa only [atom_sat, box_sat, wf_sat, sf_sat, leadsTo_sat, and_sat] using Range_steps M c h hA

set_option maxRecDepth 8192 in
/-- Range, of the formula `toLtl` writes of it in a context of the module's
definitions, its constants of any values `v`: each behavior satisfies it,
its atoms read as the checker's `atomIn` has them, the constants the same
values' (`constScope`, as `specSys`'s). -/
theorem Range_spec {U : Type} (M : Model U) (h : M.Axioms) (ι : _root_.String → U)
    (v0 v1 : Val) (vs_RangeAt1 : List Val) (n : _root_.Nat) (states : Option (List State))
    (enabled : Option (State → Env → Expr → Manyanlib.Ref.M Bool))
    (h_v_RangeAt1 : (toLtlWorld [("Procs", v0), ("N", v1)] n states enabled).ev .empty [] (.op ".." [.int 1, .name "N"]) = .ok (.set vs_RangeAt1))
    (hι : M.Fresh ι)
    (h_ok : modOk? fragKinds [("Procs", v0), ("N", v1)] (timeless temporals D) ["done"] [] [] = true)
    (h_set_RangeAt1 : setE? fragKinds (opsOf (timeless temporals D) []) [] (.op ".." [.int 1, .name "N"]) = true)
    (h_ev_RangeAt1 : (tie Oracle.exec (modWorld [("Procs", v0), ("N", v1)] (timeless temporals D) ["done"]) n).ev (.mk [] none true) [] (.op ".." [.int 1, .name "N"]) = .ok (.set vs_RangeAt1)) :
    ∃ f, toLtl (toLtlWorld [("Procs", v0), ("N", v1)] n states enabled) [] true (.op
  "=>"
  [.name "RangeSpec",
   .bind
     (.all)
     "p"
     (.op ".." [.int 1, .name "N"])
     (.op
       "~>"
       [.op
          "\\notin"
          [.name "p", .name "done"],
        .op
          "\\in"
          [.name "p", .name "done"]])]) 0 = .ok f ∧
      ∀ b : _root_.Nat → _root_.String → U, f.Sat (fun a => stepI M (M.atomIn ι (M.constScope ι [("Procs", v0), ("N", v1)]) D a.2 a.1)) b := by
  let c : Consts U := ⟨cOf M ι [("Procs", v0), ("N", v1)], fun _ _ => M.default⟩
  have hκ : M.constScope ι [("Procs", v0), ("N", v1)] = κ M c := by rw [constScope_eq (by simp)]; rfl
  rw [hκ]
  have calm_world := calm_world [("Procs", v0), ("N", v1)] n states enabled
  have hd : (toLtlWorld [("Procs", v0), ("N", v1)] n states enabled).w.defs = (modWorld [("Procs", v0), ("N", v1)] D ["done"]).defs := by rw [toLtlWorld_w]
  have lk : ∀ x v, (modWorld [("Procs", v0), ("N", v1)] D ["done"]).defs.lookup x = some v → (toLtlWorld [("Procs", v0), ("N", v1)] n states enabled).lookup [] x = some v :=
    fun x v h => by simp [Ctx.lookup, hd, h]
  have lk_none : ∀ x, (modWorld [("Procs", v0), ("N", v1)] D ["done"]).defs.lookup x = none → (toLtlWorld [("Procs", v0), ("N", v1)] n states enabled).lookup [] x = none :=
    fun x h => by simp [Ctx.lookup, hd, h]
  have nf : ∀ ρ e, (toLtlWorld [("Procs", v0), ("N", v1)] 0 none none).constLevel 100 ρ e = false → constBool (toLtlWorld [("Procs", v0), ("N", v1)] n states enabled) ρ e = none :=
    fun ρ e h => constBool_none (by rw [toLtlWorld_w, toLtlWorld_w]) (by rw [toLtlWorld_w, toLtlWorld_w]) h
  have hA : Assumed M c := trivial
  have hr : ∀ e, (∀ y, e = .op "ENABLED" [y] → enabledMarks y = none) → M.atomIn ι (κ M c) D [] e = M.den (S M c) e :=
    fun e he => (atomIn_reads e he).trans (sem_D M c e)
  have hS : M.scopeRec (κ M c ++ M.preludeScope) D = S M c := by
    rw [scopeRec_flat D_later]; rfl
  have hr_in : ∀ ρ e, (∀ y, e = .op "ENABLED" [y] → enabledMarks y = none) →
      M.atomIn ι (κ M c) D ρ e = M.den (M.constScope ι (vals ρ) ++ S M c) e :=
    fun ρ e he => by rw [atomIn_of_none he, semIn, hS]
  have lk_in : ∀ x w y, (y == x) = false → (modWorld [("Procs", v0), ("N", v1)] D ["done"]).defs.lookup y = none →
      (toLtlWorld [("Procs", v0), ("N", v1)] n states enabled).lookup [(x, .val w)] y = none :=
    fun x w y hy h => by simp [Ctx.lookup, List.lookup, hy, hd, h]
  have hA_RangeAt1 : ∀ m, M.den (S M c) (.op ".." [.int 1, .name "N"]) m = M.ofVal ι (.set vs_RangeAt1) :=
    fun m => by
      unfold S; rw [← hκ]
      exact den_set_of_ev (T := temporals) h hι h_ok (setE?_sound h_set_RangeAt1) (by decide +kernel) (by decide +kernel) (by decide +kernel) h_ev_RangeAt1 m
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
           [.name "RangeNext", .name "vars"]]],
   .bind
     (.all)
     "p"
     (.op ".." [.int 1, .name "N"])
     (.op
       "WF_"
       [.name "vars",
        .op "Noop" [.name "p"]])]) (by decide +kernel) (by decide) (.inl (lk _ _ rfl)) (.left (by decide) (.right (by decide) (by decide +kernel) (.op (n := 0) (by decide)))))) (by decide)) (writes_name (temporal_hot calm_world (.name (d := .op
  "/\\"
  [.op
     "/\\"
     [.name "Init",
      .op
        "[]"
        [.op
           "[A]_"
           [.name "RangeNext", .name "vars"]]],
   .bind
     (.all)
     "p"
     (.op ".." [.int 1, .name "N"])
     (.op
       "WF_"
       [.name "vars",
        .op "Noop" [.name "p"]])]) (by decide +kernel) (by decide) (.inl (lk _ _ rfl)) (.left (by decide) (.right (by decide) (by decide +kernel) (.op (n := 0) (by decide))))) (by decide)) (.inl (lk _ _ rfl)) (writes_and (temporal_hot calm_world (.left (by decide) (.right (by decide) (by decide +kernel) (.op (n := 0) (by decide)))) (by decide)) (writes_and (temporal_hot calm_world (.right (by decide) (by decide +kernel) (.op (n := 0) (by decide))) (by decide)) (writes_atom (temporal_calm calm_world (by decide +kernel) 64) (reads_of_atom (nf _ _ (by with_unfolding_all rfl)) (hr _ (fun _ h => by simp at h)))) (writes_box (temporal_calm calm_world (by decide +kernel) 64) (reads_of_atom (nf _ _ (by with_unfolding_all rfl)) (hr _ (fun _ h => by simp at h))))) (writes_all (x := "p") (s := .op ".." [.int 1, .name "N"]) h_v_RangeAt1 (temporal_all calm_world (by decide +kernel) (by decide) 64) (fun w _ => writes_wf_den (Δ := ("p", .exp fun _ => M.ofVal ι w) :: S M c) (S_none M c "ENABLED" (by decide +kernel)) (S_none M c "<<A>>_" (by decide +kernel)) (hr_in [("p", .val w)]) rfl rfl (lk_in "p" w "ENABLED" rfl rfl) (lk_in "p" w "<<A>>_" rfl rfl))))) (writes_all (x := "p") (s := .op ".." [.int 1, .name "N"]) h_v_RangeAt1 (temporal_all calm_world (by decide +kernel) (by decide) 64) (fun w _ => writes_leadsTo (temporal_calm_values calm_world (Temporal.values_cons Temporal.values_nil _ _) (by decide +kernel) 64) (temporal_calm_values calm_world (Temporal.values_cons Temporal.values_nil _ _) (by decide +kernel) 64) (reads_of_atom (nf _ _ (by with_unfolding_all rfl)) (hr_in _ _ (fun _ h => by simp at h))) (reads_of_atom (nf _ _ (by with_unfolding_all rfl)) (hr_in _ _ (fun _ h => by simp at h))))))
    (by decide) (fun b ⟨⟨H0, Hb⟩, F0⟩ => fun w hw => leadsTo_sat.2 ((forall_set h ι hA_RangeAt1 _).2 (Range_steps M c h hA b (atom_sat.1 H0) (box_sat.1 Hb) ((forall_set h ι hA_RangeAt1 _).1 (fun w hw => wf_sat.1 (F0 w hw)))) w hw))

set_option maxHeartbeats 9000000 in
theorem Filt_11 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Filt_11 { cur := s, nxt := t }) := by
  first | tla_bounded 2000000 (tla [«lookup_vars», «lookup_Finish», «lookup_FiltNext»]) | sorry

set_option maxHeartbeats 9000000 in
theorem Filt_12 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Filt_12 { cur := s, nxt := t }) := by
  first | tla_bounded 2000000 (tla [«lookup_vars», «lookup_Finish»]) | sorry

set_option maxHeartbeats 9000000 in
theorem Filt_13 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Filt_13 { cur := s, nxt := t }) := by
  first | tla_bounded 2000000 (tla [«lookup_vars», «lookup_Finish»]) | sorry

theorem Filt_qed {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_Filt_11 : ∀ s t, M.holds (M.den (S M c) claim_Filt_11 { cur := s, nxt := t }))
    (h_Filt_12 : ∀ s t, M.holds (M.den (S M c) claim_Filt_12 { cur := s, nxt := t }))
    (h_Filt_13 : ∀ s t, M.holds (M.den (S M c) claim_Filt_13 { cur := s, nxt := t })) :
    ∀ b, M.holds (M.den (S M c) (.name "Init") (stepAt b 0)) →
      (∀ k, M.holds (M.den (S M c) (.op "[A]_" [.name "FiltNext", .name "vars"]) (stepAt b k))) →
      (∀ u, (∀ m, M.holds (M.mem u (M.den (S M c) (.bind
  (.filter)
  "q"
  (.name "Procs")
  (.op "#" [.name "q", .int 0])) m))) → M.WF (M.den (("p", .exp fun _ => u) :: S M c) (.op "Noop" [.name "p"])) (M.den (("p", .exp fun _ => u) :: S M c) (.name "vars")) b) →
      ∀ u, (∀ m, M.holds (M.mem u (M.den (S M c) (.bind
  (.filter)
  "q"
  (.name "Procs")
  (.op "#" [.name "q", .int 0])) m))) → ∀ k, M.holds (M.den (("p", .exp fun _ => u) :: S M c) (.op "\\notin" [.name "p", .name "done"]) (stepAt b k)) → ∃ j, k ≤ j ∧ M.holds (M.den (("p", .exp fun _ => u) :: S M c) (.op "\\in" [.name "p", .name "done"]) (stepAt b j)) := by
  sorry

/-- Filt, of its steps, in the module's definitions. -/
theorem Filt_steps {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ b, M.holds (M.den (S M c) (.name "Init") (stepAt b 0)) →
      (∀ k, M.holds (M.den (S M c) (.op "[A]_" [.name "FiltNext", .name "vars"]) (stepAt b k))) →
      (∀ u, (∀ m, M.holds (M.mem u (M.den (S M c) (.bind
  (.filter)
  "q"
  (.name "Procs")
  (.op "#" [.name "q", .int 0])) m))) → M.WF (M.den (("p", .exp fun _ => u) :: S M c) (.op "Noop" [.name "p"])) (M.den (("p", .exp fun _ => u) :: S M c) (.name "vars")) b) →
      ∀ u, (∀ m, M.holds (M.mem u (M.den (S M c) (.bind
  (.filter)
  "q"
  (.name "Procs")
  (.op "#" [.name "q", .int 0])) m))) → ∀ k, M.holds (M.den (("p", .exp fun _ => u) :: S M c) (.op "\\notin" [.name "p", .name "done"]) (stepAt b k)) → ∃ j, k ≤ j ∧ M.holds (M.den (("p", .exp fun _ => u) :: S M c) (.op "\\in" [.name "p", .name "done"]) (stepAt b j)) :=
  (Filt_qed M c h hA (Filt_11 M c h hA) (Filt_12 M c h hA) (Filt_13 M c h hA))

/-- Filt, in the module as written. -/
theorem Filt_holds {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ b, (Ltl.atom (sem M c (.name "Init")) true).Sat (stepI M) b →
      (ltlBox (sem M c (.op "[A]_" [.name "FiltNext", .name "vars"]))).Sat (stepI M) b →
      (∀ u, (∀ m, M.holds (M.mem u (sem M c (.bind
  (.filter)
  "q"
  (.name "Procs")
  (.op "#" [.name "q", .int 0])) m))) → (ltlWF M (M.den (("p", .exp fun _ => u) :: S M c) (.op "Noop" [.name "p"])) (M.den (("p", .exp fun _ => u) :: S M c) (.name "vars"))).Sat (stepI M) b) →
      ∀ u, (∀ m, M.holds (M.mem u (sem M c (.bind
  (.filter)
  "q"
  (.name "Procs")
  (.op "#" [.name "q", .int 0])) m))) → (ltlLeadsTo (M.den (("p", .exp fun _ => u) :: S M c) (.op "\\notin" [.name "p", .name "done"])) (M.den (("p", .exp fun _ => u) :: S M c) (.op "\\in" [.name "p", .name "done"]))).Sat (stepI M) b := by
  rw [sem_eq M c (.name "Init") (by decide +kernel), sem_eq M c (.op "[A]_" [.name "FiltNext", .name "vars"]) (by decide +kernel), sem_eq M c (.bind
  (.filter)
  "q"
  (.name "Procs")
  (.op "#" [.name "q", .int 0])) (by decide +kernel)]
  simpa only [atom_sat, box_sat, wf_sat, sf_sat, leadsTo_sat, and_sat] using Filt_steps M c h hA

set_option maxRecDepth 8192 in
/-- Filt, of the formula `toLtl` writes of it in a context of the module's
definitions, its constants of any values `v`: each behavior satisfies it,
its atoms read as the checker's `atomIn` has them, the constants the same
values' (`constScope`, as `specSys`'s). -/
theorem Filt_spec {U : Type} (M : Model U) (h : M.Axioms) (ι : _root_.String → U)
    (v0 v1 : Val) (vs_FiltAt1 : List Val) (n : _root_.Nat) (states : Option (List State))
    (enabled : Option (State → Env → Expr → Manyanlib.Ref.M Bool))
    (h_v_FiltAt1 : (toLtlWorld [("Procs", v0), ("N", v1)] n states enabled).ev .empty [] (.bind   (.filter)   "q"   (.name "Procs")   (.op "#" [.name "q", .int 0])) = .ok (.set vs_FiltAt1))
    (hι : M.Fresh ι)
    (h_ok : modOk? fragKinds [("Procs", v0), ("N", v1)] (timeless temporals D) ["done"] [] [] = true)
    (h_set_FiltAt1 : setE? fragKinds (opsOf (timeless temporals D) []) [] (.bind   (.filter)   "q"   (.name "Procs")   (.op "#" [.name "q", .int 0])) = true)
    (h_ev_FiltAt1 : (tie Oracle.exec (modWorld [("Procs", v0), ("N", v1)] (timeless temporals D) ["done"]) n).ev (.mk [] none true) [] (.bind   (.filter)   "q"   (.name "Procs")   (.op "#" [.name "q", .int 0])) = .ok (.set vs_FiltAt1)) :
    ∃ f, toLtl (toLtlWorld [("Procs", v0), ("N", v1)] n states enabled) [] true (.op
  "=>"
  [.name "FiltSpec",
   .bind
     (.all)
     "p"
     (.bind
       (.filter)
       "q"
       (.name "Procs")
       (.op "#" [.name "q", .int 0]))
     (.op
       "~>"
       [.op
          "\\notin"
          [.name "p", .name "done"],
        .op
          "\\in"
          [.name "p", .name "done"]])]) 0 = .ok f ∧
      ∀ b : _root_.Nat → _root_.String → U, f.Sat (fun a => stepI M (M.atomIn ι (M.constScope ι [("Procs", v0), ("N", v1)]) D a.2 a.1)) b := by
  let c : Consts U := ⟨cOf M ι [("Procs", v0), ("N", v1)], fun _ _ => M.default⟩
  have hκ : M.constScope ι [("Procs", v0), ("N", v1)] = κ M c := by rw [constScope_eq (by simp)]; rfl
  rw [hκ]
  have calm_world := calm_world [("Procs", v0), ("N", v1)] n states enabled
  have hd : (toLtlWorld [("Procs", v0), ("N", v1)] n states enabled).w.defs = (modWorld [("Procs", v0), ("N", v1)] D ["done"]).defs := by rw [toLtlWorld_w]
  have lk : ∀ x v, (modWorld [("Procs", v0), ("N", v1)] D ["done"]).defs.lookup x = some v → (toLtlWorld [("Procs", v0), ("N", v1)] n states enabled).lookup [] x = some v :=
    fun x v h => by simp [Ctx.lookup, hd, h]
  have lk_none : ∀ x, (modWorld [("Procs", v0), ("N", v1)] D ["done"]).defs.lookup x = none → (toLtlWorld [("Procs", v0), ("N", v1)] n states enabled).lookup [] x = none :=
    fun x h => by simp [Ctx.lookup, hd, h]
  have nf : ∀ ρ e, (toLtlWorld [("Procs", v0), ("N", v1)] 0 none none).constLevel 100 ρ e = false → constBool (toLtlWorld [("Procs", v0), ("N", v1)] n states enabled) ρ e = none :=
    fun ρ e h => constBool_none (by rw [toLtlWorld_w, toLtlWorld_w]) (by rw [toLtlWorld_w, toLtlWorld_w]) h
  have hA : Assumed M c := trivial
  have hr : ∀ e, (∀ y, e = .op "ENABLED" [y] → enabledMarks y = none) → M.atomIn ι (κ M c) D [] e = M.den (S M c) e :=
    fun e he => (atomIn_reads e he).trans (sem_D M c e)
  have hS : M.scopeRec (κ M c ++ M.preludeScope) D = S M c := by
    rw [scopeRec_flat D_later]; rfl
  have hr_in : ∀ ρ e, (∀ y, e = .op "ENABLED" [y] → enabledMarks y = none) →
      M.atomIn ι (κ M c) D ρ e = M.den (M.constScope ι (vals ρ) ++ S M c) e :=
    fun ρ e he => by rw [atomIn_of_none he, semIn, hS]
  have lk_in : ∀ x w y, (y == x) = false → (modWorld [("Procs", v0), ("N", v1)] D ["done"]).defs.lookup y = none →
      (toLtlWorld [("Procs", v0), ("N", v1)] n states enabled).lookup [(x, .val w)] y = none :=
    fun x w y hy h => by simp [Ctx.lookup, List.lookup, hy, hd, h]
  have hA_FiltAt1 : ∀ m, M.den (S M c) (.bind   (.filter)   "q"   (.name "Procs")   (.op "#" [.name "q", .int 0])) m = M.ofVal ι (.set vs_FiltAt1) :=
    fun m => by
      unfold S; rw [← hκ]
      exact den_set_of_ev (T := temporals) h hι h_ok (setE?_sound h_set_FiltAt1) (by decide +kernel) (by decide +kernel) (by decide +kernel) h_ev_FiltAt1 m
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
     (.bind
       (.filter)
       "q"
       (.name "Procs")
       (.op "#" [.name "q", .int 0]))
     (.op
       "WF_"
       [.name "vars",
        .op "Noop" [.name "p"]])]) (by decide +kernel) (by decide) (.inl (lk _ _ rfl)) (.left (by decide) (.right (by decide) (by decide +kernel) (.op (n := 0) (by decide)))))) (by decide)) (writes_name (temporal_hot calm_world (.name (d := .op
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
     (.bind
       (.filter)
       "q"
       (.name "Procs")
       (.op "#" [.name "q", .int 0]))
     (.op
       "WF_"
       [.name "vars",
        .op "Noop" [.name "p"]])]) (by decide +kernel) (by decide) (.inl (lk _ _ rfl)) (.left (by decide) (.right (by decide) (by decide +kernel) (.op (n := 0) (by decide))))) (by decide)) (.inl (lk _ _ rfl)) (writes_and (temporal_hot calm_world (.left (by decide) (.right (by decide) (by decide +kernel) (.op (n := 0) (by decide)))) (by decide)) (writes_and (temporal_hot calm_world (.right (by decide) (by decide +kernel) (.op (n := 0) (by decide))) (by decide)) (writes_atom (temporal_calm calm_world (by decide +kernel) 64) (reads_of_atom (nf _ _ (by with_unfolding_all rfl)) (hr _ (fun _ h => by simp at h)))) (writes_box (temporal_calm calm_world (by decide +kernel) 64) (reads_of_atom (nf _ _ (by with_unfolding_all rfl)) (hr _ (fun _ h => by simp at h))))) (writes_all (x := "p") (s := .bind
  (.filter)
  "q"
  (.name "Procs")
  (.op "#" [.name "q", .int 0])) h_v_FiltAt1 (temporal_all calm_world (by decide +kernel) (by decide) 64) (fun w _ => writes_wf_den (Δ := ("p", .exp fun _ => M.ofVal ι w) :: S M c) (S_none M c "ENABLED" (by decide +kernel)) (S_none M c "<<A>>_" (by decide +kernel)) (hr_in [("p", .val w)]) rfl rfl (lk_in "p" w "ENABLED" rfl rfl) (lk_in "p" w "<<A>>_" rfl rfl))))) (writes_all (x := "p") (s := .bind
  (.filter)
  "q"
  (.name "Procs")
  (.op "#" [.name "q", .int 0])) h_v_FiltAt1 (temporal_all calm_world (by decide +kernel) (by decide) 64) (fun w _ => writes_leadsTo (temporal_calm_values calm_world (Temporal.values_cons Temporal.values_nil _ _) (by decide +kernel) 64) (temporal_calm_values calm_world (Temporal.values_cons Temporal.values_nil _ _) (by decide +kernel) 64) (reads_of_atom (nf _ _ (by with_unfolding_all rfl)) (hr_in _ _ (fun _ h => by simp at h))) (reads_of_atom (nf _ _ (by with_unfolding_all rfl)) (hr_in _ _ (fun _ h => by simp at h))))))
    (by decide) (fun b ⟨⟨H0, Hb⟩, F0⟩ => fun w hw => leadsTo_sat.2 ((forall_set h ι hA_FiltAt1 _).2 (Filt_steps M c h hA b (atom_sat.1 H0) (box_sat.1 Hb) ((forall_set h ι hA_FiltAt1 _).1 (fun w hw => wf_sat.1 (F0 w hw)))) w hw))

end FairInlineBad
