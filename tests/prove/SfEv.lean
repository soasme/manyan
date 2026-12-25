import Manyanlib.Ref.Spec.ProveFlat
import Manyanlib.Ref.Spec.OpenOnError
import Manyanlib.Ref.Spec.Induction
import Manyanlib.Ref.Spec.Tla
import Manyanlib.Ref.Spec.Liveness
import Manyanlib.Ref.Spec.ToLtl

/-! Goals of the theorems of module SfEv, one for each step of their
proofs: of every model of TLAPS's axioms, each constant of any value (`c`)
the assumptions hold of. Written by `manyan-sem prove`. -/

set_option linter.unusedVariables false
set_option autoImplicit false


namespace SfEv
open Manyanlib.Ref Manyanlib.Ref.Spec Manyanlib.Ref.Spec.Model
-- a theorem whose proof fails is left open, and the file builds
open Manyanlib.Ref.OpenOnError

def m : Module :=
  { name := "SfEv", extends_ := ["TLAPS"], consts := [], vars := ["x", "y"],
    arities := [], locals := [], declAt := [("x", 0), ("y", 0)],
    instances := [],
    assumes := [],
    defs := [
      ("vars", [], .op "<<>>" [.name "x", .name "y"]),
      ("Init", [], .op
  "/\\"
  [.op "=" [.name "x", .int 0],
   .op "=" [.name "y", .int 0]]),
      ("Up", [], .op
  "/\\"
  [.op
     "/\\"
     [.op "#" [.name "x", .int 1],
      .op
        "="
        [.op "'" [.name "x"], .int 1]],
   .op
     "="
     [.op "'" [.name "y"], .name "y"]]),
      ("Down", [], .op
  "/\\"
  [.op
     "="
     [.op "'" [.name "x"], .int 0],
   .op
     "="
     [.op "'" [.name "y"], .name "y"]]),
      ("A", [], .op
  "/\\"
  [.op
     "/\\"
     [.op
        "/\\"
        [.op "=" [.name "x", .int 1],
         .op "=" [.name "y", .int 0]],
      .op
        "="
        [.op "'" [.name "y"], .int 1]],
   .op
     "="
     [.op "'" [.name "x"], .name "x"]]),
      ("Next", [], .op
  "\\/"
  [.op "\\/" [.name "Up", .name "Down"],
   .name "A"]),
      ("Spec", [], .op
  "/\\"
  [.op
     "/\\"
     [.op
        "/\\"
        [.name "Init",
         .op
           "[]"
           [.op
              "[A]_"
              [.name "Next", .name "vars"]]],
      .op "WF_" [.name "vars", .name "Up"]],
   .op "SF_" [.name "vars", .name "A"]]),
      ("Live", [], .op
  "=>"
  [.name "Spec",
   .op
     "~>"
     [.op "=" [.name "y", .int 0],
      .op "=" [.name "y", .int 1]]]),
      ("Again", [], .op
  "=>"
  [.op
     "/\\"
     [.op
        "/\\"
        [.op
           "[]"
           [.op "=" [.name "y", .int 0]],
         .op
           "[]"
           [.op
              "[A]_"
              [.name "Next", .name "vars"]]],
      .op "WF_" [.name "vars", .name "Up"]],
   .op
     "<>"
     [.op "=" [.name "y", .int 0]]]),
      ("Bare", [], .op
  "=>"
  [.op
     "[]"
     [.op "=" [.name "y", .int 0]],
   .op
     "<>"
     [.op "=" [.name "y", .int 0]]])] }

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
def cnames : List _root_.String := []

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
theorem D_later_13 : laterUses? (D.drop 13) = true := by decide +kernel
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

/-- vars == <<x, y>> -/
theorem «lookup_vars» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "vars" = some (.exp (M.den (S M c) (.op "<<>>" [.name "x", .name "y"]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 3) rfl)
    (by decide +kernel)

/-- Init == x = 0 /\ y = 0 -/
theorem «lookup_Init» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Init" = some (.exp (M.den (S M c) (.op
  "/\\"
  [.op "=" [.name "x", .int 0],
   .op "=" [.name "y", .int 0]]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 4) rfl)
    (by decide +kernel)

/-- Up == x # 1 /\ x' = 1 /\ y' = y -/
theorem «lookup_Up» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Up" = some (.exp (M.den (S M c) (.op
  "/\\"
  [.op
     "/\\"
     [.op "#" [.name "x", .int 1],
      .op
        "="
        [.op "'" [.name "x"], .int 1]],
   .op
     "="
     [.op "'" [.name "y"], .name "y"]]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 5) rfl)
    (by decide +kernel)

/-- Down == x' = 0 /\ y' = y -/
theorem «lookup_Down» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Down" = some (.exp (M.den (S M c) (.op
  "/\\"
  [.op
     "="
     [.op "'" [.name "x"], .int 0],
   .op
     "="
     [.op "'" [.name "y"], .name "y"]]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 6) rfl)
    (by decide +kernel)

/-- A == x = 1 /\ y = 0 /\ y' = 1 /\ x' = x -/
theorem «lookup_A» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "A" = some (.exp (M.den (S M c) (.op
  "/\\"
  [.op
     "/\\"
     [.op
        "/\\"
        [.op "=" [.name "x", .int 1],
         .op "=" [.name "y", .int 0]],
      .op
        "="
        [.op "'" [.name "y"], .int 1]],
   .op
     "="
     [.op "'" [.name "x"], .name "x"]]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 7) rfl)
    (by decide +kernel)

/-- Next == Up \/ Down \/ A -/
theorem «lookup_Next» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Next" = some (.exp (M.den (S M c) (.op
  "\\/"
  [.op "\\/" [.name "Up", .name "Down"],
   .name "A"]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 8) rfl)
    (by decide +kernel)

/-- Spec == Init /\ [] [Next]_vars /\ WF_vars(Up) /\ SF_vars(A) -/
theorem «lookup_Spec» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Spec" = some (.exp (M.den (S M c) (.op
  "/\\"
  [.op
     "/\\"
     [.op
        "/\\"
        [.name "Init",
         .op
           "[]"
           [.op
              "[A]_"
              [.name "Next", .name "vars"]]],
      .op "WF_" [.name "vars", .name "Up"]],
   .op "SF_" [.name "vars", .name "A"]]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 9) rfl)
    (by decide +kernel)

/-- Live == Spec => y = 0 ~> y = 1 -/
theorem «lookup_Live» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Live" = some (.exp (M.den (S M c) (.op
  "=>"
  [.name "Spec",
   .op
     "~>"
     [.op "=" [.name "y", .int 0],
      .op "=" [.name "y", .int 1]]]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 10) rfl)
    (by decide +kernel)

/-- Again == [] (y = 0) /\ [] [Next]_vars /\ WF_vars(Up) => <> (y = 0) -/
theorem «lookup_Again» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Again" = some (.exp (M.den (S M c) (.op
  "=>"
  [.op
     "/\\"
     [.op
        "/\\"
        [.op
           "[]"
           [.op "=" [.name "y", .int 0]],
         .op
           "[]"
           [.op
              "[A]_"
              [.name "Next", .name "vars"]]],
      .op "WF_" [.name "vars", .name "Up"]],
   .op
     "<>"
     [.op "=" [.name "y", .int 0]]]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 11) rfl)
    (by decide +kernel)

/-- Bare == [] (y = 0) => <> (y = 0) -/
theorem «lookup_Bare» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Bare" = some (.exp (M.den (S M c) (.op
  "=>"
  [.op
     "[]"
     [.op "=" [.name "y", .int 0]],
   .op
     "<>"
     [.op "=" [.name "y", .int 0]]]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 12) rfl)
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

/-- <<>> -/
theorem none_1 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "<<>>" = none := S_none M c _ (by decide +kernel)

/-- x -/
theorem none_2 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "x" = none := S_none M c _ (by decide +kernel)

/-- y -/
theorem none_3 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "y" = none := S_none M c _ (by decide +kernel)

/-- /\ -/
theorem none_4 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "/\\" = none := S_none M c _ (by decide +kernel)

/-- = -/
theorem none_5 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "=" = none := S_none M c _ (by decide +kernel)

/-- # -/
theorem none_6 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "#" = none := S_none M c _ (by decide +kernel)

/-- ' -/
theorem none_7 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "'" = none := S_none M c _ (by decide +kernel)

/-- \/ -/
theorem none_8 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "\\/" = none := S_none M c _ (by decide +kernel)

/-- [] -/
theorem none_9 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "[]" = none := S_none M c _ (by decide +kernel)

/-- [A]_ -/
theorem none_10 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "[A]_" = none := S_none M c _ (by decide +kernel)

/-- WF_ -/
theorem none_11 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "WF_" = none := S_none M c _ (by decide +kernel)

/-- SF_ -/
theorem none_12 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "SF_" = none := S_none M c _ (by decide +kernel)

/-- => -/
theorem none_13 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "=>" = none := S_none M c _ (by decide +kernel)

/-- ~> -/
theorem none_14 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "~>" = none := S_none M c _ (by decide +kernel)

/-- <> -/
theorem none_15 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "<>" = none := S_none M c _ (by decide +kernel)

/-- <<A>>_ -/
theorem none_16 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "<<A>>_" = none := S_none M c _ (by decide +kernel)

/-- ENABLED -/
theorem none_17 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "ENABLED" = none := S_none M c _ (by decide +kernel)

/-- <1>1. y = 0 /\ [Next]_vars => (y = 0)' \/ (y = 1)' -/
def claim_Live_11 : Expr :=
  .op
  "=>"
  [.op
     "/\\"
     [.op "=" [.name "y", .int 0],
      .op
        "[A]_"
        [.name "Next", .name "vars"]],
   .op
     "\\/"
     [.op
        "'"
        [.op "=" [.name "y", .int 0]],
      .op
        "'"
        [.op "=" [.name "y", .int 1]]]]

/-- <1>2. y = 0 /\ <<Next /\ A>>_vars => (y = 1)' -/
def claim_Live_12 : Expr :=
  .op
  "=>"
  [.op
     "/\\"
     [.op "=" [.name "y", .int 0],
      .op
        "<<A>>_"
        [.op "/\\" [.name "Next", .name "A"],
         .name "vars"]],
   .op
     "'"
     [.op "=" [.name "y", .int 1]]]

/-- <2>1. x # 1 /\ y = 0 /\ [Next]_vars => (x # 1 /\ y = 0)' \/ (x = 1 \/ y = 1)' -/
def claim_Live_13_21 : Expr :=
  .op
  "=>"
  [.op
     "/\\"
     [.op
        "/\\"
        [.op "#" [.name "x", .int 1],
         .op "=" [.name "y", .int 0]],
      .op
        "[A]_"
        [.name "Next", .name "vars"]],
   .op
     "\\/"
     [.op
        "'"
        [.op
           "/\\"
           [.op "#" [.name "x", .int 1],
            .op "=" [.name "y", .int 0]]],
      .op
        "'"
        [.op
           "\\/"
           [.op "=" [.name "x", .int 1],
            .op "=" [.name "y", .int 1]]]]]

/-- <2>2. x # 1 /\ y = 0 /\ <<Next /\ Up>>_vars => (x = 1 \/ y = 1)' -/
def claim_Live_13_22 : Expr :=
  .op
  "=>"
  [.op
     "/\\"
     [.op
        "/\\"
        [.op "#" [.name "x", .int 1],
         .op "=" [.name "y", .int 0]],
      .op
        "<<A>>_"
        [.op "/\\" [.name "Next", .name "Up"],
         .name "vars"]],
   .op
     "'"
     [.op
        "\\/"
        [.op "=" [.name "x", .int 1],
         .op "=" [.name "y", .int 1]]]]

/-- <2>3. x # 1 /\ y = 0 => ENABLED <<Up>>_vars -/
def claim_Live_13_23 : Expr :=
  .op
  "=>"
  [.op
     "/\\"
     [.op "#" [.name "x", .int 1],
      .op "=" [.name "y", .int 0]],
   .op
     "ENABLED"
     [.op
        "<<A>>_"
        [.name "Up", .name "vars"]]]

/-- <2>4. [] [Next]_vars /\ WF_vars(Up) => x # 1 /\ y = 0 ~> x = 1 \/ y = 1 -/
def claim_Live_13_24 : Expr :=
  .op
  "=>"
  [.op
     "/\\"
     [.op
        "[]"
        [.op
           "[A]_"
           [.name "Next", .name "vars"]],
      .op "WF_" [.name "vars", .name "Up"]],
   .op
     "~>"
     [.op
        "/\\"
        [.op "#" [.name "x", .int 1],
         .op "=" [.name "y", .int 0]],
      .op
        "\\/"
        [.op "=" [.name "x", .int 1],
         .op "=" [.name "y", .int 1]]]]

/-- <2>5. x = 1 /\ y = 0 => x = 1 \/ y = 1 -/
def claim_Live_13_25 : Expr :=
  .op
  "=>"
  [.op
     "/\\"
     [.op "=" [.name "x", .int 1],
      .op "=" [.name "y", .int 0]],
   .op
     "\\/"
     [.op "=" [.name "x", .int 1],
      .op "=" [.name "y", .int 1]]]

/-- <2>6. [] [Next]_vars /\ WF_vars(Up) => x = 1 /\ y = 0 ~> x = 1 \/ y = 1 -/
def claim_Live_13_26 : Expr :=
  .op
  "=>"
  [.op
     "/\\"
     [.op
        "[]"
        [.op
           "[A]_"
           [.name "Next", .name "vars"]],
      .op "WF_" [.name "vars", .name "Up"]],
   .op
     "~>"
     [.op
        "/\\"
        [.op "=" [.name "x", .int 1],
         .op "=" [.name "y", .int 0]],
      .op
        "\\/"
        [.op "=" [.name "x", .int 1],
         .op "=" [.name "y", .int 1]]]]

/-- <2>7. [] [Next]_vars /\ WF_vars(Up) => (x # 1 /\ y = 0) \/ (x = 1 /\ y = 0) ~> x = 1 \/ y = 1 -/
def claim_Live_13_27 : Expr :=
  .op
  "=>"
  [.op
     "/\\"
     [.op
        "[]"
        [.op
           "[A]_"
           [.name "Next", .name "vars"]],
      .op "WF_" [.name "vars", .name "Up"]],
   .op
     "~>"
     [.op
        "\\/"
        [.op
           "/\\"
           [.op "#" [.name "x", .int 1],
            .op "=" [.name "y", .int 0]],
         .op
           "/\\"
           [.op "=" [.name "x", .int 1],
            .op "=" [.name "y", .int 0]]],
      .op
        "\\/"
        [.op "=" [.name "x", .int 1],
         .op "=" [.name "y", .int 1]]]]

/-- <2>8. y = 0 => (x # 1 /\ y = 0) \/ (x = 1 /\ y = 0) -/
def claim_Live_13_28 : Expr :=
  .op
  "=>"
  [.op "=" [.name "y", .int 0],
   .op
     "\\/"
     [.op
        "/\\"
        [.op "#" [.name "x", .int 1],
         .op "=" [.name "y", .int 0]],
      .op
        "/\\"
        [.op "=" [.name "x", .int 1],
         .op "=" [.name "y", .int 0]]]]

/-- <2>9. [] [Next]_vars /\ WF_vars(Up) => y = 0 ~> (x # 1 /\ y = 0) \/ (x = 1 /\ y = 0) -/
def claim_Live_13_29 : Expr :=
  .op
  "=>"
  [.op
     "/\\"
     [.op
        "[]"
        [.op
           "[A]_"
           [.name "Next", .name "vars"]],
      .op "WF_" [.name "vars", .name "Up"]],
   .op
     "~>"
     [.op "=" [.name "y", .int 0],
      .op
        "\\/"
        [.op
           "/\\"
           [.op "#" [.name "x", .int 1],
            .op "=" [.name "y", .int 0]],
         .op
           "/\\"
           [.op "=" [.name "x", .int 1],
            .op "=" [.name "y", .int 0]]]]]

/-- <2>10. [] [Next]_vars /\ WF_vars(Up) => y = 0 ~> x = 1 \/ y = 1 -/
def claim_Live_13_210 : Expr :=
  .op
  "=>"
  [.op
     "/\\"
     [.op
        "[]"
        [.op
           "[A]_"
           [.name "Next", .name "vars"]],
      .op "WF_" [.name "vars", .name "Up"]],
   .op
     "~>"
     [.op "=" [.name "y", .int 0],
      .op
        "\\/"
        [.op "=" [.name "x", .int 1],
         .op "=" [.name "y", .int 1]]]]

/-- <2>11. y = 0 /\ (x = 1 \/ y = 1) => ENABLED <<A>>_vars -/
def claim_Live_13_211 : Expr :=
  .op
  "=>"
  [.op
     "/\\"
     [.op "=" [.name "y", .int 0],
      .op
        "\\/"
        [.op "=" [.name "x", .int 1],
         .op "=" [.name "y", .int 1]]],
   .op
     "ENABLED"
     [.op "<<A>>_" [.name "A", .name "vars"]]]

/-- <2> QED of <1>3. [] (y = 0) /\ [] [Next]_vars /\ WF_vars(Up) => <> ENABLED <<A>>_vars -/
def claim_Live_13_qed : Expr :=
  .op
  "=>"
  [.op
     "/\\"
     [.op
        "/\\"
        [.op
           "[]"
           [.op "=" [.name "y", .int 0]],
         .op
           "[]"
           [.op
              "[A]_"
              [.name "Next", .name "vars"]]],
      .op "WF_" [.name "vars", .name "Up"]],
   .op
     "<>"
     [.op
        "ENABLED"
        [.op
           "<<A>>_"
           [.name "A", .name "vars"]]]]

/-- <1> QED of THEOREM Spec => y = 0 ~> y = 1 -/
def claim_Live_qed : Expr :=
  .op
  "=>"
  [.name "Spec",
   .op
     "~>"
     [.op "=" [.name "y", .int 0],
      .op "=" [.name "y", .int 1]]]

/-- <1>1. y = 0 => y = 0 -/
def claim_Again_11 : Expr :=
  .op
  "=>"
  [.op "=" [.name "y", .int 0],
   .op "=" [.name "y", .int 0]]

/-- <1> QED of THEOREM [] (y = 0) /\ [] [Next]_vars /\ WF_vars(Up) => <> (y = 0) -/
def claim_Again_qed : Expr :=
  .op
  "=>"
  [.op
     "/\\"
     [.op
        "/\\"
        [.op
           "[]"
           [.op "=" [.name "y", .int 0]],
         .op
           "[]"
           [.op
              "[A]_"
              [.name "Next", .name "vars"]]],
      .op "WF_" [.name "vars", .name "Up"]],
   .op
     "<>"
     [.op "=" [.name "y", .int 0]]]

/-- <1>1. y = 0 => y = 0 -/
def claim_Bare_11 : Expr :=
  .op
  "=>"
  [.op "=" [.name "y", .int 0],
   .op "=" [.name "y", .int 0]]

/-- <1> QED of THEOREM [] (y = 0) => <> (y = 0) -/
def claim_Bare_qed : Expr :=
  .op
  "=>"
  [.op
     "[]"
     [.op "=" [.name "y", .int 0]],
   .op
     "<>"
     [.op "=" [.name "y", .int 0]]]

/-- Unfolds the claims, TLAPS's operators, and the definitions whose
`lookup_X` it is given: the others stay as they are, as `DEF` has it. -/
syntax (name := unfoldDefs) "unfold_defs" " [" Lean.Parser.Tactic.simpLemma,* "]" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| unfold_defs [$ls,*] $[$loc]?) => do
    -- the names as data: a quotation that lists them nests one level for each,
    -- past `maxRecDepth` for a long proof's
    let ds ← #[`Valid, `Model.den, `Model.denList, `Model.denArgs, `List.lookup, `List.map, `String.reduceBEq, `ite_true, `ite_false, `prim_other, `actOps, `free_var, `free_Nat, `free_Int, `free_BOOLEAN, `free_STRING, `prim_prime, `prim_unchanged, `prim_box, `prim_angle, `prim_enabled, `prime_step, `Model.bindParams, `List.zip, `List.zipWith_cons_cons, `List.zipWith_nil_left, `List.zipWith_nil_right, `List.length_cons, `List.length_nil, `List.replicate_zero, `List.cons_append, `List.nil_append, `List.append_nil, `List.map_cons, `List.map_nil, `Nat.reduceAdd, `Nat.reduceSub, `Model.Arg.toExp, `Model.denUpdates, `List.foldl_cons, `List.foldl_nil, `claim_Live_11, `claim_Live_12, `claim_Live_13_21, `claim_Live_13_22, `claim_Live_13_23, `claim_Live_13_24, `claim_Live_13_25, `claim_Live_13_26, `claim_Live_13_27, `claim_Live_13_28, `claim_Live_13_29, `claim_Live_13_210, `claim_Live_13_211, `claim_Live_13_qed, `claim_Live_qed, `claim_Again_11, `claim_Again_qed, `claim_Bare_11, `claim_Bare_qed, `none_1, `none_2, `none_3, `none_4, `none_5, `none_6, `none_7, `none_8, `none_9, `none_10, `none_11, `none_12, `none_13, `none_14, `none_15, `none_16, `none_17, `tla_enum, `tla_tuple, `tla_product, `tla_if, `tla_not, `tla_conj, `tla_disj, `tla_imp, `tla_iff, `tla_eq, `tla_neq, `tla_mem, `tla_notin, `tla_subseteq, `tla_subset, `tla_supseteq, `tla_supset, `tla_cup, `tla_cap, `tla_setminus, `tla_SUBSET, `tla_UNION, `tla_DOMAIN, `tla_app, `tla_funcSet, `tla_oneArg, `tla_extend, `tla_Seq, `tla_Len, `tla_add, `tla_sub, `tla_mul, `tla_div, `tla_mod, `tla_neg, `tla_le, `tla_ge, `tla_lt, `tla_gt, `tla_intvl].mapM fun n =>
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
theorem Live_11 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Live_11 { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla [«lookup_vars», «lookup_Up», «lookup_Down», «lookup_A», «lookup_Next»]) | sorry

set_option maxHeartbeats 9000000 in
theorem Live_12 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Live_12 { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla [«lookup_vars», «lookup_Up», «lookup_Down», «lookup_A», «lookup_Next»]) | sorry

set_option maxHeartbeats 9000000 in
theorem Live_13_21 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Live_13_21 { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla [«lookup_vars», «lookup_Up», «lookup_Down», «lookup_A», «lookup_Next»]) | sorry

set_option maxHeartbeats 9000000 in
theorem Live_13_22 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Live_13_22 { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla [«lookup_vars», «lookup_Up», «lookup_Down», «lookup_A», «lookup_Next»]) | sorry

set_option maxHeartbeats 9000000 in
theorem Live_13_23 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Live_13_23 { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla [«lookup_vars», «lookup_Up»]) | sorry

theorem Live_13_24 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_Live_13_21 : ∀ s t, M.holds (M.den (S M c) claim_Live_13_21 { cur := s, nxt := t }))
    (h_Live_13_22 : ∀ s t, M.holds (M.den (S M c) claim_Live_13_22 { cur := s, nxt := t }))
    (h_Live_13_23 : ∀ s t, M.holds (M.den (S M c) claim_Live_13_23 { cur := s, nxt := t })) :
    ∀ b, (∀ k, M.holds (M.den (S M c) (.op "[A]_" [.name "Next", .name "vars"]) (stepAt b k))) →
      M.WF (M.den (S M c) (.name "Up")) (M.den (S M c) (.name "vars")) b →
      ∀ k, M.holds (M.den (S M c) (.op
  "/\\"
  [.op "#" [.name "x", .int 1],
   .op "=" [.name "y", .int 0]]) (stepAt b k)) → ∃ j, k ≤ j ∧ M.holds (M.den (S M c) (.op
  "\\/"
  [.op "=" [.name "x", .int 1],
   .op "=" [.name "y", .int 1]]) (stepAt b j)) := by
  intro b Hb F0 k hk
  exact wf1 M c (by decide +kernel) (by decide +kernel) h_Live_13_21 h_Live_13_22 h_Live_13_23 b Hb F0 k hk

set_option maxHeartbeats 9000000 in
theorem Live_13_25 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Live_13_25 { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla []) | sorry

theorem Live_13_26 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_Live_13_25 : ∀ s t, M.holds (M.den (S M c) claim_Live_13_25 { cur := s, nxt := t })) :
    ∀ b, (∀ k, M.holds (M.den (S M c) (.op "[A]_" [.name "Next", .name "vars"]) (stepAt b k))) →
      M.WF (M.den (S M c) (.name "Up")) (M.den (S M c) (.name "vars")) b →
      ∀ k, M.holds (M.den (S M c) (.op
  "/\\"
  [.op "=" [.name "x", .int 1],
   .op "=" [.name "y", .int 0]]) (stepAt b k)) → ∃ j, k ≤ j ∧ M.holds (M.den (S M c) (.op
  "\\/"
  [.op "=" [.name "x", .int 1],
   .op "=" [.name "y", .int 1]]) (stepAt b j)) := by
  intro b Hb F0 k hk
  exact imp_lt M c h_Live_13_25 b k hk

theorem Live_13_27 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_Live_13_24 : ∀ b, (∀ k, M.holds (M.den (S M c) (.op "[A]_" [.name "Next", .name "vars"]) (stepAt b k))) →
      M.WF (M.den (S M c) (.name "Up")) (M.den (S M c) (.name "vars")) b →
      ∀ k, M.holds (M.den (S M c) (.op
  "/\\"
  [.op "#" [.name "x", .int 1],
   .op "=" [.name "y", .int 0]]) (stepAt b k)) → ∃ j, k ≤ j ∧ M.holds (M.den (S M c) (.op
  "\\/"
  [.op "=" [.name "x", .int 1],
   .op "=" [.name "y", .int 1]]) (stepAt b j)))
    (h_Live_13_26 : ∀ b, (∀ k, M.holds (M.den (S M c) (.op "[A]_" [.name "Next", .name "vars"]) (stepAt b k))) →
      M.WF (M.den (S M c) (.name "Up")) (M.den (S M c) (.name "vars")) b →
      ∀ k, M.holds (M.den (S M c) (.op
  "/\\"
  [.op "=" [.name "x", .int 1],
   .op "=" [.name "y", .int 0]]) (stepAt b k)) → ∃ j, k ≤ j ∧ M.holds (M.den (S M c) (.op
  "\\/"
  [.op "=" [.name "x", .int 1],
   .op "=" [.name "y", .int 1]]) (stepAt b j))) :
    ∀ b, (∀ k, M.holds (M.den (S M c) (.op "[A]_" [.name "Next", .name "vars"]) (stepAt b k))) →
      M.WF (M.den (S M c) (.name "Up")) (M.den (S M c) (.name "vars")) b →
      ∀ k, M.holds (M.den (S M c) (.op
  "\\/"
  [.op
     "/\\"
     [.op "#" [.name "x", .int 1],
      .op "=" [.name "y", .int 0]],
   .op
     "/\\"
     [.op "=" [.name "x", .int 1],
      .op "=" [.name "y", .int 0]]]) (stepAt b k)) → ∃ j, k ≤ j ∧ M.holds (M.den (S M c) (.op
  "\\/"
  [.op "=" [.name "x", .int 1],
   .op "=" [.name "y", .int 1]]) (stepAt b j)) := by
  intro b Hb F0 k hk
  rcases or_lt M c (by decide +kernel) b k hk with hk | hk
  · exact h_Live_13_24 b Hb F0  k hk
  · exact h_Live_13_26 b Hb F0  k hk

set_option maxHeartbeats 9000000 in
theorem Live_13_28 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Live_13_28 { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla []) | sorry

theorem Live_13_29 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_Live_13_28 : ∀ s t, M.holds (M.den (S M c) claim_Live_13_28 { cur := s, nxt := t })) :
    ∀ b, (∀ k, M.holds (M.den (S M c) (.op "[A]_" [.name "Next", .name "vars"]) (stepAt b k))) →
      M.WF (M.den (S M c) (.name "Up")) (M.den (S M c) (.name "vars")) b →
      ∀ k, M.holds (M.den (S M c) (.op "=" [.name "y", .int 0]) (stepAt b k)) → ∃ j, k ≤ j ∧ M.holds (M.den (S M c) (.op
  "\\/"
  [.op
     "/\\"
     [.op "#" [.name "x", .int 1],
      .op "=" [.name "y", .int 0]],
   .op
     "/\\"
     [.op "=" [.name "x", .int 1],
      .op "=" [.name "y", .int 0]]]) (stepAt b j)) := by
  intro b Hb F0 k hk
  exact imp_lt M c h_Live_13_28 b k hk

theorem Live_13_210 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_Live_13_29 : ∀ b, (∀ k, M.holds (M.den (S M c) (.op "[A]_" [.name "Next", .name "vars"]) (stepAt b k))) →
      M.WF (M.den (S M c) (.name "Up")) (M.den (S M c) (.name "vars")) b →
      ∀ k, M.holds (M.den (S M c) (.op "=" [.name "y", .int 0]) (stepAt b k)) → ∃ j, k ≤ j ∧ M.holds (M.den (S M c) (.op
  "\\/"
  [.op
     "/\\"
     [.op "#" [.name "x", .int 1],
      .op "=" [.name "y", .int 0]],
   .op
     "/\\"
     [.op "=" [.name "x", .int 1],
      .op "=" [.name "y", .int 0]]]) (stepAt b j)))
    (h_Live_13_27 : ∀ b, (∀ k, M.holds (M.den (S M c) (.op "[A]_" [.name "Next", .name "vars"]) (stepAt b k))) →
      M.WF (M.den (S M c) (.name "Up")) (M.den (S M c) (.name "vars")) b →
      ∀ k, M.holds (M.den (S M c) (.op
  "\\/"
  [.op
     "/\\"
     [.op "#" [.name "x", .int 1],
      .op "=" [.name "y", .int 0]],
   .op
     "/\\"
     [.op "=" [.name "x", .int 1],
      .op "=" [.name "y", .int 0]]]) (stepAt b k)) → ∃ j, k ≤ j ∧ M.holds (M.den (S M c) (.op
  "\\/"
  [.op "=" [.name "x", .int 1],
   .op "=" [.name "y", .int 1]]) (stepAt b j))) :
    ∀ b, (∀ k, M.holds (M.den (S M c) (.op "[A]_" [.name "Next", .name "vars"]) (stepAt b k))) →
      M.WF (M.den (S M c) (.name "Up")) (M.den (S M c) (.name "vars")) b →
      ∀ k, M.holds (M.den (S M c) (.op "=" [.name "y", .int 0]) (stepAt b k)) → ∃ j, k ≤ j ∧ M.holds (M.den (S M c) (.op
  "\\/"
  [.op "=" [.name "x", .int 1],
   .op "=" [.name "y", .int 1]]) (stepAt b j)) := by
  intro b Hb F0 k hk
  obtain ⟨j, hj, hr⟩ := h_Live_13_29 b Hb F0  k hk
  obtain ⟨j', hj', hq⟩ := h_Live_13_27 b Hb F0  j hr
  exact ⟨j', Nat.le_trans hj hj', hq⟩

set_option maxHeartbeats 9000000 in
theorem Live_13_211 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Live_13_211 { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla [«lookup_vars», «lookup_A»]) | sorry

theorem Live_13_qed {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_Live_13_210 : ∀ b, (∀ k, M.holds (M.den (S M c) (.op "[A]_" [.name "Next", .name "vars"]) (stepAt b k))) →
      M.WF (M.den (S M c) (.name "Up")) (M.den (S M c) (.name "vars")) b →
      ∀ k, M.holds (M.den (S M c) (.op "=" [.name "y", .int 0]) (stepAt b k)) → ∃ j, k ≤ j ∧ M.holds (M.den (S M c) (.op
  "\\/"
  [.op "=" [.name "x", .int 1],
   .op "=" [.name "y", .int 1]]) (stepAt b j)))
    (h_Live_13_211 : ∀ s t, M.holds (M.den (S M c) claim_Live_13_211 { cur := s, nxt := t })) :
    ∀ b, (∀ k, M.holds (M.den (S M c) (.op "[A]_" [.name "Next", .name "vars"]) (stepAt b k))) →
      M.WF (M.den (S M c) (.name "Up")) (M.den (S M c) (.name "vars")) b →
      (∀ k, M.holds (M.den (S M c) (.op "=" [.name "y", .int 0]) (stepAt b k))) →
      ∃ j, M.holds (M.den (S M c) (.op
  "ENABLED"
  [.op "<<A>>_" [.name "A", .name "vars"]]) (stepAt b j)) := by
  intro b Hb F0 HP
  obtain ⟨j, _, hr⟩ := h_Live_13_210 b Hb F0 0 (HP 0)
  exact (imp_lt M c h_Live_13_211 b j (by
    rw [den_prim2 (S_none M c "/\\" (by decide +kernel))]
    exact holds_conj.2 ⟨HP j, hr⟩)).elim fun k h => ⟨k, h.2⟩

theorem Live_qed {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_Live_11 : ∀ s t, M.holds (M.den (S M c) claim_Live_11 { cur := s, nxt := t }))
    (h_Live_12 : ∀ s t, M.holds (M.den (S M c) claim_Live_12 { cur := s, nxt := t }))
    (h_Live_13_qed : ∀ b, (∀ k, M.holds (M.den (S M c) (.op "[A]_" [.name "Next", .name "vars"]) (stepAt b k))) →
      M.WF (M.den (S M c) (.name "Up")) (M.den (S M c) (.name "vars")) b →
      (∀ k, M.holds (M.den (S M c) (.op "=" [.name "y", .int 0]) (stepAt b k))) →
      ∃ j, M.holds (M.den (S M c) (.op
  "ENABLED"
  [.op "<<A>>_" [.name "A", .name "vars"]]) (stepAt b j))) :
    ∀ b, M.holds (M.den (S M c) (.name "Init") (stepAt b 0)) →
      (∀ k, M.holds (M.den (S M c) (.op "[A]_" [.name "Next", .name "vars"]) (stepAt b k))) →
      M.WF (M.den (S M c) (.name "Up")) (M.den (S M c) (.name "vars")) b →
      M.SF (M.den (S M c) (.name "A")) (M.den (S M c) (.name "vars")) b →
      ∀ k, M.holds (M.den (S M c) (.op "=" [.name "y", .int 0]) (stepAt b k)) → ∃ j, k ≤ j ∧ M.holds (M.den (S M c) (.op "=" [.name "y", .int 1]) (stepAt b j)) := by
  intro b H0 Hb F0 F1 k hk
  exact progress M c (by decide +kernel) (by decide +kernel) h_Live_11 h_Live_12 b Hb (Model.fair_sf_from (fun i hall => (h_Live_13_qed (fun k => b (i + k)) (fun k => Hb (i + k)) (Model.WF_suffix i F0) (fun k => hall (i + k) (Nat.le_add_right _ _))).elim fun j h => ⟨i + j, Nat.le_add_right _ _, h⟩) F1) k hk

/-- Live, of its steps, in the module's definitions. -/
theorem Live_steps {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ b, M.holds (M.den (S M c) (.name "Init") (stepAt b 0)) →
      (∀ k, M.holds (M.den (S M c) (.op "[A]_" [.name "Next", .name "vars"]) (stepAt b k))) →
      M.WF (M.den (S M c) (.name "Up")) (M.den (S M c) (.name "vars")) b →
      M.SF (M.den (S M c) (.name "A")) (M.den (S M c) (.name "vars")) b →
      ∀ k, M.holds (M.den (S M c) (.op "=" [.name "y", .int 0]) (stepAt b k)) → ∃ j, k ≤ j ∧ M.holds (M.den (S M c) (.op "=" [.name "y", .int 1]) (stepAt b j)) :=
  (Live_qed M c h hA (Live_11 M c h hA) (Live_12 M c h hA) (Live_13_qed M c h hA (Live_13_210 M c h hA (Live_13_29 M c h hA (Live_13_28 M c h hA)) (Live_13_27 M c h hA (Live_13_24 M c h hA (Live_13_21 M c h hA) (Live_13_22 M c h hA) (Live_13_23 M c h hA)) (Live_13_26 M c h hA (Live_13_25 M c h hA)))) (Live_13_211 M c h hA)))

/-- Live, in the module as written. -/
theorem Live_holds {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ b, (Ltl.atom (sem M c (.name "Init")) true).Sat (stepI M) b →
      (ltlBox (sem M c (.op "[A]_" [.name "Next", .name "vars"]))).Sat (stepI M) b →
      (ltlWF M (sem M c (.name "Up")) (sem M c (.name "vars"))).Sat (stepI M) b →
      (ltlSF M (sem M c (.name "A")) (sem M c (.name "vars"))).Sat (stepI M) b →
      (ltlLeadsTo (sem M c (.op "=" [.name "y", .int 0])) (sem M c (.op "=" [.name "y", .int 1]))).Sat (stepI M) b := by
  rw [sem_eq M c (.name "Init") (by decide +kernel), sem_eq M c (.op "[A]_" [.name "Next", .name "vars"]) (by decide +kernel), sem_eq M c (.name "Up") (by decide +kernel), sem_eq M c (.name "vars") (by decide +kernel), sem_eq M c (.name "A") (by decide +kernel), sem_eq M c (.op "=" [.name "y", .int 0]) (by decide +kernel), sem_eq M c (.op "=" [.name "y", .int 1]) (by decide +kernel)]
  simpa only [atom_sat, box_sat, wf_sat, sf_sat, leadsTo_sat, and_sat] using Live_steps M c h hA

/-- The checker's context of the module's definitions, its constants
given `Γ`'s values, evaluating `n` deep, `states` and `enabled` what it has
found. -/
def toLtlWorld (Γ : List (_root_.String × Val)) (n : _root_.Nat) (states : Option (List State))
    (enabled : Option (State → Env → Expr → Manyanlib.Ref.M Bool)) : Ctx :=
  tie Oracle.exec { modWorld Γ D ["x", "y"] with states, enabled } n

theorem toLtlWorld_w (Γ n states enabled) :
    (toLtlWorld Γ n states enabled).w = { modWorld Γ D ["x", "y"] with states, enabled } := by
  cases n <;> rfl

/-- Its temporal definitions. -/
def temporals : List _root_.String := ["Spec", "Live", "Again", "Bare"]

theorem calm_world (Γ n states enabled) : CalmWorld (toLtlWorld Γ n states enabled) temporals :=
  calmWorld_of (D := D) (vars := ["x", "y"]) (by rw [toLtlWorld_w]) (by decide +kernel)

/-- The scope `atomIn` reads an expression in, of this module, is `S`. -/
theorem sem_D {U : Type} (M : Model U) (c : Consts U) (e : Expr) : M.sem (κ M c) D e = M.den (S M c) e := by
  rw [Model.sem, scopeRec_flat D_later]
  rfl

set_option maxRecDepth 8192 in
/-- Live, of the formula `toLtl` writes of it in a context of the module's
definitions, its constants of any values `v`: each behavior satisfies it,
its atoms read as the checker's `atomIn` has them, the constants the same
values' (`constScope`, as `specSys`'s). -/
theorem Live_spec {U : Type} (M : Model U) (h : M.Axioms) (ι : _root_.String → U)
    (n : _root_.Nat) (states : Option (List State))
    (enabled : Option (State → Env → Expr → Manyanlib.Ref.M Bool)) :
    ∃ f, toLtl (toLtlWorld [] n states enabled) [] true (.op
  "=>"
  [.name "Spec",
   .op
     "~>"
     [.op "=" [.name "y", .int 0],
      .op "=" [.name "y", .int 1]]]) 0 = .ok f ∧
      ∀ b : _root_.Nat → _root_.String → U, f.Sat (fun a => stepI M (M.atomIn ι (M.constScope ι []) D a.2 a.1)) b := by
  let c : Consts U := ⟨cOf M ι [], fun _ _ => M.default⟩
  have hκ : M.constScope ι [] = κ M c := by rw [constScope_eq (by simp)]; rfl
  rw [hκ]
  have calm_world := calm_world [] n states enabled
  have hd : (toLtlWorld [] n states enabled).w.defs = (modWorld [] D ["x", "y"]).defs := by rw [toLtlWorld_w]
  have lk : ∀ x v, (modWorld [] D ["x", "y"]).defs.lookup x = some v → (toLtlWorld [] n states enabled).lookup [] x = some v :=
    fun x v h => by simp [Ctx.lookup, hd, h]
  have lk_none : ∀ x, (modWorld [] D ["x", "y"]).defs.lookup x = none → (toLtlWorld [] n states enabled).lookup [] x = none :=
    fun x h => by simp [Ctx.lookup, hd, h]
  have nf : ∀ ρ e, (toLtlWorld [] 0 none none).constLevel 100 ρ e = false → constBool (toLtlWorld [] n states enabled) ρ e = none :=
    fun ρ e h => constBool_none (by rw [toLtlWorld_w, toLtlWorld_w]) (by rw [toLtlWorld_w, toLtlWorld_w]) h
  have hA : Assumed M c := trivial
  have hr : ∀ e, (∀ y, e = .op "ENABLED" [y] → enabledMarks y = none) → M.atomIn ι (κ M c) D [] e = M.den (S M c) e :=
    fun e he => (atomIn_reads e he).trans (sem_D M c e)
  exact sat_of_writes (r := fun a => M.atomIn ι (κ M c) D a.2 a.1) (ρ := []) (k := 64)
    (writes_imp (temporal_hot calm_world (.left (by decide) (.name (d := .op
  "/\\"
  [.op
     "/\\"
     [.op
        "/\\"
        [.name "Init",
         .op
           "[]"
           [.op
              "[A]_"
              [.name "Next", .name "vars"]]],
      .op "WF_" [.name "vars", .name "Up"]],
   .op "SF_" [.name "vars", .name "A"]]) (by decide +kernel) (by decide) (.inl (lk _ _ rfl)) (.left (by decide) (.left (by decide) (.right (by decide) (by decide +kernel) (.op (n := 0) (by decide))))))) (by decide)) (writes_name (temporal_hot calm_world (.name (d := .op
  "/\\"
  [.op
     "/\\"
     [.op
        "/\\"
        [.name "Init",
         .op
           "[]"
           [.op
              "[A]_"
              [.name "Next", .name "vars"]]],
      .op "WF_" [.name "vars", .name "Up"]],
   .op "SF_" [.name "vars", .name "A"]]) (by decide +kernel) (by decide) (.inl (lk _ _ rfl)) (.left (by decide) (.left (by decide) (.right (by decide) (by decide +kernel) (.op (n := 0) (by decide)))))) (by decide)) (.inl (lk _ _ rfl)) (writes_and (temporal_hot calm_world (.left (by decide) (.left (by decide) (.right (by decide) (by decide +kernel) (.op (n := 0) (by decide))))) (by decide)) (writes_and (temporal_hot calm_world (.left (by decide) (.right (by decide) (by decide +kernel) (.op (n := 0) (by decide)))) (by decide)) (writes_and (temporal_hot calm_world (.right (by decide) (by decide +kernel) (.op (n := 0) (by decide))) (by decide)) (writes_atom (temporal_calm calm_world (by decide +kernel) 64) (reads_of_atom (nf _ _ (by decide +kernel)) (hr _ (fun _ h => by simp at h)))) (writes_box (temporal_calm calm_world (by decide +kernel) 64) (reads_of_atom (nf _ _ (by decide +kernel)) (hr _ (fun _ h => by simp at h))))) (writes_wf_den (S_none M _ "ENABLED" (by decide +kernel)) (S_none M _ "<<A>>_" (by decide +kernel)) hr rfl rfl (lk_none _ rfl) (lk_none _ rfl))) (writes_sf_den (S_none M _ "ENABLED" (by decide +kernel)) (S_none M _ "<<A>>_" (by decide +kernel)) hr rfl rfl (lk_none _ rfl) (lk_none _ rfl)))) (writes_leadsTo (temporal_calm calm_world (by decide +kernel) 64) (temporal_calm calm_world (by decide +kernel) 64) (reads_of_atom (nf _ _ (by decide +kernel)) (hr _ (fun _ h => by simp at h))) (reads_of_atom (nf _ _ (by decide +kernel)) (hr _ (fun _ h => by simp at h)))))
    (by decide) (fun b ⟨⟨⟨H0, Hb⟩, F0⟩, F1⟩ => leadsTo_sat.2 (Live_steps M c h hA b (atom_sat.1 H0) (box_sat.1 Hb) (wf_sat.1 F0) (sf_sat.1 F1)))

theorem Again_11 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Again_11 { cur := s, nxt := t }) :=
  self_imp M c [] (.op "=" [.name "y", .int 0]) (by decide +kernel)

theorem Again_qed {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_Again_11 : ∀ s t, M.holds (M.den (S M c) claim_Again_11 { cur := s, nxt := t })) :
    ∀ b, (∀ k, M.holds (M.den (S M c) (.op "[A]_" [.name "Next", .name "vars"]) (stepAt b k))) →
      M.WF (M.den (S M c) (.name "Up")) (M.den (S M c) (.name "vars")) b →
      (∀ k, M.holds (M.den (S M c) (.op "=" [.name "y", .int 0]) (stepAt b k))) →
      ∃ j, M.holds (M.den (S M c) (.op "=" [.name "y", .int 0]) (stepAt b j)) := by
  intro b Hb F0 HP
  exact (imp_lt M c h_Again_11 b 0 (HP 0)).elim fun j h => ⟨j, h.2⟩

/-- Again, of its steps, in the module's definitions. -/
theorem Again_steps {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ b, (∀ k, M.holds (M.den (S M c) (.op "[A]_" [.name "Next", .name "vars"]) (stepAt b k))) →
      M.WF (M.den (S M c) (.name "Up")) (M.den (S M c) (.name "vars")) b →
      (∀ k, M.holds (M.den (S M c) (.op "=" [.name "y", .int 0]) (stepAt b k))) →
      ∃ j, M.holds (M.den (S M c) (.op "=" [.name "y", .int 0]) (stepAt b j)) :=
  (Again_qed M c h hA (Again_11 M c h hA))

/-- Again, in the module as written. -/
theorem Again_holds {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ b, (ltlBox (sem M c (.op "[A]_" [.name "Next", .name "vars"]))).Sat (stepI M) b →
      (ltlWF M (sem M c (.name "Up")) (sem M c (.name "vars"))).Sat (stepI M) b →
      (ltlBox (sem M c (.op "=" [.name "y", .int 0]))).Sat (stepI M) b →
      (Ltl.eventually (.atom (sem M c (.op "=" [.name "y", .int 0])) true)).Sat (stepI M) b := by
  rw [sem_eq M c (.op "[A]_" [.name "Next", .name "vars"]) (by decide +kernel), sem_eq M c (.name "Up") (by decide +kernel), sem_eq M c (.name "vars") (by decide +kernel), sem_eq M c (.op "=" [.name "y", .int 0]) (by decide +kernel)]
  simpa only [atom_sat, box_sat, wf_sat, sf_sat, leadsTo_sat, and_sat, ev_sat] using Again_steps M c h hA

set_option maxRecDepth 8192 in
/-- Again, of the formula `toLtl` writes of it in a context of the module's
definitions, its constants of any values `v`: each behavior satisfies it,
its atoms read as the checker's `atomIn` has them, the constants the same
values' (`constScope`, as `specSys`'s). -/
theorem Again_spec {U : Type} (M : Model U) (h : M.Axioms) (ι : _root_.String → U)
    (n : _root_.Nat) (states : Option (List State))
    (enabled : Option (State → Env → Expr → Manyanlib.Ref.M Bool)) :
    ∃ f, toLtl (toLtlWorld [] n states enabled) [] true (.op
  "=>"
  [.op
     "/\\"
     [.op
        "/\\"
        [.op
           "[]"
           [.op "=" [.name "y", .int 0]],
         .op
           "[]"
           [.op
              "[A]_"
              [.name "Next", .name "vars"]]],
      .op "WF_" [.name "vars", .name "Up"]],
   .op
     "<>"
     [.op "=" [.name "y", .int 0]]]) 0 = .ok f ∧
      ∀ b : _root_.Nat → _root_.String → U, f.Sat (fun a => stepI M (M.atomIn ι (M.constScope ι []) D a.2 a.1)) b := by
  let c : Consts U := ⟨cOf M ι [], fun _ _ => M.default⟩
  have hκ : M.constScope ι [] = κ M c := by rw [constScope_eq (by simp)]; rfl
  rw [hκ]
  have calm_world := calm_world [] n states enabled
  have hd : (toLtlWorld [] n states enabled).w.defs = (modWorld [] D ["x", "y"]).defs := by rw [toLtlWorld_w]
  have lk : ∀ x v, (modWorld [] D ["x", "y"]).defs.lookup x = some v → (toLtlWorld [] n states enabled).lookup [] x = some v :=
    fun x v h => by simp [Ctx.lookup, hd, h]
  have lk_none : ∀ x, (modWorld [] D ["x", "y"]).defs.lookup x = none → (toLtlWorld [] n states enabled).lookup [] x = none :=
    fun x h => by simp [Ctx.lookup, hd, h]
  have nf : ∀ ρ e, (toLtlWorld [] 0 none none).constLevel 100 ρ e = false → constBool (toLtlWorld [] n states enabled) ρ e = none :=
    fun ρ e h => constBool_none (by rw [toLtlWorld_w, toLtlWorld_w]) (by rw [toLtlWorld_w, toLtlWorld_w]) h
  have hA : Assumed M c := trivial
  have hr : ∀ e, (∀ y, e = .op "ENABLED" [y] → enabledMarks y = none) → M.atomIn ι (κ M c) D [] e = M.den (S M c) e :=
    fun e he => (atomIn_reads e he).trans (sem_D M c e)
  exact sat_of_writes (r := fun a => M.atomIn ι (κ M c) D a.2 a.1) (ρ := []) (k := 64)
    (writes_imp (temporal_hot calm_world (.left (by decide) (.left (by decide) (.left (by decide) (.op (n := 0) (by decide))))) (by decide)) (writes_and (temporal_hot calm_world (.left (by decide) (.left (by decide) (.op (n := 0) (by decide)))) (by decide)) (writes_and (temporal_hot calm_world (.left (by decide) (.op (n := 0) (by decide))) (by decide)) (writes_box (temporal_calm calm_world (by decide +kernel) 64) (reads_of_atom (nf _ _ (by decide +kernel)) (hr _ (fun _ h => by simp at h)))) (writes_box (temporal_calm calm_world (by decide +kernel) 64) (reads_of_atom (nf _ _ (by decide +kernel)) (hr _ (fun _ h => by simp at h))))) (writes_wf_den (S_none M _ "ENABLED" (by decide +kernel)) (S_none M _ "<<A>>_" (by decide +kernel)) hr rfl rfl (lk_none _ rfl) (lk_none _ rfl))) (writes_eventually (temporal_calm calm_world (by decide +kernel) 64) (reads_of_atom (nf _ _ (by decide +kernel)) (hr _ (fun _ h => by simp at h)))))
    (by decide) (fun b ⟨⟨HP, Hb⟩, F0⟩ => ev_sat.2 (Again_steps M c h hA b (box_sat.1 Hb) (wf_sat.1 F0) (box_sat.1 HP)))

theorem Bare_11 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Bare_11 { cur := s, nxt := t }) :=
  self_imp M c [] (.op "=" [.name "y", .int 0]) (by decide +kernel)

theorem Bare_qed {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_Bare_11 : ∀ s t, M.holds (M.den (S M c) claim_Bare_11 { cur := s, nxt := t })) :
    ∀ b, (∀ k, M.holds (M.den (S M c) (.op "=" [.name "y", .int 0]) (stepAt b k))) →
      ∃ j, M.holds (M.den (S M c) (.op "=" [.name "y", .int 0]) (stepAt b j)) := by
  intro b  HP
  exact (imp_lt M c h_Bare_11 b 0 (HP 0)).elim fun j h => ⟨j, h.2⟩

/-- Bare, of its steps, in the module's definitions. -/
theorem Bare_steps {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ b, (∀ k, M.holds (M.den (S M c) (.op "=" [.name "y", .int 0]) (stepAt b k))) →
      ∃ j, M.holds (M.den (S M c) (.op "=" [.name "y", .int 0]) (stepAt b j)) :=
  (Bare_qed M c h hA (Bare_11 M c h hA))

/-- Bare, in the module as written. -/
theorem Bare_holds {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ b, (ltlBox (sem M c (.op "=" [.name "y", .int 0]))).Sat (stepI M) b →
      (Ltl.eventually (.atom (sem M c (.op "=" [.name "y", .int 0])) true)).Sat (stepI M) b := by
  rw [sem_eq M c (.op "=" [.name "y", .int 0]) (by decide +kernel)]
  simpa only [atom_sat, box_sat, wf_sat, sf_sat, leadsTo_sat, and_sat, ev_sat] using Bare_steps M c h hA

set_option maxRecDepth 8192 in
/-- Bare, of the formula `toLtl` writes of it in a context of the module's
definitions, its constants of any values `v`: each behavior satisfies it,
its atoms read as the checker's `atomIn` has them, the constants the same
values' (`constScope`, as `specSys`'s). -/
theorem Bare_spec {U : Type} (M : Model U) (h : M.Axioms) (ι : _root_.String → U)
    (n : _root_.Nat) (states : Option (List State))
    (enabled : Option (State → Env → Expr → Manyanlib.Ref.M Bool)) :
    ∃ f, toLtl (toLtlWorld [] n states enabled) [] true (.op
  "=>"
  [.op
     "[]"
     [.op "=" [.name "y", .int 0]],
   .op
     "<>"
     [.op "=" [.name "y", .int 0]]]) 0 = .ok f ∧
      ∀ b : _root_.Nat → _root_.String → U, f.Sat (fun a => stepI M (M.atomIn ι (M.constScope ι []) D a.2 a.1)) b := by
  let c : Consts U := ⟨cOf M ι [], fun _ _ => M.default⟩
  have hκ : M.constScope ι [] = κ M c := by rw [constScope_eq (by simp)]; rfl
  rw [hκ]
  have calm_world := calm_world [] n states enabled
  have hd : (toLtlWorld [] n states enabled).w.defs = (modWorld [] D ["x", "y"]).defs := by rw [toLtlWorld_w]
  have lk : ∀ x v, (modWorld [] D ["x", "y"]).defs.lookup x = some v → (toLtlWorld [] n states enabled).lookup [] x = some v :=
    fun x v h => by simp [Ctx.lookup, hd, h]
  have lk_none : ∀ x, (modWorld [] D ["x", "y"]).defs.lookup x = none → (toLtlWorld [] n states enabled).lookup [] x = none :=
    fun x h => by simp [Ctx.lookup, hd, h]
  have nf : ∀ ρ e, (toLtlWorld [] 0 none none).constLevel 100 ρ e = false → constBool (toLtlWorld [] n states enabled) ρ e = none :=
    fun ρ e h => constBool_none (by rw [toLtlWorld_w, toLtlWorld_w]) (by rw [toLtlWorld_w, toLtlWorld_w]) h
  have hA : Assumed M c := trivial
  have hr : ∀ e, (∀ y, e = .op "ENABLED" [y] → enabledMarks y = none) → M.atomIn ι (κ M c) D [] e = M.den (S M c) e :=
    fun e he => (atomIn_reads e he).trans (sem_D M c e)
  exact sat_of_writes (r := fun a => M.atomIn ι (κ M c) D a.2 a.1) (ρ := []) (k := 64)
    (writes_imp (temporal_hot calm_world (.left (by decide) (.op (n := 0) (by decide))) (by decide)) (writes_box (temporal_calm calm_world (by decide +kernel) 64) (reads_of_atom (nf _ _ (by decide +kernel)) (hr _ (fun _ h => by simp at h)))) (writes_eventually (temporal_calm calm_world (by decide +kernel) 64) (reads_of_atom (nf _ _ (by decide +kernel)) (hr _ (fun _ h => by simp at h)))))
    (by decide) (fun b HP => ev_sat.2 (Bare_steps M c h hA b (box_sat.1 HP)))

end SfEv
