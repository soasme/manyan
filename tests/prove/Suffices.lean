import Manyanlib.Ref.Spec.ProveFlat
import Manyanlib.Ref.Spec.OpenOnError
import Manyanlib.Ref.Spec.Induction
import Manyanlib.Ref.Spec.Tla
import Manyanlib.Ref.Spec.Liveness

/-! Goals of the theorems of module Suffices, one for each step of their
proofs: of every model of TLAPS's axioms, each constant of any value (`c`)
the assumptions hold of. Written by `manyan-sem prove`. -/

set_option linter.unusedVariables false
set_option autoImplicit false


namespace Suffices
open Manyanlib.Ref Manyanlib.Ref.Spec Manyanlib.Ref.Spec.Model
-- a theorem whose proof fails is left open, and the file builds
open Manyanlib.Ref.OpenOnError

def m : Module :=
  { name := "Suffices", extends_ := ["Naturals", "TLAPS"], consts := [], vars := [],
    arities := [], locals := [], declAt := [],
    instances := [],
    assumes := [],
    defs := [
      ("Plain", [], .bind
  (.all)
  "S"
  (.name "$any")
  (.bind
    (.all)
    "T"
    (.name "$any")
    (.op
      "=>"
      [.op
         "\\subseteq"
         [.name "S", .name "T"],
       .bind
         (.all)
         "x"
         (.name "S")
         (.op
           "\\in"
           [.name "x", .name "T"])]))),
      ("Two", [], .bind
  (.all)
  "p"
  (.op "{}" [.int 1, .int 2])
  (.op
    "=>"
    [.op "#" [.name "p", .int 1],
     .op "=" [.name "p", .int 2]])),
      ("Bad", [], .bind
  (.all)
  "p"
  (.op
    "{}"
    [.int 1, .int 2, .int 3])
  (.op
    "=>"
    [.op "#" [.name "p", .int 1],
     .op "=" [.name "p", .int 2]])),
      ("Cases", [], .bind
  (.all)
  "p"
  (.op
    "{}"
    [.int 1, .int 2, .int 3])
  (.op
    "=>"
    [.op "#" [.name "p", .int 2],
     .op
       "\\/"
       [.op "=" [.name "p", .int 1],
        .op "=" [.name "p", .int 3]]])),
      ("Cases2", [], .bind
  (.all)
  "p"
  (.op
    "{}"
    [.int 1, .int 2, .int 3])
  (.op
    "\\/"
    [.op "=" [.name "p", .int 1],
     .op "=" [.name "p", .int 3]])),
      ("Pick", [], .bind
  (.all)
  "S"
  (.name "$any")
  (.op
    "=>"
    [.bind
       (.ex)
       "y"
       (.name "S")
       (.op "=" [.name "y", .int 3]),
     .op "\\in" [.int 3, .name "S"]])),
      ("PickBad", [], .bind
  (.all)
  "S"
  (.name "$any")
  (.op
    "=>"
    [.bind
       (.ex)
       "y"
       (.name "S")
       (.op "=" [.name "y", .int 3]),
     .op "\\in" [.int 3, .name "S"]])),
      ("Take", [], .bind
  (.all)
  "S"
  (.name "$any")
  (.bind
    (.all)
    "x"
    (.name "S")
    (.op
      "\\in"
      [.name "x",
       .op
         "\\cup"
         [.name "S", .op "{}" [.int 1]]]))),
      ("Have", [], .bind
  (.all)
  "p"
  (.op "{}" [.int 1, .int 2])
  (.op
    "=>"
    [.op "#" [.name "p", .int 1],
     .op "=" [.name "p", .int 2]])),
      ("HaveBad", [], .bind
  (.all)
  "p"
  (.op "{}" [.int 1, .int 2])
  (.op
    "=>"
    [.op "#" [.name "p", .int 1],
     .op "=" [.name "p", .int 2]]))] }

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

/-- Plain == \A S : \A T : S \subseteq T => \A x \in S : x \in T -/
theorem «lookup_Plain» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Plain" = some (.exp (M.den (S M c) (.bind
  (.all)
  "S"
  (.name "$any")
  (.bind
    (.all)
    "T"
    (.name "$any")
    (.op
      "=>"
      [.op
         "\\subseteq"
         [.name "S", .name "T"],
       .bind
         (.all)
         "x"
         (.name "S")
         (.op
           "\\in"
           [.name "x", .name "T"])]))))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 3) rfl)
    (by decide +kernel)

/-- Two == \A p \in {1, 2} : p # 1 => p = 2 -/
theorem «lookup_Two» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Two" = some (.exp (M.den (S M c) (.bind
  (.all)
  "p"
  (.op "{}" [.int 1, .int 2])
  (.op
    "=>"
    [.op "#" [.name "p", .int 1],
     .op "=" [.name "p", .int 2]])))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 4) rfl)
    (by decide +kernel)

/-- Bad == \A p \in {1, 2, 3} : p # 1 => p = 2 -/
theorem «lookup_Bad» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Bad" = some (.exp (M.den (S M c) (.bind
  (.all)
  "p"
  (.op
    "{}"
    [.int 1, .int 2, .int 3])
  (.op
    "=>"
    [.op "#" [.name "p", .int 1],
     .op "=" [.name "p", .int 2]])))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 5) rfl)
    (by decide +kernel)

/-- Cases == \A p \in {1, 2, 3} : p # 2 => p = 1 \/ p = 3 -/
theorem «lookup_Cases» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Cases" = some (.exp (M.den (S M c) (.bind
  (.all)
  "p"
  (.op
    "{}"
    [.int 1, .int 2, .int 3])
  (.op
    "=>"
    [.op "#" [.name "p", .int 2],
     .op
       "\\/"
       [.op "=" [.name "p", .int 1],
        .op "=" [.name "p", .int 3]]])))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 6) rfl)
    (by decide +kernel)

/-- Cases2 == \A p \in {1, 2, 3} : p = 1 \/ p = 3 -/
theorem «lookup_Cases2» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Cases2" = some (.exp (M.den (S M c) (.bind
  (.all)
  "p"
  (.op
    "{}"
    [.int 1, .int 2, .int 3])
  (.op
    "\\/"
    [.op "=" [.name "p", .int 1],
     .op "=" [.name "p", .int 3]])))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 7) rfl)
    (by decide +kernel)

/-- Pick == \A S : (\E y \in S : y = 3) => 3 \in S -/
theorem «lookup_Pick» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Pick" = some (.exp (M.den (S M c) (.bind
  (.all)
  "S"
  (.name "$any")
  (.op
    "=>"
    [.bind
       (.ex)
       "y"
       (.name "S")
       (.op "=" [.name "y", .int 3]),
     .op "\\in" [.int 3, .name "S"]])))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 8) rfl)
    (by decide +kernel)

/-- PickBad == \A S : (\E y \in S : y = 3) => 3 \in S -/
theorem «lookup_PickBad» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "PickBad" = some (.exp (M.den (S M c) (.bind
  (.all)
  "S"
  (.name "$any")
  (.op
    "=>"
    [.bind
       (.ex)
       "y"
       (.name "S")
       (.op "=" [.name "y", .int 3]),
     .op "\\in" [.int 3, .name "S"]])))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 9) rfl)
    (by decide +kernel)

/-- Take == \A S : \A x \in S : x \in S \cup {1} -/
theorem «lookup_Take» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Take" = some (.exp (M.den (S M c) (.bind
  (.all)
  "S"
  (.name "$any")
  (.bind
    (.all)
    "x"
    (.name "S")
    (.op
      "\\in"
      [.name "x",
       .op
         "\\cup"
         [.name "S", .op "{}" [.int 1]]]))))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 10) rfl)
    (by decide +kernel)

/-- Have == \A p \in {1, 2} : p # 1 => p = 2 -/
theorem «lookup_Have» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Have" = some (.exp (M.den (S M c) (.bind
  (.all)
  "p"
  (.op "{}" [.int 1, .int 2])
  (.op
    "=>"
    [.op "#" [.name "p", .int 1],
     .op "=" [.name "p", .int 2]])))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 11) rfl)
    (by decide +kernel)

/-- HaveBad == \A p \in {1, 2} : p # 1 => p = 2 -/
theorem «lookup_HaveBad» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "HaveBad" = some (.exp (M.den (S M c) (.bind
  (.all)
  "p"
  (.op "{}" [.int 1, .int 2])
  (.op
    "=>"
    [.op "#" [.name "p", .int 1],
     .op "=" [.name "p", .int 2]])))) :=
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

/-- $any -/
theorem none_1 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "$any" = none := S_none M c _ (by decide +kernel)

/-- => -/
theorem none_2 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "=>" = none := S_none M c _ (by decide +kernel)

/-- \subseteq -/
theorem none_3 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "\\subseteq" = none := S_none M c _ (by decide +kernel)

/-- \in -/
theorem none_4 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "\\in" = none := S_none M c _ (by decide +kernel)

/-- {} -/
theorem none_5 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "{}" = none := S_none M c _ (by decide +kernel)

/-- # -/
theorem none_6 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "#" = none := S_none M c _ (by decide +kernel)

/-- = -/
theorem none_7 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "=" = none := S_none M c _ (by decide +kernel)

/-- \/ -/
theorem none_8 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "\\/" = none := S_none M c _ (by decide +kernel)

/-- \cup -/
theorem none_9 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "\\cup" = none := S_none M c _ (by decide +kernel)

/-- <1>1. SUFFICES x \in T -/
def claim_Plain_11 : Expr :=
  .op
  "=>"
  [.bind
     (.all)
     "S"
     (.name "$any")
     (.bind
       (.all)
       "T"
       (.name "$any")
       (.op
         "=>"
         [.op
            "\\subseteq"
            [.name "S", .name "T"],
          .bind
            (.all)
            "x"
            (.name "S")
            (.op
              "\\in"
              [.name "x", .name "T"])])),
   .bind
     (.all)
     "S"
     (.name "$any")
     (.bind
       (.all)
       "T"
       (.name "$any")
       (.op
         "=>"
         [.op
            "\\subseteq"
            [.name "S", .name "T"],
          .bind
            (.all)
            "x"
            (.name "S")
            (.op
              "\\in"
              [.name "x", .name "T"])]))]

/-- <1>2. x \in T -/
def claim_Plain_12 : Expr :=
  .bind
  (.all)
  "S"
  (.name "$any")
  (.bind
    (.all)
    "T"
    (.name "$any")
    (.op
      "=>"
      [.op
         "\\subseteq"
         [.name "S", .name "T"],
       .bind
         (.all)
         "x"
         (.name "S")
         (.op
           "\\in"
           [.name "x", .name "T"])]))

/-- <1> QED of THEOREM \A S : \A T : S \subseteq T => \A x \in S : x \in T -/
def claim_Plain_11_qed : Expr :=
  .bind
  (.all)
  "S"
  (.name "$any")
  (.bind
    (.all)
    "T"
    (.name "$any")
    (.op
      "=>"
      [.op
         "\\subseteq"
         [.name "S", .name "T"],
       .bind
         (.all)
         "x"
         (.name "S")
         (.op
           "\\in"
           [.name "x", .name "T"])]))

/-- QED of THEOREM \A S : \A T : S \subseteq T => \A x \in S : x \in T -/
def claim_Plain_qed : Expr :=
  .bind
  (.all)
  "S"
  (.name "$any")
  (.bind
    (.all)
    "T"
    (.name "$any")
    (.op
      "=>"
      [.op
         "\\subseteq"
         [.name "S", .name "T"],
       .bind
         (.all)
         "x"
         (.name "S")
         (.op
           "\\in"
           [.name "x", .name "T"])]))

/-- <1>1. SUFFICES \A p \in {1, 2} : p = 1 \/ p = 2 -/
def claim_Two_11 : Expr :=
  .op
  "=>"
  [.bind
     (.all)
     "p"
     (.op "{}" [.int 1, .int 2])
     (.op
       "\\/"
       [.op "=" [.name "p", .int 1],
        .op "=" [.name "p", .int 2]]),
   .bind
     (.all)
     "p"
     (.op "{}" [.int 1, .int 2])
     (.op
       "=>"
       [.op "#" [.name "p", .int 1],
        .op "=" [.name "p", .int 2]])]

/-- <1> QED of THEOREM \A p \in {1, 2} : p # 1 => p = 2 -/
def claim_Two_11_qed : Expr :=
  .bind
  (.all)
  "p"
  (.op "{}" [.int 1, .int 2])
  (.op
    "\\/"
    [.op "=" [.name "p", .int 1],
     .op "=" [.name "p", .int 2]])

/-- QED of THEOREM \A p \in {1, 2} : p # 1 => p = 2 -/
def claim_Two_qed : Expr :=
  .bind
  (.all)
  "p"
  (.op "{}" [.int 1, .int 2])
  (.op
    "=>"
    [.op "#" [.name "p", .int 1],
     .op "=" [.name "p", .int 2]])

/-- <1>1. SUFFICES \A p \in {1, 2, 3} : p \in {1, 2, 3} -/
def claim_Bad_11 : Expr :=
  .op
  "=>"
  [.bind
     (.all)
     "p"
     (.op
       "{}"
       [.int 1, .int 2, .int 3])
     (.op
       "\\in"
       [.name "p",
        .op
          "{}"
          [.int 1, .int 2, .int 3]]),
   .bind
     (.all)
     "p"
     (.op
       "{}"
       [.int 1, .int 2, .int 3])
     (.op
       "=>"
       [.op "#" [.name "p", .int 1],
        .op "=" [.name "p", .int 2]])]

/-- <1> QED of THEOREM \A p \in {1, 2, 3} : p # 1 => p = 2 -/
def claim_Bad_11_qed : Expr :=
  .bind
  (.all)
  "p"
  (.op
    "{}"
    [.int 1, .int 2, .int 3])
  (.op
    "\\in"
    [.name "p",
     .op
       "{}"
       [.int 1, .int 2, .int 3]])

/-- QED of THEOREM \A p \in {1, 2, 3} : p # 1 => p = 2 -/
def claim_Bad_qed : Expr :=
  .bind
  (.all)
  "p"
  (.op
    "{}"
    [.int 1, .int 2, .int 3])
  (.op
    "=>"
    [.op "#" [.name "p", .int 1],
     .op "=" [.name "p", .int 2]])

/-- <1>1. SUFFICES p = 1 \/ p = 3 -/
def claim_Cases_11 : Expr :=
  .op
  "=>"
  [.bind
     (.all)
     "p"
     (.op
       "{}"
       [.int 1, .int 2, .int 3])
     (.op
       "=>"
       [.op "#" [.name "p", .int 2],
        .op
          "\\/"
          [.op "=" [.name "p", .int 1],
           .op "=" [.name "p", .int 3]]]),
   .bind
     (.all)
     "p"
     (.op
       "{}"
       [.int 1, .int 2, .int 3])
     (.op
       "=>"
       [.op "#" [.name "p", .int 2],
        .op
          "\\/"
          [.op "=" [.name "p", .int 1],
           .op "=" [.name "p", .int 3]]])]

/-- <1>2. CASE p = 1 -/
def claim_Cases_12 : Expr :=
  .bind
  (.all)
  "p"
  (.op
    "{}"
    [.int 1, .int 2, .int 3])
  (.op
    "=>"
    [.op "#" [.name "p", .int 2],
     .op
       "=>"
       [.op "=" [.name "p", .int 1],
        .op
          "\\/"
          [.op "=" [.name "p", .int 1],
           .op "=" [.name "p", .int 3]]]])

/-- <1>3. CASE p = 3 -/
def claim_Cases_13 : Expr :=
  .bind
  (.all)
  "p"
  (.op
    "{}"
    [.int 1, .int 2, .int 3])
  (.op
    "=>"
    [.op "#" [.name "p", .int 2],
     .op
       "=>"
       [.op "=" [.name "p", .int 3],
        .op
          "\\/"
          [.op "=" [.name "p", .int 1],
           .op "=" [.name "p", .int 3]]]])

/-- <1> QED of THEOREM \A p \in {1, 2, 3} : p # 2 => p = 1 \/ p = 3 -/
def claim_Cases_11_qed : Expr :=
  .bind
  (.all)
  "p"
  (.op
    "{}"
    [.int 1, .int 2, .int 3])
  (.op
    "=>"
    [.op "#" [.name "p", .int 2],
     .op
       "\\/"
       [.op "=" [.name "p", .int 1],
        .op "=" [.name "p", .int 3]]])

/-- QED of THEOREM \A p \in {1, 2, 3} : p # 2 => p = 1 \/ p = 3 -/
def claim_Cases_qed : Expr :=
  .bind
  (.all)
  "p"
  (.op
    "{}"
    [.int 1, .int 2, .int 3])
  (.op
    "=>"
    [.op "#" [.name "p", .int 2],
     .op
       "\\/"
       [.op "=" [.name "p", .int 1],
        .op "=" [.name "p", .int 3]]])

/-- <1>1. SUFFICES p = 1 \/ p = 3 -/
def claim_Cases2_11 : Expr :=
  .op
  "=>"
  [.bind
     (.all)
     "p"
     (.op
       "{}"
       [.int 1, .int 2, .int 3])
     (.op
       "\\/"
       [.op "=" [.name "p", .int 1],
        .op "=" [.name "p", .int 3]]),
   .bind
     (.all)
     "p"
     (.op
       "{}"
       [.int 1, .int 2, .int 3])
     (.op
       "\\/"
       [.op "=" [.name "p", .int 1],
        .op "=" [.name "p", .int 3]])]

/-- <1>2. CASE p = 1 -/
def claim_Cases2_12 : Expr :=
  .bind
  (.all)
  "p"
  (.op
    "{}"
    [.int 1, .int 2, .int 3])
  (.op
    "=>"
    [.op "=" [.name "p", .int 1],
     .op
       "\\/"
       [.op "=" [.name "p", .int 1],
        .op "=" [.name "p", .int 3]]])

/-- <1>3. CASE p = 2 -/
def claim_Cases2_13 : Expr :=
  .bind
  (.all)
  "p"
  (.op
    "{}"
    [.int 1, .int 2, .int 3])
  (.op
    "=>"
    [.op "=" [.name "p", .int 2],
     .op
       "\\/"
       [.op "=" [.name "p", .int 1],
        .op "=" [.name "p", .int 3]]])

/-- <1> QED of THEOREM \A p \in {1, 2, 3} : p = 1 \/ p = 3 -/
def claim_Cases2_11_qed : Expr :=
  .bind
  (.all)
  "p"
  (.op
    "{}"
    [.int 1, .int 2, .int 3])
  (.op
    "\\/"
    [.op "=" [.name "p", .int 1],
     .op "=" [.name "p", .int 3]])

/-- QED of THEOREM \A p \in {1, 2, 3} : p = 1 \/ p = 3 -/
def claim_Cases2_qed : Expr :=
  .bind
  (.all)
  "p"
  (.op
    "{}"
    [.int 1, .int 2, .int 3])
  (.op
    "\\/"
    [.op "=" [.name "p", .int 1],
     .op "=" [.name "p", .int 3]])

/-- <1>1. SUFFICES 3 \in S -/
def claim_Pick_11 : Expr :=
  .op
  "=>"
  [.bind
     (.all)
     "S"
     (.name "$any")
     (.op
       "=>"
       [.bind
          (.ex)
          "y"
          (.name "S")
          (.op "=" [.name "y", .int 3]),
        .op "\\in" [.int 3, .name "S"]]),
   .bind
     (.all)
     "S"
     (.name "$any")
     (.op
       "=>"
       [.bind
          (.ex)
          "y"
          (.name "S")
          (.op "=" [.name "y", .int 3]),
        .op "\\in" [.int 3, .name "S"]])]

/-- <1>2. PICK y -/
def claim_Pick_12 : Expr :=
  .bind
  (.all)
  "S"
  (.name "$any")
  (.op
    "=>"
    [.bind
       (.ex)
       "y"
       (.name "S")
       (.op "=" [.name "y", .int 3]),
     .bind
       (.ex)
       "y"
       (.name "S")
       (.op "=" [.name "y", .int 3])])

/-- <1>3. y \in S -/
def claim_Pick_13 : Expr :=
  .bind
  (.all)
  "S"
  (.name "$any")
  (.op
    "=>"
    [.bind
       (.ex)
       "y"
       (.name "S")
       (.op "=" [.name "y", .int 3]),
     .bind
       (.all)
       "y"
       (.name "S")
       (.op
         "=>"
         [.op "=" [.name "y", .int 3],
          .op
            "\\in"
            [.name "y", .name "S"]])])

/-- <1> QED of THEOREM \A S : (\E y \in S : y = 3) => 3 \in S -/
def claim_Pick_12_qed : Expr :=
  .bind
  (.all)
  "S"
  (.name "$any")
  (.op
    "=>"
    [.bind
       (.ex)
       "y"
       (.name "S")
       (.op "=" [.name "y", .int 3]),
     .bind
       (.all)
       "y"
       (.name "S")
       (.op
         "=>"
         [.op "=" [.name "y", .int 3],
          .op "\\in" [.int 3, .name "S"]])])

/-- QED of THEOREM \A S : (\E y \in S : y = 3) => 3 \in S -/
def claim_Pick_11_qed : Expr :=
  .bind
  (.all)
  "S"
  (.name "$any")
  (.op
    "=>"
    [.bind
       (.ex)
       "y"
       (.name "S")
       (.op "=" [.name "y", .int 3]),
     .op "\\in" [.int 3, .name "S"]])

/-- QED of THEOREM \A S : (\E y \in S : y = 3) => 3 \in S -/
def claim_Pick_qed : Expr :=
  .bind
  (.all)
  "S"
  (.name "$any")
  (.op
    "=>"
    [.bind
       (.ex)
       "y"
       (.name "S")
       (.op "=" [.name "y", .int 3]),
     .op "\\in" [.int 3, .name "S"]])

/-- <1>1. SUFFICES 3 \in S -/
def claim_PickBad_11 : Expr :=
  .op
  "=>"
  [.bind
     (.all)
     "S"
     (.name "$any")
     (.op
       "=>"
       [.bind
          (.ex)
          "y"
          (.name "S")
          (.op "=" [.name "y", .int 3]),
        .op "\\in" [.int 3, .name "S"]]),
   .bind
     (.all)
     "S"
     (.name "$any")
     (.op
       "=>"
       [.bind
          (.ex)
          "y"
          (.name "S")
          (.op "=" [.name "y", .int 3]),
        .op "\\in" [.int 3, .name "S"]])]

/-- <1>2. PICK y -/
def claim_PickBad_12 : Expr :=
  .bind
  (.all)
  "S"
  (.name "$any")
  (.op
    "=>"
    [.bind
       (.ex)
       "y"
       (.name "S")
       (.op "=" [.name "y", .int 3]),
     .bind
       (.ex)
       "y"
       (.name "S")
       (.op "=" [.name "y", .int 4])])

/-- <1> QED of THEOREM \A S : (\E y \in S : y = 3) => 3 \in S -/
def claim_PickBad_12_qed : Expr :=
  .bind
  (.all)
  "S"
  (.name "$any")
  (.op
    "=>"
    [.bind
       (.ex)
       "y"
       (.name "S")
       (.op "=" [.name "y", .int 3]),
     .bind
       (.all)
       "y"
       (.name "S")
       (.op
         "=>"
         [.op "=" [.name "y", .int 4],
          .op "\\in" [.int 3, .name "S"]])])

/-- QED of THEOREM \A S : (\E y \in S : y = 3) => 3 \in S -/
def claim_PickBad_11_qed : Expr :=
  .bind
  (.all)
  "S"
  (.name "$any")
  (.op
    "=>"
    [.bind
       (.ex)
       "y"
       (.name "S")
       (.op "=" [.name "y", .int 3]),
     .op "\\in" [.int 3, .name "S"]])

/-- QED of THEOREM \A S : (\E y \in S : y = 3) => 3 \in S -/
def claim_PickBad_qed : Expr :=
  .bind
  (.all)
  "S"
  (.name "$any")
  (.op
    "=>"
    [.bind
       (.ex)
       "y"
       (.name "S")
       (.op "=" [.name "y", .int 3]),
     .op "\\in" [.int 3, .name "S"]])

/-- <1>3. x \in S -/
def claim_Take_13 : Expr :=
  .bind
  (.all)
  "S"
  (.name "$any")
  (.bind
    (.all)
    "x"
    (.name "S")
    (.op "\\in" [.name "x", .name "S"]))

/-- <1> QED of THEOREM \A S : \A x \in S : x \in S \cup {1} -/
def claim_Take_qed : Expr :=
  .bind
  (.all)
  "S"
  (.name "$any")
  (.bind
    (.all)
    "x"
    (.name "S")
    (.op
      "\\in"
      [.name "x",
       .op
         "\\cup"
         [.name "S", .op "{}" [.int 1]]]))

/-- <1>2. HAVE p # 1 -/
def claim_Have_12 : Expr :=
  .bind
  (.all)
  "p"
  (.op "{}" [.int 1, .int 2])
  (.op
    "=>"
    [.op "#" [.name "p", .int 1],
     .op "#" [.name "p", .int 1]])

/-- <1> QED of THEOREM \A p \in {1, 2} : p # 1 => p = 2 -/
def claim_Have_qed : Expr :=
  .bind
  (.all)
  "p"
  (.op "{}" [.int 1, .int 2])
  (.op
    "=>"
    [.op "#" [.name "p", .int 1],
     .op "=" [.name "p", .int 2]])

/-- <1>2. HAVE p = 1 -/
def claim_HaveBad_12 : Expr :=
  .bind
  (.all)
  "p"
  (.op "{}" [.int 1, .int 2])
  (.op
    "=>"
    [.op "#" [.name "p", .int 1],
     .op "=" [.name "p", .int 1]])

/-- <1> QED of THEOREM \A p \in {1, 2} : p # 1 => p = 2 -/
def claim_HaveBad_qed : Expr :=
  .bind
  (.all)
  "p"
  (.op "{}" [.int 1, .int 2])
  (.op
    "=>"
    [.op "#" [.name "p", .int 1],
     .op "=" [.name "p", .int 2]])

/-- Unfolds the claims, TLAPS's operators, and the definitions whose
`lookup_X` it is given: the others stay as they are, as `DEF` has it. -/
syntax (name := unfoldDefs) "unfold_defs" " [" Lean.Parser.Tactic.simpLemma,* "]" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| unfold_defs [$ls,*] $[$loc]?) => do
    -- the names as data: a quotation that lists them nests one level for each,
    -- past `maxRecDepth` for a long proof's
    let ds ← #[`Valid, `Model.den, `Model.denList, `Model.denArgs, `List.lookup, `List.map, `String.reduceBEq, `ite_true, `ite_false, `prim_other, `actOps, `free_var, `free_Nat, `free_Int, `free_BOOLEAN, `free_STRING, `prim_prime, `prim_unchanged, `prim_box, `prim_angle, `prim_enabled, `prime_step, `Model.bindParams, `List.zip, `List.zipWith_cons_cons, `List.zipWith_nil_left, `List.zipWith_nil_right, `List.length_cons, `List.length_nil, `List.replicate_zero, `List.cons_append, `List.nil_append, `List.append_nil, `List.map_cons, `List.map_nil, `Nat.reduceAdd, `Nat.reduceSub, `Model.Arg.toExp, `Model.denUpdates, `List.foldl_cons, `List.foldl_nil, `claim_Plain_11, `claim_Plain_12, `claim_Plain_11_qed, `claim_Plain_qed, `claim_Two_11, `claim_Two_11_qed, `claim_Two_qed, `claim_Bad_11, `claim_Bad_11_qed, `claim_Bad_qed, `claim_Cases_11, `claim_Cases_12, `claim_Cases_13, `claim_Cases_11_qed, `claim_Cases_qed, `claim_Cases2_11, `claim_Cases2_12, `claim_Cases2_13, `claim_Cases2_11_qed, `claim_Cases2_qed, `claim_Pick_11, `claim_Pick_12, `claim_Pick_13, `claim_Pick_12_qed, `claim_Pick_11_qed, `claim_Pick_qed, `claim_PickBad_11, `claim_PickBad_12, `claim_PickBad_12_qed, `claim_PickBad_11_qed, `claim_PickBad_qed, `claim_Take_13, `claim_Take_qed, `claim_Have_12, `claim_Have_qed, `claim_HaveBad_12, `claim_HaveBad_qed, `none_1, `none_2, `none_3, `none_4, `none_5, `none_6, `none_7, `none_8, `none_9, `tla_enum, `tla_tuple, `tla_product, `tla_if, `tla_not, `tla_conj, `tla_disj, `tla_imp, `tla_iff, `tla_eq, `tla_neq, `tla_mem, `tla_notin, `tla_subseteq, `tla_subset, `tla_supseteq, `tla_supset, `tla_cup, `tla_cap, `tla_setminus, `tla_SUBSET, `tla_UNION, `tla_DOMAIN, `tla_app, `tla_funcSet, `tla_oneArg, `tla_extend, `tla_Seq, `tla_Len, `tla_add, `tla_sub, `tla_mul, `tla_div, `tla_mod, `tla_neg, `tla_le, `tla_ge, `tla_lt, `tla_gt, `tla_intvl].mapM fun n =>
      `(Lean.Parser.Tactic.simpLemma| $(Lean.mkIdent n):ident)
    `(tactic| simp (config := { decide := true }) only [↓ Model.den_record, ↓ Model.den_recordSet, $ds,*, $ls,*] $[$loc]?)
#require_macro unfoldDefs

/-- A step's goal, and the steps it cites, unfolded (of the definitions
given) and closed by `grind`. -/
syntax "tla" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| tla [$ls,*]) => `(tactic| (unfold_defs [$ls,*] at *; tla_close h))

theorem Plain_11 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Plain_11 { cur := s, nxt := t }) :=
  self_imp M c [] (.bind
  (.all)
  "S"
  (.name "$any")
  (.bind
    (.all)
    "T"
    (.name "$any")
    (.op
      "=>"
      [.op
         "\\subseteq"
         [.name "S", .name "T"],
       .bind
         (.all)
         "x"
         (.name "S")
         (.op
           "\\in"
           [.name "x", .name "T"])]))) (by decide +kernel)

set_option maxHeartbeats 9000000 in
theorem Plain_12 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Plain_12 { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla []) | sorry

set_option maxHeartbeats 9000000 in
theorem Plain_11_qed {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_Plain_12 : ∀ s t, M.holds (M.den (S M c) claim_Plain_12 { cur := s, nxt := t })) :
    ∀ s t, M.holds (M.den (S M c) claim_Plain_11_qed { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla []) | (intro s t; have := h_Plain_12 s t; tla_bounded 4000000 (tla [])) | sorry

theorem Plain_qed {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_Plain_11 : ∀ s t, M.holds (M.den (S M c) claim_Plain_11 { cur := s, nxt := t }))
    (h_Plain_11_qed : ∀ s t, M.holds (M.den (S M c) claim_Plain_11_qed { cur := s, nxt := t })) :
    ∀ s t, M.holds (M.den (S M c) claim_Plain_qed { cur := s, nxt := t }) :=
  mp M c [] (.bind
  (.all)
  "S"
  (.name "$any")
  (.bind
    (.all)
    "T"
    (.name "$any")
    (.op
      "=>"
      [.op
         "\\subseteq"
         [.name "S", .name "T"],
       .bind
         (.all)
         "x"
         (.name "S")
         (.op
           "\\in"
           [.name "x", .name "T"])]))) (.bind
  (.all)
  "S"
  (.name "$any")
  (.bind
    (.all)
    "T"
    (.name "$any")
    (.op
      "=>"
      [.op
         "\\subseteq"
         [.name "S", .name "T"],
       .bind
         (.all)
         "x"
         (.name "S")
         (.op
           "\\in"
           [.name "x", .name "T"])]))) (by decide +kernel) h_Plain_11 h_Plain_11_qed

/-- Plain, of its steps, in the module's definitions. -/
theorem Plain_steps {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Plain_qed { cur := s, nxt := t }) :=
  (Plain_qed M c h hA (Plain_11 M c h hA) (Plain_11_qed M c h hA (Plain_12 M c h hA)))

/-- Plain, in the module as written. -/
theorem Plain_holds {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (sem M c claim_Plain_qed { cur := s, nxt := t }) := by
  rw [sem_eq M c claim_Plain_qed (by decide +kernel)]
  simpa only [atom_sat, box_sat, wf_sat, sf_sat, leadsTo_sat, and_sat] using Plain_steps M c h hA

set_option maxHeartbeats 9000000 in
theorem Two_11 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Two_11 { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla []) | sorry

set_option maxHeartbeats 9000000 in
theorem Two_11_qed {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Two_11_qed { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla []) | sorry

theorem Two_qed {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_Two_11 : ∀ s t, M.holds (M.den (S M c) claim_Two_11 { cur := s, nxt := t }))
    (h_Two_11_qed : ∀ s t, M.holds (M.den (S M c) claim_Two_11_qed { cur := s, nxt := t })) :
    ∀ s t, M.holds (M.den (S M c) claim_Two_qed { cur := s, nxt := t }) :=
  mp M c [] (.bind
  (.all)
  "p"
  (.op "{}" [.int 1, .int 2])
  (.op
    "\\/"
    [.op "=" [.name "p", .int 1],
     .op "=" [.name "p", .int 2]])) (.bind
  (.all)
  "p"
  (.op "{}" [.int 1, .int 2])
  (.op
    "=>"
    [.op "#" [.name "p", .int 1],
     .op "=" [.name "p", .int 2]])) (by decide +kernel) h_Two_11 h_Two_11_qed

/-- Two, of its steps, in the module's definitions. -/
theorem Two_steps {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Two_qed { cur := s, nxt := t }) :=
  (Two_qed M c h hA (Two_11 M c h hA) (Two_11_qed M c h hA))

/-- Two, in the module as written. -/
theorem Two_holds {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (sem M c claim_Two_qed { cur := s, nxt := t }) := by
  rw [sem_eq M c claim_Two_qed (by decide +kernel)]
  simpa only [atom_sat, box_sat, wf_sat, sf_sat, leadsTo_sat, and_sat] using Two_steps M c h hA

set_option maxHeartbeats 9000000 in
theorem Bad_11 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Bad_11 { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla []) | sorry

set_option maxHeartbeats 9000000 in
theorem Bad_11_qed {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Bad_11_qed { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla []) | sorry

theorem Bad_qed {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_Bad_11 : ∀ s t, M.holds (M.den (S M c) claim_Bad_11 { cur := s, nxt := t }))
    (h_Bad_11_qed : ∀ s t, M.holds (M.den (S M c) claim_Bad_11_qed { cur := s, nxt := t })) :
    ∀ s t, M.holds (M.den (S M c) claim_Bad_qed { cur := s, nxt := t }) :=
  mp M c [] (.bind
  (.all)
  "p"
  (.op
    "{}"
    [.int 1, .int 2, .int 3])
  (.op
    "\\in"
    [.name "p",
     .op
       "{}"
       [.int 1, .int 2, .int 3]])) (.bind
  (.all)
  "p"
  (.op
    "{}"
    [.int 1, .int 2, .int 3])
  (.op
    "=>"
    [.op "#" [.name "p", .int 1],
     .op "=" [.name "p", .int 2]])) (by decide +kernel) h_Bad_11 h_Bad_11_qed

/-- Bad, of its steps, in the module's definitions. -/
theorem Bad_steps {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Bad_qed { cur := s, nxt := t }) :=
  (Bad_qed M c h hA (Bad_11 M c h hA) (Bad_11_qed M c h hA))

/-- Bad, in the module as written. -/
theorem Bad_holds {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (sem M c claim_Bad_qed { cur := s, nxt := t }) := by
  rw [sem_eq M c claim_Bad_qed (by decide +kernel)]
  simpa only [atom_sat, box_sat, wf_sat, sf_sat, leadsTo_sat, and_sat] using Bad_steps M c h hA

theorem Cases_11 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Cases_11 { cur := s, nxt := t }) :=
  self_imp M c [] (.bind
  (.all)
  "p"
  (.op
    "{}"
    [.int 1, .int 2, .int 3])
  (.op
    "=>"
    [.op "#" [.name "p", .int 2],
     .op
       "\\/"
       [.op "=" [.name "p", .int 1],
        .op "=" [.name "p", .int 3]]])) (by decide +kernel)

set_option maxHeartbeats 9000000 in
theorem Cases_12 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Cases_12 { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla []) | sorry

set_option maxHeartbeats 9000000 in
theorem Cases_13 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Cases_13 { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla []) | sorry

set_option maxHeartbeats 9000000 in
theorem Cases_11_qed {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_Cases_12 : ∀ s t, M.holds (M.den (S M c) claim_Cases_12 { cur := s, nxt := t }))
    (h_Cases_13 : ∀ s t, M.holds (M.den (S M c) claim_Cases_13 { cur := s, nxt := t })) :
    ∀ s t, M.holds (M.den (S M c) claim_Cases_11_qed { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla []) | (intro s t; have := h_Cases_12 s t; have := h_Cases_13 s t; tla_bounded 4000000 (tla [])) | sorry

theorem Cases_qed {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_Cases_11 : ∀ s t, M.holds (M.den (S M c) claim_Cases_11 { cur := s, nxt := t }))
    (h_Cases_11_qed : ∀ s t, M.holds (M.den (S M c) claim_Cases_11_qed { cur := s, nxt := t })) :
    ∀ s t, M.holds (M.den (S M c) claim_Cases_qed { cur := s, nxt := t }) :=
  mp M c [] (.bind
  (.all)
  "p"
  (.op
    "{}"
    [.int 1, .int 2, .int 3])
  (.op
    "=>"
    [.op "#" [.name "p", .int 2],
     .op
       "\\/"
       [.op "=" [.name "p", .int 1],
        .op "=" [.name "p", .int 3]]])) (.bind
  (.all)
  "p"
  (.op
    "{}"
    [.int 1, .int 2, .int 3])
  (.op
    "=>"
    [.op "#" [.name "p", .int 2],
     .op
       "\\/"
       [.op "=" [.name "p", .int 1],
        .op "=" [.name "p", .int 3]]])) (by decide +kernel) h_Cases_11 h_Cases_11_qed

/-- Cases, of its steps, in the module's definitions. -/
theorem Cases_steps {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Cases_qed { cur := s, nxt := t }) :=
  (Cases_qed M c h hA (Cases_11 M c h hA) (Cases_11_qed M c h hA (Cases_12 M c h hA) (Cases_13 M c h hA)))

/-- Cases, in the module as written. -/
theorem Cases_holds {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (sem M c claim_Cases_qed { cur := s, nxt := t }) := by
  rw [sem_eq M c claim_Cases_qed (by decide +kernel)]
  simpa only [atom_sat, box_sat, wf_sat, sf_sat, leadsTo_sat, and_sat] using Cases_steps M c h hA

theorem Cases2_11 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Cases2_11 { cur := s, nxt := t }) :=
  self_imp M c [] (.bind
  (.all)
  "p"
  (.op
    "{}"
    [.int 1, .int 2, .int 3])
  (.op
    "\\/"
    [.op "=" [.name "p", .int 1],
     .op "=" [.name "p", .int 3]])) (by decide +kernel)

set_option maxHeartbeats 9000000 in
theorem Cases2_12 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Cases2_12 { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla []) | sorry

set_option maxHeartbeats 9000000 in
theorem Cases2_13 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Cases2_13 { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla []) | sorry

set_option maxHeartbeats 9000000 in
theorem Cases2_11_qed {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_Cases2_12 : ∀ s t, M.holds (M.den (S M c) claim_Cases2_12 { cur := s, nxt := t }))
    (h_Cases2_13 : ∀ s t, M.holds (M.den (S M c) claim_Cases2_13 { cur := s, nxt := t })) :
    ∀ s t, M.holds (M.den (S M c) claim_Cases2_11_qed { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla []) | (intro s t; have := h_Cases2_12 s t; have := h_Cases2_13 s t; tla_bounded 4000000 (tla [])) | sorry

theorem Cases2_qed {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_Cases2_11 : ∀ s t, M.holds (M.den (S M c) claim_Cases2_11 { cur := s, nxt := t }))
    (h_Cases2_11_qed : ∀ s t, M.holds (M.den (S M c) claim_Cases2_11_qed { cur := s, nxt := t })) :
    ∀ s t, M.holds (M.den (S M c) claim_Cases2_qed { cur := s, nxt := t }) :=
  mp M c [] (.bind
  (.all)
  "p"
  (.op
    "{}"
    [.int 1, .int 2, .int 3])
  (.op
    "\\/"
    [.op "=" [.name "p", .int 1],
     .op "=" [.name "p", .int 3]])) (.bind
  (.all)
  "p"
  (.op
    "{}"
    [.int 1, .int 2, .int 3])
  (.op
    "\\/"
    [.op "=" [.name "p", .int 1],
     .op "=" [.name "p", .int 3]])) (by decide +kernel) h_Cases2_11 h_Cases2_11_qed

/-- Cases2, of its steps, in the module's definitions. -/
theorem Cases2_steps {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Cases2_qed { cur := s, nxt := t }) :=
  (Cases2_qed M c h hA (Cases2_11 M c h hA) (Cases2_11_qed M c h hA (Cases2_12 M c h hA) (Cases2_13 M c h hA)))

/-- Cases2, in the module as written. -/
theorem Cases2_holds {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (sem M c claim_Cases2_qed { cur := s, nxt := t }) := by
  rw [sem_eq M c claim_Cases2_qed (by decide +kernel)]
  simpa only [atom_sat, box_sat, wf_sat, sf_sat, leadsTo_sat, and_sat] using Cases2_steps M c h hA

theorem Pick_11 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Pick_11 { cur := s, nxt := t }) :=
  self_imp M c [] (.bind
  (.all)
  "S"
  (.name "$any")
  (.op
    "=>"
    [.bind
       (.ex)
       "y"
       (.name "S")
       (.op "=" [.name "y", .int 3]),
     .op "\\in" [.int 3, .name "S"]])) (by decide +kernel)

theorem Pick_12 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Pick_12 { cur := s, nxt := t }) :=
  self_imp M c [Hyp.new "S" (.name "$any")] (.bind
  (.ex)
  "y"
  (.name "S")
  (.op "=" [.name "y", .int 3])) (by decide +kernel)

set_option maxHeartbeats 9000000 in
theorem Pick_13 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Pick_13 { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla []) | sorry

set_option maxHeartbeats 9000000 in
theorem Pick_12_qed {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_Pick_13 : ∀ s t, M.holds (M.den (S M c) claim_Pick_13 { cur := s, nxt := t })) :
    ∀ s t, M.holds (M.den (S M c) claim_Pick_12_qed { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla []) | (intro s t; have := h_Pick_13 s t; tla_bounded 4000000 (tla [])) | sorry

theorem Pick_11_qed {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_Pick_12 : ∀ s t, M.holds (M.den (S M c) claim_Pick_12 { cur := s, nxt := t }))
    (h_Pick_12_qed : ∀ s t, M.holds (M.den (S M c) claim_Pick_12_qed { cur := s, nxt := t })) :
    ∀ s t, M.holds (M.den (S M c) claim_Pick_11_qed { cur := s, nxt := t }) :=
  pick M c [Hyp.new "S" (.name "$any"),
 Hyp.fact
   (.bind
     (.ex)
     "y"
     (.name "S")
     (.op "=" [.name "y", .int 3]))] [("y", .name "S")] (.op "=" [.name "y", .int 3]) (.op "\\in" [.int 3, .name "S"]) (by decide +kernel) (by decide +kernel) h_Pick_12 h_Pick_12_qed

theorem Pick_qed {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_Pick_11 : ∀ s t, M.holds (M.den (S M c) claim_Pick_11 { cur := s, nxt := t }))
    (h_Pick_11_qed : ∀ s t, M.holds (M.den (S M c) claim_Pick_11_qed { cur := s, nxt := t })) :
    ∀ s t, M.holds (M.den (S M c) claim_Pick_qed { cur := s, nxt := t }) :=
  mp M c [] (.bind
  (.all)
  "S"
  (.name "$any")
  (.op
    "=>"
    [.bind
       (.ex)
       "y"
       (.name "S")
       (.op "=" [.name "y", .int 3]),
     .op "\\in" [.int 3, .name "S"]])) (.bind
  (.all)
  "S"
  (.name "$any")
  (.op
    "=>"
    [.bind
       (.ex)
       "y"
       (.name "S")
       (.op "=" [.name "y", .int 3]),
     .op "\\in" [.int 3, .name "S"]])) (by decide +kernel) h_Pick_11 h_Pick_11_qed

/-- Pick, of its steps, in the module's definitions. -/
theorem Pick_steps {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Pick_qed { cur := s, nxt := t }) :=
  (Pick_qed M c h hA (Pick_11 M c h hA) (Pick_11_qed M c h hA (Pick_12 M c h hA) (Pick_12_qed M c h hA (Pick_13 M c h hA))))

/-- Pick, in the module as written. -/
theorem Pick_holds {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (sem M c claim_Pick_qed { cur := s, nxt := t }) := by
  rw [sem_eq M c claim_Pick_qed (by decide +kernel)]
  simpa only [atom_sat, box_sat, wf_sat, sf_sat, leadsTo_sat, and_sat] using Pick_steps M c h hA

theorem PickBad_11 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_PickBad_11 { cur := s, nxt := t }) :=
  self_imp M c [] (.bind
  (.all)
  "S"
  (.name "$any")
  (.op
    "=>"
    [.bind
       (.ex)
       "y"
       (.name "S")
       (.op "=" [.name "y", .int 3]),
     .op "\\in" [.int 3, .name "S"]])) (by decide +kernel)

set_option maxHeartbeats 9000000 in
theorem PickBad_12 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_PickBad_12 { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla []) | sorry

set_option maxHeartbeats 9000000 in
theorem PickBad_12_qed {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_PickBad_12_qed { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla []) | sorry

theorem PickBad_11_qed {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_PickBad_12 : ∀ s t, M.holds (M.den (S M c) claim_PickBad_12 { cur := s, nxt := t }))
    (h_PickBad_12_qed : ∀ s t, M.holds (M.den (S M c) claim_PickBad_12_qed { cur := s, nxt := t })) :
    ∀ s t, M.holds (M.den (S M c) claim_PickBad_11_qed { cur := s, nxt := t }) :=
  pick M c [Hyp.new "S" (.name "$any"),
 Hyp.fact
   (.bind
     (.ex)
     "y"
     (.name "S")
     (.op "=" [.name "y", .int 3]))] [("y", .name "S")] (.op "=" [.name "y", .int 4]) (.op "\\in" [.int 3, .name "S"]) (by decide +kernel) (by decide +kernel) h_PickBad_12 h_PickBad_12_qed

theorem PickBad_qed {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_PickBad_11 : ∀ s t, M.holds (M.den (S M c) claim_PickBad_11 { cur := s, nxt := t }))
    (h_PickBad_11_qed : ∀ s t, M.holds (M.den (S M c) claim_PickBad_11_qed { cur := s, nxt := t })) :
    ∀ s t, M.holds (M.den (S M c) claim_PickBad_qed { cur := s, nxt := t }) :=
  mp M c [] (.bind
  (.all)
  "S"
  (.name "$any")
  (.op
    "=>"
    [.bind
       (.ex)
       "y"
       (.name "S")
       (.op "=" [.name "y", .int 3]),
     .op "\\in" [.int 3, .name "S"]])) (.bind
  (.all)
  "S"
  (.name "$any")
  (.op
    "=>"
    [.bind
       (.ex)
       "y"
       (.name "S")
       (.op "=" [.name "y", .int 3]),
     .op "\\in" [.int 3, .name "S"]])) (by decide +kernel) h_PickBad_11 h_PickBad_11_qed

/-- PickBad, of its steps, in the module's definitions. -/
theorem PickBad_steps {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_PickBad_qed { cur := s, nxt := t }) :=
  (PickBad_qed M c h hA (PickBad_11 M c h hA) (PickBad_11_qed M c h hA (PickBad_12 M c h hA) (PickBad_12_qed M c h hA)))

/-- PickBad, in the module as written. -/
theorem PickBad_holds {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (sem M c claim_PickBad_qed { cur := s, nxt := t }) := by
  rw [sem_eq M c claim_PickBad_qed (by decide +kernel)]
  simpa only [atom_sat, box_sat, wf_sat, sf_sat, leadsTo_sat, and_sat] using PickBad_steps M c h hA

set_option maxHeartbeats 9000000 in
theorem Take_13 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Take_13 { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla []) | sorry

set_option maxHeartbeats 9000000 in
theorem Take_qed {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_Take_13 : ∀ s t, M.holds (M.den (S M c) claim_Take_13 { cur := s, nxt := t })) :
    ∀ s t, M.holds (M.den (S M c) claim_Take_qed { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla []) | (intro s t; have := h_Take_13 s t; tla_bounded 4000000 (tla [])) | sorry

/-- Take, of its steps, in the module's definitions. -/
theorem Take_steps {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Take_qed { cur := s, nxt := t }) :=
  (Take_qed M c h hA (Take_13 M c h hA))

/-- Take, in the module as written. -/
theorem Take_holds {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (sem M c claim_Take_qed { cur := s, nxt := t }) := by
  rw [sem_eq M c claim_Take_qed (by decide +kernel)]
  simpa only [atom_sat, box_sat, wf_sat, sf_sat, leadsTo_sat, and_sat] using Take_steps M c h hA

theorem Have_12 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Have_12 { cur := s, nxt := t }) :=
  self_imp M c [Hyp.new "p" (.op "{}" [.int 1, .int 2])] (.op "#" [.name "p", .int 1]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
theorem Have_qed {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_Have_12 : ∀ s t, M.holds (M.den (S M c) claim_Have_12 { cur := s, nxt := t })) :
    ∀ s t, M.holds (M.den (S M c) claim_Have_qed { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla []) | (intro s t; have := h_Have_12 s t; tla_bounded 4000000 (tla [])) | sorry

/-- Have, of its steps, in the module's definitions. -/
theorem Have_steps {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Have_qed { cur := s, nxt := t }) :=
  (Have_qed M c h hA (Have_12 M c h hA))

/-- Have, in the module as written. -/
theorem Have_holds {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (sem M c claim_Have_qed { cur := s, nxt := t }) := by
  rw [sem_eq M c claim_Have_qed (by decide +kernel)]
  simpa only [atom_sat, box_sat, wf_sat, sf_sat, leadsTo_sat, and_sat] using Have_steps M c h hA

set_option maxHeartbeats 9000000 in
theorem HaveBad_12 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_HaveBad_12 { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla []) | sorry

set_option maxHeartbeats 9000000 in
theorem HaveBad_qed {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_HaveBad_qed { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla []) | sorry

/-- HaveBad, of its steps, in the module's definitions. -/
theorem HaveBad_steps {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_HaveBad_qed { cur := s, nxt := t }) :=
  (HaveBad_qed M c h hA)

/-- HaveBad, in the module as written. -/
theorem HaveBad_holds {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (sem M c claim_HaveBad_qed { cur := s, nxt := t }) := by
  rw [sem_eq M c claim_HaveBad_qed (by decide +kernel)]
  simpa only [atom_sat, box_sat, wf_sat, sf_sat, leadsTo_sat, and_sat] using HaveBad_steps M c h hA

end Suffices
