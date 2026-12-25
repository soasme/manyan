import Manyanlib.Ref.Spec.ProveFlat
import Manyanlib.Ref.Spec.OpenOnError
import Manyanlib.Ref.Spec.Induction
import Manyanlib.Ref.Spec.Tla
import Manyanlib.Ref.Spec.Liveness
import Manyanlib.Ref.Spec.ToLtl
import Manyanlib.Ref.Spec.ToLtlSet

/-! Goals of the theorems of module FairOne, one for each step of their
proofs: of every model of TLAPS's axioms, each constant of any value (`c`)
the assumptions hold of. Written by `manyan-sem prove`. -/

set_option linter.unusedVariables false
set_option autoImplicit false


namespace FairOne
open Manyanlib.Ref Manyanlib.Ref.Spec Manyanlib.Ref.Spec.Model
-- a theorem whose proof fails is left open, and the file builds
open Manyanlib.Ref.OpenOnError

def m : Module :=
  { name := "FairOne", extends_ := ["TLAPS"], consts := ["t", "u"], vars := ["done", "n"],
    arities := [], locals := [], declAt := [("t", 0), ("u", 0), ("done", 1), ("n", 7)],
    instances := [],
    assumes := [],
    defs := [
      ("Procs", [], .op "{}" [.name "t", .name "u"]),
      ("vars", [], .name "done"),
      ("Init", [], .op "=" [.name "done", .op "{}" []]),
      ("Step", ["p"], .op
  "/\\"
  [.op "\\notin" [.name "p", .name "done"],
   .op
     "="
     [.op "'" [.name "done"],
      .op
        "\\cup"
        [.name "done", .op "{}" [.name "p"]]]]),
      ("Next", [], .bind
  (.ex)
  "p"
  (.name "Procs")
  (.op "Step" [.name "p"])),
      ("Spec", [], .op
  "/\\"
  [.op
     "/\\"
     [.name "Init",
      .op
        "[]"
        [.op
           "[A]_"
           [.name "Next", .name "vars"]]],
   .bind
     (.all)
     "p"
     (.name "Procs")
     (.op
       "WF_"
       [.name "vars",
        .op "Step" [.name "p"]])]),
      ("Two", [], .op
  "=>"
  [.name "Spec",
   .op
     "~>"
     [.op "\\notin" [.name "t", .name "done"],
      .op "\\in" [.name "t", .name "done"]]]),
      ("Set", ["p", "y"], .op
  "/\\"
  [.op
     "/\\"
     [.op "\\notin" [.name "p", .name "n"],
      .op
        "="
        [.op "'" [.name "n"],
         .op
           "\\cup"
           [.name "n",
            .op "{}" [.name "p"]]]],
   .op "=" [.name "y", .name "y"]]),
      ("NSpec", [], .op
  "/\\"
  [.op
     "/\\"
     [.op "=" [.name "n", .op "{}" []],
      .op
        "[]"
        [.op
           "[A]_"
           [.bind
              (.ex)
              "p"
              (.op "{}" [.int 1, .int 2])
              (.op "Set" [.name "p", .int 0]),
            .name "n"]]],
   .bind
     (.all)
     "p"
     (.op "{}" [.int 1, .int 2])
     (.op
       "WF_"
       [.name "n",
        .op "Set" [.name "p", .int 0]])]),
      ("Lit", [], .op
  "=>"
  [.name "NSpec",
   .op
     "~>"
     [.op "\\notin" [.int 1, .name "n"],
      .op "\\in" [.int 1, .name "n"]]]),
      ("SSpec", [], .op
  "/\\"
  [.op
     "/\\"
     [.op "=" [.name "n", .op "{}" []],
      .op
        "[]"
        [.op
           "[A]_"
           [.bind
              (.ex)
              "p"
              (.op "{}" [.str "a", .str "b"])
              (.op "Set" [.name "p", .int 0]),
            .name "n"]]],
   .bind
     (.all)
     "p"
     (.op "{}" [.str "a", .str "b"])
     (.op
       "WF_"
       [.name "n",
        .op "Set" [.name "p", .int 0]])]),
      ("Str", [], .op
  "=>"
  [.name "SSpec",
   .op
     "~>"
     [.op "\\notin" [.str "a", .name "n"],
      .op "\\in" [.str "a", .name "n"]]])] }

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
def cnames : List _root_.String := ["t", "u"]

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
theorem D_later_15 : laterUses? (D.drop 15) = true := by decide +kernel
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

/-- Procs == {t, u} -/
theorem «lookup_Procs» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Procs" = some (.exp (M.den (S M c) (.op "{}" [.name "t", .name "u"]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 3) rfl)
    (by decide +kernel)

/-- vars == done -/
theorem «lookup_vars» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "vars" = some (.exp (M.den (S M c) (.name "done"))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 4) rfl)
    (by decide +kernel)

/-- Init == done = {} -/
theorem «lookup_Init» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Init" = some (.exp (M.den (S M c) (.op "=" [.name "done", .op "{}" []]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 5) rfl)
    (by decide +kernel)

/-- Step(p) == p \notin done /\ done' = done \cup {p} -/
theorem «lookup_Step» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Step" = some (.op fun as => M.den (M.bindParams ["p"] as ++ S M c) (.op
  "/\\"
  [.op "\\notin" [.name "p", .name "done"],
   .op
     "="
     [.op "'" [.name "done"],
      .op
        "\\cup"
        [.name "done", .op "{}" [.name "p"]]]])) :=
  lookup_flat (D := D) (ps := ["p"]) D_later D_nodup (List.mem_of_getElem? (i := 6) rfl)
    (by decide +kernel)

/-- Next == \E p \in Procs : Step(p) -/
theorem «lookup_Next» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Next" = some (.exp (M.den (S M c) (.bind
  (.ex)
  "p"
  (.name "Procs")
  (.op "Step" [.name "p"])))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 7) rfl)
    (by decide +kernel)

/-- Spec == Init /\ [] [Next]_vars /\ \A p \in Procs : WF_vars(Step(p)) -/
theorem «lookup_Spec» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Spec" = some (.exp (M.den (S M c) (.op
  "/\\"
  [.op
     "/\\"
     [.name "Init",
      .op
        "[]"
        [.op
           "[A]_"
           [.name "Next", .name "vars"]]],
   .bind
     (.all)
     "p"
     (.name "Procs")
     (.op
       "WF_"
       [.name "vars",
        .op "Step" [.name "p"]])]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 8) rfl)
    (by decide +kernel)

/-- Two == Spec => t \notin done ~> t \in done -/
theorem «lookup_Two» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Two" = some (.exp (M.den (S M c) (.op
  "=>"
  [.name "Spec",
   .op
     "~>"
     [.op "\\notin" [.name "t", .name "done"],
      .op "\\in" [.name "t", .name "done"]]]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 9) rfl)
    (by decide +kernel)

/-- Set(p, y) == p \notin n /\ n' = n \cup {p} /\ y = y -/
theorem «lookup_Set» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Set" = some (.op fun as => M.den (M.bindParams ["p", "y"] as ++ S M c) (.op
  "/\\"
  [.op
     "/\\"
     [.op "\\notin" [.name "p", .name "n"],
      .op
        "="
        [.op "'" [.name "n"],
         .op
           "\\cup"
           [.name "n",
            .op "{}" [.name "p"]]]],
   .op "=" [.name "y", .name "y"]])) :=
  lookup_flat (D := D) (ps := ["p", "y"]) D_later D_nodup (List.mem_of_getElem? (i := 10) rfl)
    (by decide +kernel)

/-- NSpec == n = {} /\ [] [\E p \in {1, 2} : Set(p, 0)]_n /\ \A p \in {1, 2} : WF_n(Set(p, 0)) -/
theorem «lookup_NSpec» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "NSpec" = some (.exp (M.den (S M c) (.op
  "/\\"
  [.op
     "/\\"
     [.op "=" [.name "n", .op "{}" []],
      .op
        "[]"
        [.op
           "[A]_"
           [.bind
              (.ex)
              "p"
              (.op "{}" [.int 1, .int 2])
              (.op "Set" [.name "p", .int 0]),
            .name "n"]]],
   .bind
     (.all)
     "p"
     (.op "{}" [.int 1, .int 2])
     (.op
       "WF_"
       [.name "n",
        .op "Set" [.name "p", .int 0]])]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 11) rfl)
    (by decide +kernel)

/-- Lit == NSpec => 1 \notin n ~> 1 \in n -/
theorem «lookup_Lit» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Lit" = some (.exp (M.den (S M c) (.op
  "=>"
  [.name "NSpec",
   .op
     "~>"
     [.op "\\notin" [.int 1, .name "n"],
      .op "\\in" [.int 1, .name "n"]]]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 12) rfl)
    (by decide +kernel)

/-- SSpec == n = {} /\ [] [\E p \in {"a", "b"} : Set(p, 0)]_n /\ \A p \in {"a", "b"} : WF_n(Set(p, 0)) -/
theorem «lookup_SSpec» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "SSpec" = some (.exp (M.den (S M c) (.op
  "/\\"
  [.op
     "/\\"
     [.op "=" [.name "n", .op "{}" []],
      .op
        "[]"
        [.op
           "[A]_"
           [.bind
              (.ex)
              "p"
              (.op "{}" [.str "a", .str "b"])
              (.op "Set" [.name "p", .int 0]),
            .name "n"]]],
   .bind
     (.all)
     "p"
     (.op "{}" [.str "a", .str "b"])
     (.op
       "WF_"
       [.name "n",
        .op "Set" [.name "p", .int 0]])]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 13) rfl)
    (by decide +kernel)

/-- Str == SSpec => "a" \notin n ~> "a" \in n -/
theorem «lookup_Str» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Str" = some (.exp (M.den (S M c) (.op
  "=>"
  [.name "SSpec",
   .op
     "~>"
     [.op "\\notin" [.str "a", .name "n"],
      .op "\\in" [.str "a", .name "n"]]]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 14) rfl)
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

theorem const_t {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "t" = some (.exp fun _ => c.val "t") :=
  constsScope_const (by decide +kernel) (by decide +kernel)

theorem const_u {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "u" = some (.exp fun _ => c.val "u") :=
  constsScope_const (by decide +kernel) (by decide +kernel)

/-- {} -/
theorem none_1 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "{}" = none := S_none M c _ (by decide +kernel)

/-- done -/
theorem none_2 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "done" = none := S_none M c _ (by decide +kernel)

/-- = -/
theorem none_3 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "=" = none := S_none M c _ (by decide +kernel)

/-- /\ -/
theorem none_4 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "/\\" = none := S_none M c _ (by decide +kernel)

/-- \notin -/
theorem none_5 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "\\notin" = none := S_none M c _ (by decide +kernel)

/-- ' -/
theorem none_6 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "'" = none := S_none M c _ (by decide +kernel)

/-- \cup -/
theorem none_7 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "\\cup" = none := S_none M c _ (by decide +kernel)

/-- [] -/
theorem none_8 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "[]" = none := S_none M c _ (by decide +kernel)

/-- [A]_ -/
theorem none_9 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "[A]_" = none := S_none M c _ (by decide +kernel)

/-- WF_ -/
theorem none_10 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "WF_" = none := S_none M c _ (by decide +kernel)

/-- => -/
theorem none_11 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "=>" = none := S_none M c _ (by decide +kernel)

/-- ~> -/
theorem none_12 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "~>" = none := S_none M c _ (by decide +kernel)

/-- \in -/
theorem none_13 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "\\in" = none := S_none M c _ (by decide +kernel)

/-- n -/
theorem none_14 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "n" = none := S_none M c _ (by decide +kernel)

/-- \/ -/
theorem none_15 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "\\/" = none := S_none M c _ (by decide +kernel)

/-- <<A>>_ -/
theorem none_16 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "<<A>>_" = none := S_none M c _ (by decide +kernel)

/-- ENABLED -/
theorem none_17 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "ENABLED" = none := S_none M c _ (by decide +kernel)

/-- <1>1. q \notin done /\ [Next]_vars => (q \notin done)' \/ (q \in done)' -/
def claim_One_11 : Expr :=
  .bind
  (.all)
  "q"
  (.name "Procs")
  (.op
    "=>"
    [.op
       "/\\"
       [.op
          "\\notin"
          [.name "q", .name "done"],
        .op
          "[A]_"
          [.name "Next", .name "vars"]],
     .op
       "\\/"
       [.op
          "'"
          [.op
             "\\notin"
             [.name "q", .name "done"]],
        .op
          "'"
          [.op
             "\\in"
             [.name "q", .name "done"]]]])

/-- <1>2. q \notin done /\ <<Next /\ Step(q)>>_vars => (q \in done)' -/
def claim_One_12 : Expr :=
  .bind
  (.all)
  "q"
  (.name "Procs")
  (.op
    "=>"
    [.op
       "/\\"
       [.op
          "\\notin"
          [.name "q", .name "done"],
        .op
          "<<A>>_"
          [.op
             "/\\"
             [.name "Next",
              .op "Step" [.name "q"]],
           .name "vars"]],
     .op
       "'"
       [.op
          "\\in"
          [.name "q", .name "done"]]])

/-- <1>3. q \notin done => ENABLED <<Step(q)>>_vars -/
def claim_One_13 : Expr :=
  .bind
  (.all)
  "q"
  (.name "Procs")
  (.op
    "=>"
    [.op "\\notin" [.name "q", .name "done"],
     .op
       "ENABLED"
       [.op
          "<<A>>_"
          [.op "Step" [.name "q"],
           .name "vars"]]])

/-- <1> QED of THEOREM \A q \in Procs : Spec => q \notin done ~> q \in done -/
def claim_One_qed : Expr :=
  .bind
  (.all)
  "q"
  (.name "Procs")
  (.op
    "=>"
    [.name "Spec",
     .op
       "~>"
       [.op
          "\\notin"
          [.name "q", .name "done"],
        .op
          "\\in"
          [.name "q", .name "done"]]])

/-- <1>0. t \in Procs -/
def claim_Two_10 : Expr :=
  .op "\\in" [.name "t", .name "Procs"]

/-- <1>1. t \notin done /\ [Next]_vars => (t \notin done)' \/ (t \in done)' -/
def claim_Two_11 : Expr :=
  .op
  "=>"
  [.op
     "/\\"
     [.op "\\notin" [.name "t", .name "done"],
      .op
        "[A]_"
        [.name "Next", .name "vars"]],
   .op
     "\\/"
     [.op
        "'"
        [.op
           "\\notin"
           [.name "t", .name "done"]],
      .op
        "'"
        [.op
           "\\in"
           [.name "t", .name "done"]]]]

/-- <1>2. t \notin done /\ <<Next /\ Step(t)>>_vars => (t \in done)' -/
def claim_Two_12 : Expr :=
  .op
  "=>"
  [.op
     "/\\"
     [.op "\\notin" [.name "t", .name "done"],
      .op
        "<<A>>_"
        [.op
           "/\\"
           [.name "Next",
            .op "Step" [.name "t"]],
         .name "vars"]],
   .op
     "'"
     [.op "\\in" [.name "t", .name "done"]]]

/-- <1>3. t \notin done => ENABLED <<Step(t)>>_vars -/
def claim_Two_13 : Expr :=
  .op
  "=>"
  [.op "\\notin" [.name "t", .name "done"],
   .op
     "ENABLED"
     [.op
        "<<A>>_"
        [.op "Step" [.name "t"],
         .name "vars"]]]

/-- <1> QED of THEOREM Spec => t \notin done ~> t \in done -/
def claim_Two_qed : Expr :=
  .op
  "=>"
  [.name "Spec",
   .op
     "~>"
     [.op "\\notin" [.name "t", .name "done"],
      .op "\\in" [.name "t", .name "done"]]]

/-- <1>0. 1 \in {1, 2} -/
def claim_Lit_10 : Expr :=
  .op
  "\\in"
  [.int 1,
   .op "{}" [.int 1, .int 2]]

/-- <1>1. 1 \notin n /\ [\E p \in {1, 2} : Set(p, 0)]_n => (1 \notin n)' \/ (1 \in n)' -/
def claim_Lit_11 : Expr :=
  .op
  "=>"
  [.op
     "/\\"
     [.op "\\notin" [.int 1, .name "n"],
      .op
        "[A]_"
        [.bind
           (.ex)
           "p"
           (.op "{}" [.int 1, .int 2])
           (.op "Set" [.name "p", .int 0]),
         .name "n"]],
   .op
     "\\/"
     [.op
        "'"
        [.op "\\notin" [.int 1, .name "n"]],
      .op
        "'"
        [.op "\\in" [.int 1, .name "n"]]]]

/-- <1>2. 1 \notin n /\ <<(\E p \in {1, 2} : Set(p, 0)) /\ Set(1, 0)>>_n => (1 \in n)' -/
def claim_Lit_12 : Expr :=
  .op
  "=>"
  [.op
     "/\\"
     [.op "\\notin" [.int 1, .name "n"],
      .op
        "<<A>>_"
        [.op
           "/\\"
           [.bind
              (.ex)
              "p"
              (.op "{}" [.int 1, .int 2])
              (.op "Set" [.name "p", .int 0]),
            .op "Set" [.int 1, .int 0]],
         .name "n"]],
   .op
     "'"
     [.op "\\in" [.int 1, .name "n"]]]

/-- <1>3. 1 \notin n => ENABLED <<Set(1, 0)>>_n -/
def claim_Lit_13 : Expr :=
  .op
  "=>"
  [.op "\\notin" [.int 1, .name "n"],
   .op
     "ENABLED"
     [.op
        "<<A>>_"
        [.op "Set" [.int 1, .int 0],
         .name "n"]]]

/-- <1> QED of THEOREM NSpec => 1 \notin n ~> 1 \in n -/
def claim_Lit_qed : Expr :=
  .op
  "=>"
  [.name "NSpec",
   .op
     "~>"
     [.op "\\notin" [.int 1, .name "n"],
      .op "\\in" [.int 1, .name "n"]]]

/-- <1>0. "a" \in {"a", "b"} -/
def claim_Str_10 : Expr :=
  .op
  "\\in"
  [.str "a",
   .op "{}" [.str "a", .str "b"]]

/-- <1>1. "a" \notin n /\ [\E p \in {"a", "b"} : Set(p, 0)]_n => ("a" \notin n)' \/ ("a" \in n)' -/
def claim_Str_11 : Expr :=
  .op
  "=>"
  [.op
     "/\\"
     [.op "\\notin" [.str "a", .name "n"],
      .op
        "[A]_"
        [.bind
           (.ex)
           "p"
           (.op "{}" [.str "a", .str "b"])
           (.op "Set" [.name "p", .int 0]),
         .name "n"]],
   .op
     "\\/"
     [.op
        "'"
        [.op "\\notin" [.str "a", .name "n"]],
      .op
        "'"
        [.op "\\in" [.str "a", .name "n"]]]]

/-- <1>2. "a" \notin n /\ <<(\E p \in {"a", "b"} : Set(p, 0)) /\ Set("a", 0)>>_n => ("a" \in n)' -/
def claim_Str_12 : Expr :=
  .op
  "=>"
  [.op
     "/\\"
     [.op "\\notin" [.str "a", .name "n"],
      .op
        "<<A>>_"
        [.op
           "/\\"
           [.bind
              (.ex)
              "p"
              (.op "{}" [.str "a", .str "b"])
              (.op "Set" [.name "p", .int 0]),
            .op "Set" [.str "a", .int 0]],
         .name "n"]],
   .op
     "'"
     [.op "\\in" [.str "a", .name "n"]]]

/-- <1>3. "a" \notin n => ENABLED <<Set("a", 0)>>_n -/
def claim_Str_13 : Expr :=
  .op
  "=>"
  [.op "\\notin" [.str "a", .name "n"],
   .op
     "ENABLED"
     [.op
        "<<A>>_"
        [.op "Set" [.str "a", .int 0],
         .name "n"]]]

/-- <1> QED of THEOREM SSpec => "a" \notin n ~> "a" \in n -/
def claim_Str_qed : Expr :=
  .op
  "=>"
  [.name "SSpec",
   .op
     "~>"
     [.op "\\notin" [.str "a", .name "n"],
      .op "\\in" [.str "a", .name "n"]]]

/-- Unfolds the claims, TLAPS's operators, and the definitions whose
`lookup_X` it is given: the others stay as they are, as `DEF` has it. -/
syntax (name := unfoldDefs) "unfold_defs" " [" Lean.Parser.Tactic.simpLemma,* "]" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| unfold_defs [$ls,*] $[$loc]?) => do
    -- the names as data: a quotation that lists them nests one level for each,
    -- past `maxRecDepth` for a long proof's
    let ds ← #[`Valid, `Model.den, `Model.denList, `Model.denArgs, `List.lookup, `List.map, `String.reduceBEq, `ite_true, `ite_false, `prim_other, `actOps, `free_var, `free_Nat, `free_Int, `free_BOOLEAN, `free_STRING, `prim_prime, `prim_unchanged, `prim_box, `prim_angle, `prim_enabled, `prime_step, `Model.bindParams, `List.zip, `List.zipWith_cons_cons, `List.zipWith_nil_left, `List.zipWith_nil_right, `List.length_cons, `List.length_nil, `List.replicate_zero, `List.cons_append, `List.nil_append, `List.append_nil, `List.map_cons, `List.map_nil, `Nat.reduceAdd, `Nat.reduceSub, `Model.Arg.toExp, `Model.denUpdates, `List.foldl_cons, `List.foldl_nil, `claim_One_11, `claim_One_12, `claim_One_13, `claim_One_qed, `claim_Two_10, `claim_Two_11, `claim_Two_12, `claim_Two_13, `claim_Two_qed, `claim_Lit_10, `claim_Lit_11, `claim_Lit_12, `claim_Lit_13, `claim_Lit_qed, `claim_Str_10, `claim_Str_11, `claim_Str_12, `claim_Str_13, `claim_Str_qed, `const_t, `const_u, `none_1, `none_2, `none_3, `none_4, `none_5, `none_6, `none_7, `none_8, `none_9, `none_10, `none_11, `none_12, `none_13, `none_14, `none_15, `none_16, `none_17, `tla_enum, `tla_tuple, `tla_product, `tla_if, `tla_not, `tla_conj, `tla_disj, `tla_imp, `tla_iff, `tla_eq, `tla_neq, `tla_mem, `tla_notin, `tla_subseteq, `tla_subset, `tla_supseteq, `tla_supset, `tla_cup, `tla_cap, `tla_setminus, `tla_SUBSET, `tla_UNION, `tla_DOMAIN, `tla_app, `tla_funcSet, `tla_oneArg, `tla_extend, `tla_Seq, `tla_Len, `tla_add, `tla_sub, `tla_mul, `tla_div, `tla_mod, `tla_neg, `tla_le, `tla_ge, `tla_lt, `tla_gt, `tla_intvl].mapM fun n =>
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
theorem One_11 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_One_11 { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla []) | sorry

set_option maxHeartbeats 9000000 in
theorem One_12 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_One_12 { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla [«lookup_vars», «lookup_Step»]) | sorry

set_option maxHeartbeats 9000000 in
theorem One_13 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_One_13 { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla [«lookup_vars», «lookup_Step»]) | sorry

theorem One_qed {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_One_11 : ∀ s t, M.holds (M.den (S M c) claim_One_11 { cur := s, nxt := t }))
    (h_One_12 : ∀ s t, M.holds (M.den (S M c) claim_One_12 { cur := s, nxt := t }))
    (h_One_13 : ∀ s t, M.holds (M.den (S M c) claim_One_13 { cur := s, nxt := t })) :
    ∀ b, M.holds (M.den (S M c) (.name "Init") (stepAt b 0)) →
      (∀ k, M.holds (M.den (S M c) (.op "[A]_" [.name "Next", .name "vars"]) (stepAt b k))) →
      (∀ u, (∀ m, M.holds (M.mem u (M.den (S M c) (.name "Procs") m))) → M.WF (M.den (("p", .exp fun _ => u) :: S M c) (.op "Step" [.name "p"])) (M.den (("p", .exp fun _ => u) :: S M c) (.name "vars")) b) →
      ∀ u, (∀ m, M.holds (M.mem u (M.den (S M c) (.name "Procs") m))) → ∀ k, M.holds (M.den (("q", .exp fun _ => u) :: S M c) (.op "\\notin" [.name "q", .name "done"]) (stepAt b k)) → ∃ j, k ≤ j ∧ M.holds (M.den (("q", .exp fun _ => u) :: S M c) (.op "\\in" [.name "q", .name "done"]) (stepAt b j)) := by
  intro b H0 Hb F0
  have G0 : ∀ u, (∀ m, M.holds (M.mem u (M.den (S M c) (.name "Procs") m))) → M.WF (M.den ((("q", .exp fun _ => u) :: S M c)) (.op "Step" [.name "q"])) (M.den ((("q", .exp fun _ => u) :: S M c)) (.name "vars")) b := fun u hu => by
    rw [den_elem (ρ := ((("q", .exp fun _ => u) :: S M c))) (ρ0 := S M c) (y := "p") (t := "q") (a := .op "Step" [.name "p"]) (a' := .op "Step" [.name "q"]) (by simp [Expr.renameTo, Expr.rename]) (e := fun _ => u) (by simp [List.lookup]) (fun z hz _ => lookup_other hz (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel),
      den_other (t := "q") (y := "p") (e := .name "vars") (by decide +kernel) (by decide +kernel)]
    exact F0 u hu
  exact wf1a M c (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) h_One_11 h_One_12 h_One_13 b Hb G0

/-- One, of its steps, in the module's definitions. -/
theorem One_steps {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ b, M.holds (M.den (S M c) (.name "Init") (stepAt b 0)) →
      (∀ k, M.holds (M.den (S M c) (.op "[A]_" [.name "Next", .name "vars"]) (stepAt b k))) →
      (∀ u, (∀ m, M.holds (M.mem u (M.den (S M c) (.name "Procs") m))) → M.WF (M.den (("p", .exp fun _ => u) :: S M c) (.op "Step" [.name "p"])) (M.den (("p", .exp fun _ => u) :: S M c) (.name "vars")) b) →
      ∀ u, (∀ m, M.holds (M.mem u (M.den (S M c) (.name "Procs") m))) → ∀ k, M.holds (M.den (("q", .exp fun _ => u) :: S M c) (.op "\\notin" [.name "q", .name "done"]) (stepAt b k)) → ∃ j, k ≤ j ∧ M.holds (M.den (("q", .exp fun _ => u) :: S M c) (.op "\\in" [.name "q", .name "done"]) (stepAt b j)) :=
  (One_qed M c h hA (One_11 M c h hA) (One_12 M c h hA) (One_13 M c h hA))

/-- One, in the module as written. -/
theorem One_holds {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ b, (Ltl.atom (sem M c (.name "Init")) true).Sat (stepI M) b →
      (ltlBox (sem M c (.op "[A]_" [.name "Next", .name "vars"]))).Sat (stepI M) b →
      (∀ u, (∀ m, M.holds (M.mem u (sem M c (.name "Procs") m))) → (ltlWF M (M.den (("p", .exp fun _ => u) :: S M c) (.op "Step" [.name "p"])) (M.den (("p", .exp fun _ => u) :: S M c) (.name "vars"))).Sat (stepI M) b) →
      ∀ u, (∀ m, M.holds (M.mem u (sem M c (.name "Procs") m))) → (ltlLeadsTo (M.den (("q", .exp fun _ => u) :: S M c) (.op "\\notin" [.name "q", .name "done"])) (M.den (("q", .exp fun _ => u) :: S M c) (.op "\\in" [.name "q", .name "done"]))).Sat (stepI M) b := by
  rw [sem_eq M c (.name "Init") (by decide +kernel), sem_eq M c (.op "[A]_" [.name "Next", .name "vars"]) (by decide +kernel), sem_eq M c (.name "Procs") (by decide +kernel)]
  simpa only [atom_sat, box_sat, wf_sat, sf_sat, leadsTo_sat, and_sat] using One_steps M c h hA

set_option maxHeartbeats 9000000 in
theorem Two_10 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Two_10 { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla [«lookup_Procs»]) | sorry

set_option maxHeartbeats 9000000 in
theorem Two_11 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Two_11 { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla []) | sorry

set_option maxHeartbeats 9000000 in
theorem Two_12 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Two_12 { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla [«lookup_vars», «lookup_Step»]) | sorry

set_option maxHeartbeats 9000000 in
theorem Two_13 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Two_13 { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla [«lookup_vars», «lookup_Step»]) | sorry

theorem Two_qed {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_Two_10 : ∀ s t, M.holds (M.den (S M c) claim_Two_10 { cur := s, nxt := t }))
    (h_Two_11 : ∀ s t, M.holds (M.den (S M c) claim_Two_11 { cur := s, nxt := t }))
    (h_Two_12 : ∀ s t, M.holds (M.den (S M c) claim_Two_12 { cur := s, nxt := t }))
    (h_Two_13 : ∀ s t, M.holds (M.den (S M c) claim_Two_13 { cur := s, nxt := t })) :
    ∀ b, M.holds (M.den (S M c) (.name "Init") (stepAt b 0)) →
      (∀ k, M.holds (M.den (S M c) (.op "[A]_" [.name "Next", .name "vars"]) (stepAt b k))) →
      (∀ u, (∀ m, M.holds (M.mem u (M.den (S M c) (.name "Procs") m))) → M.WF (M.den (("p", .exp fun _ => u) :: S M c) (.op "Step" [.name "p"])) (M.den (("p", .exp fun _ => u) :: S M c) (.name "vars")) b) →
      ∀ k, M.holds (M.den (S M c) (.op "\\notin" [.name "t", .name "done"]) (stepAt b k)) → ∃ j, k ≤ j ∧ M.holds (M.den (S M c) (.op "\\in" [.name "t", .name "done"]) (stepAt b j)) := by
  intro b H0 Hb F0 k hk
  have G0_Two_10 : M.WF (M.den (S M c) (.op "Step" [.name "t"])) (M.den (S M c) (.name "vars")) b := by
    rw [den_elem (ρ := S M c) (ρ0 := S M c) (y := "p") (t := "t") (a := .op "Step" [.name "p"]) (a' := .op "Step" [.name "t"]) (by simp [Expr.renameTo, Expr.rename]) (const_t M c) (fun _ _ _ => rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel),
      den_skip (y := "p") (w := .exp fun _ => c.val "t") (e := .name "vars") (by decide +kernel)]
    exact F0 (c.val "t") (mem_const (const_t M c) (by unfold S; exact statePred_of_scope (constsScope_state _ _ _) (by kdecide)) (S_none M c "\\in" (by decide +kernel)) h_Two_10)
  exact wf1 M c (by decide +kernel) (by decide +kernel) h_Two_11 h_Two_12 h_Two_13 b Hb G0_Two_10 k hk

/-- Two, of its steps, in the module's definitions. -/
theorem Two_steps {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ b, M.holds (M.den (S M c) (.name "Init") (stepAt b 0)) →
      (∀ k, M.holds (M.den (S M c) (.op "[A]_" [.name "Next", .name "vars"]) (stepAt b k))) →
      (∀ u, (∀ m, M.holds (M.mem u (M.den (S M c) (.name "Procs") m))) → M.WF (M.den (("p", .exp fun _ => u) :: S M c) (.op "Step" [.name "p"])) (M.den (("p", .exp fun _ => u) :: S M c) (.name "vars")) b) →
      ∀ k, M.holds (M.den (S M c) (.op "\\notin" [.name "t", .name "done"]) (stepAt b k)) → ∃ j, k ≤ j ∧ M.holds (M.den (S M c) (.op "\\in" [.name "t", .name "done"]) (stepAt b j)) :=
  (Two_qed M c h hA (Two_10 M c h hA) (Two_11 M c h hA) (Two_12 M c h hA) (Two_13 M c h hA))

/-- Two, in the module as written. -/
theorem Two_holds {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ b, (Ltl.atom (sem M c (.name "Init")) true).Sat (stepI M) b →
      (ltlBox (sem M c (.op "[A]_" [.name "Next", .name "vars"]))).Sat (stepI M) b →
      (∀ u, (∀ m, M.holds (M.mem u (sem M c (.name "Procs") m))) → (ltlWF M (M.den (("p", .exp fun _ => u) :: S M c) (.op "Step" [.name "p"])) (M.den (("p", .exp fun _ => u) :: S M c) (.name "vars"))).Sat (stepI M) b) →
      (ltlLeadsTo (sem M c (.op "\\notin" [.name "t", .name "done"])) (sem M c (.op "\\in" [.name "t", .name "done"]))).Sat (stepI M) b := by
  rw [sem_eq M c (.name "Init") (by decide +kernel), sem_eq M c (.op "[A]_" [.name "Next", .name "vars"]) (by decide +kernel), sem_eq M c (.name "Procs") (by decide +kernel), sem_eq M c (.op "\\notin" [.name "t", .name "done"]) (by decide +kernel), sem_eq M c (.op "\\in" [.name "t", .name "done"]) (by decide +kernel)]
  simpa only [atom_sat, box_sat, wf_sat, sf_sat, leadsTo_sat, and_sat] using Two_steps M c h hA

/-- The checker's context of the module's definitions, its constants
given `Γ`'s values, evaluating `n` deep, `states` and `enabled` what it has
found. -/
def toLtlWorld (Γ : List (_root_.String × Val)) (n : _root_.Nat) (states : Option (List State))
    (enabled : Option (State → Env → Expr → Manyanlib.Ref.M Bool)) : Ctx :=
  tie Oracle.exec { modWorld Γ D ["done", "n"] with states, enabled } n

theorem toLtlWorld_w (Γ n states enabled) :
    (toLtlWorld Γ n states enabled).w = { modWorld Γ D ["done", "n"] with states, enabled } := by
  cases n <;> rfl

/-- Its temporal definitions. -/
def temporals : List _root_.String := ["Spec", "Two", "NSpec", "Lit", "SSpec", "Str"]

theorem calm_world (Γ n states enabled) : CalmWorld (toLtlWorld Γ n states enabled) temporals :=
  calmWorld_of (D := D) (vars := ["done", "n"]) (by rw [toLtlWorld_w]) (by decide +kernel)

/-- The scope `atomIn` reads an expression in, of this module, is `S`. -/
theorem sem_D {U : Type} (M : Model U) (c : Consts U) (e : Expr) : M.sem (κ M c) D e = M.den (S M c) e := by
  rw [Model.sem, scopeRec_flat D_later]
  rfl

/-- The operators' parameters and sets, as ref's `kindsOf` guesses them of
the module without its temporal definitions: `modOk?` checks them. -/
def fragKinds : Kinds :=
  { params := fun x => (([("Step", [false]), ("Set", [false, false])] : List (_root_.String × List Bool)).lookup x).getD []
    sets := fun x => ([] : List _root_.String).contains x
    recs := fun x => ([] : List _root_.String).contains x }

set_option maxRecDepth 8192 in
/-- Two, of the formula `toLtl` writes of it in a context of the module's
definitions, its constants of any values `v`: each behavior satisfies it,
its atoms read as the checker's `atomIn` has them, the constants the same
values' (`constScope`, as `specSys`'s). -/
theorem Two_spec {U : Type} (M : Model U) (h : M.Axioms) (ι : _root_.String → U)
    (v0 v1 : Val) (vs_Procs : List Val) (n : _root_.Nat) (states : Option (List State))
    (enabled : Option (State → Env → Expr → Manyanlib.Ref.M Bool))
    (h_v_Procs : (toLtlWorld [("t", v0), ("u", v1)] n states enabled).ev .empty [] (.name "Procs") = .ok (.set vs_Procs))
    (hι : M.Fresh ι)
    (h_ok : modOk? fragKinds [("t", v0), ("u", v1)] (timeless temporals D) ["done", "n"] [] [] = true)
    (h_ev_Procs : (tie Oracle.exec (modWorld [("t", v0), ("u", v1)] (timeless temporals D) ["done", "n"]) n).ev (.mk [] none true) [] (.name "Procs") = .ok (.set vs_Procs)) :
    ∃ f, toLtl (toLtlWorld [("t", v0), ("u", v1)] n states enabled) [] true (.op
  "=>"
  [.name "Spec",
   .op
     "~>"
     [.op "\\notin" [.name "t", .name "done"],
      .op "\\in" [.name "t", .name "done"]]]) 0 = .ok f ∧
      ∀ b : _root_.Nat → _root_.String → U, f.Sat (fun a => stepI M (M.atomIn ι (M.constScope ι [("t", v0), ("u", v1)]) D a.2 a.1)) b := by
  let c : Consts U := ⟨cOf M ι [("t", v0), ("u", v1)], fun _ _ => M.default⟩
  have hκ : M.constScope ι [("t", v0), ("u", v1)] = κ M c := by rw [constScope_eq (by simp)]; rfl
  rw [hκ]
  have calm_world := calm_world [("t", v0), ("u", v1)] n states enabled
  have hd : (toLtlWorld [("t", v0), ("u", v1)] n states enabled).w.defs = (modWorld [("t", v0), ("u", v1)] D ["done", "n"]).defs := by rw [toLtlWorld_w]
  have lk : ∀ x v, (modWorld [("t", v0), ("u", v1)] D ["done", "n"]).defs.lookup x = some v → (toLtlWorld [("t", v0), ("u", v1)] n states enabled).lookup [] x = some v :=
    fun x v h => by simp [Ctx.lookup, hd, h]
  have lk_none : ∀ x, (modWorld [("t", v0), ("u", v1)] D ["done", "n"]).defs.lookup x = none → (toLtlWorld [("t", v0), ("u", v1)] n states enabled).lookup [] x = none :=
    fun x h => by simp [Ctx.lookup, hd, h]
  have nf : ∀ ρ e, (toLtlWorld [("t", v0), ("u", v1)] 0 none none).constLevel 100 ρ e = false → constBool (toLtlWorld [("t", v0), ("u", v1)] n states enabled) ρ e = none :=
    fun ρ e h => constBool_none (by rw [toLtlWorld_w, toLtlWorld_w]) (by rw [toLtlWorld_w, toLtlWorld_w]) h
  have hA : Assumed M c := trivial
  have hr : ∀ e, (∀ y, e = .op "ENABLED" [y] → enabledMarks y = none) → M.atomIn ι (κ M c) D [] e = M.den (S M c) e :=
    fun e he => (atomIn_reads e he).trans (sem_D M c e)
  have hS : M.scopeRec (κ M c ++ M.preludeScope) D = S M c := by
    rw [scopeRec_flat D_later]; rfl
  have hr_in : ∀ ρ e, (∀ y, e = .op "ENABLED" [y] → enabledMarks y = none) →
      M.atomIn ι (κ M c) D ρ e = M.den (M.constScope ι (vals ρ) ++ S M c) e :=
    fun ρ e he => by rw [atomIn_of_none he, semIn, hS]
  have lk_in : ∀ x w y, (y == x) = false → (modWorld [("t", v0), ("u", v1)] D ["done", "n"]).defs.lookup y = none →
      (toLtlWorld [("t", v0), ("u", v1)] n states enabled).lookup [(x, .val w)] y = none :=
    fun x w y hy h => by simp [Ctx.lookup, List.lookup, hy, hd, h]
  have hA_Procs : ∀ m, M.den (S M c) (.name "Procs") m = M.ofVal ι (.set vs_Procs) :=
    fun m => by
      unfold S; rw [← hκ]
      exact den_set_of_ev (T := temporals) h hι h_ok (.name (by decide) (by decide) (by decide)) (by decide +kernel) (by decide +kernel) (by decide +kernel) h_ev_Procs m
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
           [.name "Next", .name "vars"]]],
   .bind
     (.all)
     "p"
     (.name "Procs")
     (.op
       "WF_"
       [.name "vars",
        .op "Step" [.name "p"]])]) (by decide +kernel) (by decide) (.inl (lk _ _ rfl)) (.left (by decide) (.right (by decide) (by decide +kernel) (.op (n := 0) (by decide)))))) (by decide)) (writes_name (temporal_hot calm_world (.name (d := .op
  "/\\"
  [.op
     "/\\"
     [.name "Init",
      .op
        "[]"
        [.op
           "[A]_"
           [.name "Next", .name "vars"]]],
   .bind
     (.all)
     "p"
     (.name "Procs")
     (.op
       "WF_"
       [.name "vars",
        .op "Step" [.name "p"]])]) (by decide +kernel) (by decide) (.inl (lk _ _ rfl)) (.left (by decide) (.right (by decide) (by decide +kernel) (.op (n := 0) (by decide))))) (by decide)) (.inl (lk _ _ rfl)) (writes_and (temporal_hot calm_world (.left (by decide) (.right (by decide) (by decide +kernel) (.op (n := 0) (by decide)))) (by decide)) (writes_and (temporal_hot calm_world (.right (by decide) (by decide +kernel) (.op (n := 0) (by decide))) (by decide)) (writes_atom (temporal_calm calm_world (by decide +kernel) 64) (reads_of_atom (nf _ _ (by with_unfolding_all rfl)) (hr _ (fun _ h => by simp at h)))) (writes_box (temporal_calm calm_world (by decide +kernel) 64) (reads_of_atom (nf _ _ (by with_unfolding_all rfl)) (hr _ (fun _ h => by simp at h))))) (writes_all (x := "p") (s := .name "Procs") h_v_Procs (temporal_all calm_world (by decide +kernel) (by decide) 64) (fun w _ => writes_wf_den (Δ := ("p", .exp fun _ => M.ofVal ι w) :: S M c) (S_none M c "ENABLED" (by decide +kernel)) (S_none M c "<<A>>_" (by decide +kernel)) (hr_in [("p", .val w)]) rfl rfl (lk_in "p" w "ENABLED" rfl rfl) (lk_in "p" w "<<A>>_" rfl rfl))))) (writes_leadsTo (temporal_calm calm_world (by decide +kernel) 64) (temporal_calm calm_world (by decide +kernel) 64) (reads_of_atom (nf _ _ (by with_unfolding_all rfl)) (hr _ (fun _ h => by simp at h))) (reads_of_atom (nf _ _ (by with_unfolding_all rfl)) (hr _ (fun _ h => by simp at h)))))
    (by decide) (fun b ⟨⟨H0, Hb⟩, F0⟩ => leadsTo_sat.2 (Two_steps M c h hA b (atom_sat.1 H0) (box_sat.1 Hb) ((forall_set h ι hA_Procs _).1 (fun w hw => wf_sat.1 (F0 w hw)))))

set_option maxHeartbeats 9000000 in
theorem Lit_10 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Lit_10 { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla []) | sorry

set_option maxHeartbeats 9000000 in
theorem Lit_11 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Lit_11 { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla []) | sorry

set_option maxHeartbeats 9000000 in
theorem Lit_12 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Lit_12 { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla [«lookup_Set»]) | sorry

set_option maxHeartbeats 9000000 in
theorem Lit_13 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Lit_13 { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla [«lookup_Set»]) | sorry

theorem Lit_qed {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_Lit_10 : ∀ s t, M.holds (M.den (S M c) claim_Lit_10 { cur := s, nxt := t }))
    (h_Lit_11 : ∀ s t, M.holds (M.den (S M c) claim_Lit_11 { cur := s, nxt := t }))
    (h_Lit_12 : ∀ s t, M.holds (M.den (S M c) claim_Lit_12 { cur := s, nxt := t }))
    (h_Lit_13 : ∀ s t, M.holds (M.den (S M c) claim_Lit_13 { cur := s, nxt := t })) :
    ∀ b, M.holds (M.den (S M c) (.op "=" [.name "n", .op "{}" []]) (stepAt b 0)) →
      (∀ k, M.holds (M.den (S M c) (.op "[A]_" [.bind
  (.ex)
  "p"
  (.op "{}" [.int 1, .int 2])
  (.op "Set" [.name "p", .int 0]), .name "n"]) (stepAt b k))) →
      (∀ u, (∀ m, M.holds (M.mem u (M.den (S M c) (.op "{}" [.int 1, .int 2]) m))) → M.WF (M.den (("p", .exp fun _ => u) :: S M c) (.op "Set" [.name "p", .int 0])) (M.den (("p", .exp fun _ => u) :: S M c) (.name "n")) b) →
      ∀ k, M.holds (M.den (S M c) (.op "\\notin" [.int 1, .name "n"]) (stepAt b k)) → ∃ j, k ≤ j ∧ M.holds (M.den (S M c) (.op "\\in" [.int 1, .name "n"]) (stepAt b j)) := by
  intro b H0 Hb F0 k hk
  have G0_Lit_10 : M.WF (M.den (S M c) (.op "Set" [.int 1, .int 0])) (M.den (S M c) (.name "n")) b := by
    rw [den_lit (ρ := S M c) (y := "p") (o := "Set") (t := .int 1) (u := M.ofInt (1)) (args := [.name "p", .int 0]) (a' := .op "Set" [.int 1, .int 0]) (by simp [litArg]) rfl (fun _ => by rw [Model.den]) (by decide +kernel) (by decide +kernel),
      den_skip (y := "p") (w := .exp fun _ => M.ofInt (1)) (e := .name "n") (by decide +kernel)]
    exact F0 (M.ofInt (1)) (mem_lit (t := .int 1) (u := M.ofInt (1)) (by rw [Model.den]) (by unfold S; exact statePred_of_scope (constsScope_state _ _ _) (by kdecide)) (S_none M c "\\in" (by decide +kernel)) h_Lit_10)
  exact wf1 M c (by decide +kernel) (by decide +kernel) h_Lit_11 h_Lit_12 h_Lit_13 b Hb G0_Lit_10 k hk

/-- Lit, of its steps, in the module's definitions. -/
theorem Lit_steps {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ b, M.holds (M.den (S M c) (.op "=" [.name "n", .op "{}" []]) (stepAt b 0)) →
      (∀ k, M.holds (M.den (S M c) (.op "[A]_" [.bind
  (.ex)
  "p"
  (.op "{}" [.int 1, .int 2])
  (.op "Set" [.name "p", .int 0]), .name "n"]) (stepAt b k))) →
      (∀ u, (∀ m, M.holds (M.mem u (M.den (S M c) (.op "{}" [.int 1, .int 2]) m))) → M.WF (M.den (("p", .exp fun _ => u) :: S M c) (.op "Set" [.name "p", .int 0])) (M.den (("p", .exp fun _ => u) :: S M c) (.name "n")) b) →
      ∀ k, M.holds (M.den (S M c) (.op "\\notin" [.int 1, .name "n"]) (stepAt b k)) → ∃ j, k ≤ j ∧ M.holds (M.den (S M c) (.op "\\in" [.int 1, .name "n"]) (stepAt b j)) :=
  (Lit_qed M c h hA (Lit_10 M c h hA) (Lit_11 M c h hA) (Lit_12 M c h hA) (Lit_13 M c h hA))

/-- Lit, in the module as written. -/
theorem Lit_holds {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ b, (Ltl.atom (sem M c (.op "=" [.name "n", .op "{}" []])) true).Sat (stepI M) b →
      (ltlBox (sem M c (.op "[A]_" [.bind
  (.ex)
  "p"
  (.op "{}" [.int 1, .int 2])
  (.op "Set" [.name "p", .int 0]), .name "n"]))).Sat (stepI M) b →
      (∀ u, (∀ m, M.holds (M.mem u (sem M c (.op "{}" [.int 1, .int 2]) m))) → (ltlWF M (M.den (("p", .exp fun _ => u) :: S M c) (.op "Set" [.name "p", .int 0])) (M.den (("p", .exp fun _ => u) :: S M c) (.name "n"))).Sat (stepI M) b) →
      (ltlLeadsTo (sem M c (.op "\\notin" [.int 1, .name "n"])) (sem M c (.op "\\in" [.int 1, .name "n"]))).Sat (stepI M) b := by
  rw [sem_eq M c (.op "=" [.name "n", .op "{}" []]) (by decide +kernel), sem_eq M c (.op "[A]_" [.bind
  (.ex)
  "p"
  (.op "{}" [.int 1, .int 2])
  (.op "Set" [.name "p", .int 0]), .name "n"]) (by decide +kernel), sem_eq M c (.op "{}" [.int 1, .int 2]) (by decide +kernel), sem_eq M c (.op "\\notin" [.int 1, .name "n"]) (by decide +kernel), sem_eq M c (.op "\\in" [.int 1, .name "n"]) (by decide +kernel)]
  simpa only [atom_sat, box_sat, wf_sat, sf_sat, leadsTo_sat, and_sat] using Lit_steps M c h hA

set_option maxRecDepth 8192 in
/-- Lit, of the formula `toLtl` writes of it in a context of the module's
definitions, its constants of any values `v`: each behavior satisfies it,
its atoms read as the checker's `atomIn` has them, the constants the same
values' (`constScope`, as `specSys`'s). -/
theorem Lit_spec {U : Type} (M : Model U) (h : M.Axioms) (ι : _root_.String → U)
    (v0 v1 : Val) (vs_LitAt1 : List Val) (n : _root_.Nat) (states : Option (List State))
    (enabled : Option (State → Env → Expr → Manyanlib.Ref.M Bool))
    (h_v_LitAt1 : (toLtlWorld [("t", v0), ("u", v1)] n states enabled).ev .empty [] (.op "{}" [.int 1, .int 2]) = .ok (.set vs_LitAt1))
    (hι : M.Fresh ι)
    (h_ok : modOk? fragKinds [("t", v0), ("u", v1)] (timeless temporals D) ["done", "n"] [] [] = true)
    (h_set_LitAt1 : setE? fragKinds (opsOf (timeless temporals D) []) [] (.op "{}" [.int 1, .int 2]) = true)
    (h_ev_LitAt1 : (tie Oracle.exec (modWorld [("t", v0), ("u", v1)] (timeless temporals D) ["done", "n"]) n).ev (.mk [] none true) [] (.op "{}" [.int 1, .int 2]) = .ok (.set vs_LitAt1)) :
    ∃ f, toLtl (toLtlWorld [("t", v0), ("u", v1)] n states enabled) [] true (.op
  "=>"
  [.name "NSpec",
   .op
     "~>"
     [.op "\\notin" [.int 1, .name "n"],
      .op "\\in" [.int 1, .name "n"]]]) 0 = .ok f ∧
      ∀ b : _root_.Nat → _root_.String → U, f.Sat (fun a => stepI M (M.atomIn ι (M.constScope ι [("t", v0), ("u", v1)]) D a.2 a.1)) b := by
  let c : Consts U := ⟨cOf M ι [("t", v0), ("u", v1)], fun _ _ => M.default⟩
  have hκ : M.constScope ι [("t", v0), ("u", v1)] = κ M c := by rw [constScope_eq (by simp)]; rfl
  rw [hκ]
  have calm_world := calm_world [("t", v0), ("u", v1)] n states enabled
  have hd : (toLtlWorld [("t", v0), ("u", v1)] n states enabled).w.defs = (modWorld [("t", v0), ("u", v1)] D ["done", "n"]).defs := by rw [toLtlWorld_w]
  have lk : ∀ x v, (modWorld [("t", v0), ("u", v1)] D ["done", "n"]).defs.lookup x = some v → (toLtlWorld [("t", v0), ("u", v1)] n states enabled).lookup [] x = some v :=
    fun x v h => by simp [Ctx.lookup, hd, h]
  have lk_none : ∀ x, (modWorld [("t", v0), ("u", v1)] D ["done", "n"]).defs.lookup x = none → (toLtlWorld [("t", v0), ("u", v1)] n states enabled).lookup [] x = none :=
    fun x h => by simp [Ctx.lookup, hd, h]
  have nf : ∀ ρ e, (toLtlWorld [("t", v0), ("u", v1)] 0 none none).constLevel 100 ρ e = false → constBool (toLtlWorld [("t", v0), ("u", v1)] n states enabled) ρ e = none :=
    fun ρ e h => constBool_none (by rw [toLtlWorld_w, toLtlWorld_w]) (by rw [toLtlWorld_w, toLtlWorld_w]) h
  have hA : Assumed M c := trivial
  have hr : ∀ e, (∀ y, e = .op "ENABLED" [y] → enabledMarks y = none) → M.atomIn ι (κ M c) D [] e = M.den (S M c) e :=
    fun e he => (atomIn_reads e he).trans (sem_D M c e)
  have hS : M.scopeRec (κ M c ++ M.preludeScope) D = S M c := by
    rw [scopeRec_flat D_later]; rfl
  have hr_in : ∀ ρ e, (∀ y, e = .op "ENABLED" [y] → enabledMarks y = none) →
      M.atomIn ι (κ M c) D ρ e = M.den (M.constScope ι (vals ρ) ++ S M c) e :=
    fun ρ e he => by rw [atomIn_of_none he, semIn, hS]
  have lk_in : ∀ x w y, (y == x) = false → (modWorld [("t", v0), ("u", v1)] D ["done", "n"]).defs.lookup y = none →
      (toLtlWorld [("t", v0), ("u", v1)] n states enabled).lookup [(x, .val w)] y = none :=
    fun x w y hy h => by simp [Ctx.lookup, List.lookup, hy, hd, h]
  have hA_LitAt1 : ∀ m, M.den (S M c) (.op "{}" [.int 1, .int 2]) m = M.ofVal ι (.set vs_LitAt1) :=
    fun m => by
      unfold S; rw [← hκ]
      exact den_set_of_ev (T := temporals) h hι h_ok (setE?_sound h_set_LitAt1) (by decide +kernel) (by decide +kernel) (by decide +kernel) h_ev_LitAt1 m
  exact sat_of_writes (r := fun a => M.atomIn ι (κ M c) D a.2 a.1) (ρ := []) (k := 64)
    (writes_imp (temporal_hot calm_world (.left (by decide) (.name (d := .op
  "/\\"
  [.op
     "/\\"
     [.op "=" [.name "n", .op "{}" []],
      .op
        "[]"
        [.op
           "[A]_"
           [.bind
              (.ex)
              "p"
              (.op "{}" [.int 1, .int 2])
              (.op "Set" [.name "p", .int 0]),
            .name "n"]]],
   .bind
     (.all)
     "p"
     (.op "{}" [.int 1, .int 2])
     (.op
       "WF_"
       [.name "n",
        .op "Set" [.name "p", .int 0]])]) (by decide +kernel) (by decide) (.inl (lk _ _ rfl)) (.left (by decide) (.right (by decide) (by decide +kernel) (.op (n := 0) (by decide)))))) (by decide)) (writes_name (temporal_hot calm_world (.name (d := .op
  "/\\"
  [.op
     "/\\"
     [.op "=" [.name "n", .op "{}" []],
      .op
        "[]"
        [.op
           "[A]_"
           [.bind
              (.ex)
              "p"
              (.op "{}" [.int 1, .int 2])
              (.op "Set" [.name "p", .int 0]),
            .name "n"]]],
   .bind
     (.all)
     "p"
     (.op "{}" [.int 1, .int 2])
     (.op
       "WF_"
       [.name "n",
        .op "Set" [.name "p", .int 0]])]) (by decide +kernel) (by decide) (.inl (lk _ _ rfl)) (.left (by decide) (.right (by decide) (by decide +kernel) (.op (n := 0) (by decide))))) (by decide)) (.inl (lk _ _ rfl)) (writes_and (temporal_hot calm_world (.left (by decide) (.right (by decide) (by decide +kernel) (.op (n := 0) (by decide)))) (by decide)) (writes_and (temporal_hot calm_world (.right (by decide) (by decide +kernel) (.op (n := 0) (by decide))) (by decide)) (writes_atom (temporal_calm calm_world (by decide +kernel) 64) (reads_of_atom (nf _ _ (by with_unfolding_all rfl)) (hr _ (fun _ h => by simp at h)))) (writes_box (temporal_calm calm_world (by decide +kernel) 64) (reads_of_atom (nf _ _ (by with_unfolding_all rfl)) (hr _ (fun _ h => by simp at h))))) (writes_all (x := "p") (s := .op "{}" [.int 1, .int 2]) h_v_LitAt1 (temporal_all calm_world (by decide +kernel) (by decide) 64) (fun w _ => writes_wf_den (Δ := ("p", .exp fun _ => M.ofVal ι w) :: S M c) (S_none M c "ENABLED" (by decide +kernel)) (S_none M c "<<A>>_" (by decide +kernel)) (hr_in [("p", .val w)]) rfl rfl (lk_in "p" w "ENABLED" rfl rfl) (lk_in "p" w "<<A>>_" rfl rfl))))) (writes_leadsTo (temporal_calm calm_world (by decide +kernel) 64) (temporal_calm calm_world (by decide +kernel) 64) (reads_of_atom (nf _ _ (by with_unfolding_all rfl)) (hr _ (fun _ h => by simp at h))) (reads_of_atom (nf _ _ (by with_unfolding_all rfl)) (hr _ (fun _ h => by simp at h)))))
    (by decide) (fun b ⟨⟨H0, Hb⟩, F0⟩ => leadsTo_sat.2 (Lit_steps M c h hA b (atom_sat.1 H0) (box_sat.1 Hb) ((forall_set h ι hA_LitAt1 _).1 (fun w hw => wf_sat.1 (F0 w hw)))))

set_option maxHeartbeats 9000000 in
theorem Str_10 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Str_10 { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla []) | sorry

set_option maxHeartbeats 9000000 in
theorem Str_11 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Str_11 { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla []) | sorry

set_option maxHeartbeats 9000000 in
theorem Str_12 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Str_12 { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla [«lookup_Set»]) | sorry

set_option maxHeartbeats 9000000 in
theorem Str_13 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Str_13 { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla [«lookup_Set»]) | sorry

theorem Str_qed {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_Str_10 : ∀ s t, M.holds (M.den (S M c) claim_Str_10 { cur := s, nxt := t }))
    (h_Str_11 : ∀ s t, M.holds (M.den (S M c) claim_Str_11 { cur := s, nxt := t }))
    (h_Str_12 : ∀ s t, M.holds (M.den (S M c) claim_Str_12 { cur := s, nxt := t }))
    (h_Str_13 : ∀ s t, M.holds (M.den (S M c) claim_Str_13 { cur := s, nxt := t })) :
    ∀ b, M.holds (M.den (S M c) (.op "=" [.name "n", .op "{}" []]) (stepAt b 0)) →
      (∀ k, M.holds (M.den (S M c) (.op "[A]_" [.bind
  (.ex)
  "p"
  (.op "{}" [.str "a", .str "b"])
  (.op "Set" [.name "p", .int 0]), .name "n"]) (stepAt b k))) →
      (∀ u, (∀ m, M.holds (M.mem u (M.den (S M c) (.op "{}" [.str "a", .str "b"]) m))) → M.WF (M.den (("p", .exp fun _ => u) :: S M c) (.op "Set" [.name "p", .int 0])) (M.den (("p", .exp fun _ => u) :: S M c) (.name "n")) b) →
      ∀ k, M.holds (M.den (S M c) (.op "\\notin" [.str "a", .name "n"]) (stepAt b k)) → ∃ j, k ≤ j ∧ M.holds (M.den (S M c) (.op "\\in" [.str "a", .name "n"]) (stepAt b j)) := by
  intro b H0 Hb F0 k hk
  have G0_Str_10 : M.WF (M.den (S M c) (.op "Set" [.str "a", .int 0])) (M.den (S M c) (.name "n")) b := by
    rw [den_lit (ρ := S M c) (y := "p") (o := "Set") (t := .str "a") (u := M.str "a") (args := [.name "p", .int 0]) (a' := .op "Set" [.str "a", .int 0]) (by simp [litArg]) rfl (fun _ => by rw [Model.den]) (by decide +kernel) (by decide +kernel),
      den_skip (y := "p") (w := .exp fun _ => M.str "a") (e := .name "n") (by decide +kernel)]
    exact F0 (M.str "a") (mem_lit (t := .str "a") (u := M.str "a") (by rw [Model.den]) (by unfold S; exact statePred_of_scope (constsScope_state _ _ _) (by kdecide)) (S_none M c "\\in" (by decide +kernel)) h_Str_10)
  exact wf1 M c (by decide +kernel) (by decide +kernel) h_Str_11 h_Str_12 h_Str_13 b Hb G0_Str_10 k hk

/-- Str, of its steps, in the module's definitions. -/
theorem Str_steps {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ b, M.holds (M.den (S M c) (.op "=" [.name "n", .op "{}" []]) (stepAt b 0)) →
      (∀ k, M.holds (M.den (S M c) (.op "[A]_" [.bind
  (.ex)
  "p"
  (.op "{}" [.str "a", .str "b"])
  (.op "Set" [.name "p", .int 0]), .name "n"]) (stepAt b k))) →
      (∀ u, (∀ m, M.holds (M.mem u (M.den (S M c) (.op "{}" [.str "a", .str "b"]) m))) → M.WF (M.den (("p", .exp fun _ => u) :: S M c) (.op "Set" [.name "p", .int 0])) (M.den (("p", .exp fun _ => u) :: S M c) (.name "n")) b) →
      ∀ k, M.holds (M.den (S M c) (.op "\\notin" [.str "a", .name "n"]) (stepAt b k)) → ∃ j, k ≤ j ∧ M.holds (M.den (S M c) (.op "\\in" [.str "a", .name "n"]) (stepAt b j)) :=
  (Str_qed M c h hA (Str_10 M c h hA) (Str_11 M c h hA) (Str_12 M c h hA) (Str_13 M c h hA))

/-- Str, in the module as written. -/
theorem Str_holds {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ b, (Ltl.atom (sem M c (.op "=" [.name "n", .op "{}" []])) true).Sat (stepI M) b →
      (ltlBox (sem M c (.op "[A]_" [.bind
  (.ex)
  "p"
  (.op "{}" [.str "a", .str "b"])
  (.op "Set" [.name "p", .int 0]), .name "n"]))).Sat (stepI M) b →
      (∀ u, (∀ m, M.holds (M.mem u (sem M c (.op "{}" [.str "a", .str "b"]) m))) → (ltlWF M (M.den (("p", .exp fun _ => u) :: S M c) (.op "Set" [.name "p", .int 0])) (M.den (("p", .exp fun _ => u) :: S M c) (.name "n"))).Sat (stepI M) b) →
      (ltlLeadsTo (sem M c (.op "\\notin" [.str "a", .name "n"])) (sem M c (.op "\\in" [.str "a", .name "n"]))).Sat (stepI M) b := by
  rw [sem_eq M c (.op "=" [.name "n", .op "{}" []]) (by decide +kernel), sem_eq M c (.op "[A]_" [.bind
  (.ex)
  "p"
  (.op "{}" [.str "a", .str "b"])
  (.op "Set" [.name "p", .int 0]), .name "n"]) (by decide +kernel), sem_eq M c (.op "{}" [.str "a", .str "b"]) (by decide +kernel), sem_eq M c (.op "\\notin" [.str "a", .name "n"]) (by decide +kernel), sem_eq M c (.op "\\in" [.str "a", .name "n"]) (by decide +kernel)]
  simpa only [atom_sat, box_sat, wf_sat, sf_sat, leadsTo_sat, and_sat] using Str_steps M c h hA

set_option maxRecDepth 8192 in
/-- Str, of the formula `toLtl` writes of it in a context of the module's
definitions, its constants of any values `v`: each behavior satisfies it,
its atoms read as the checker's `atomIn` has them, the constants the same
values' (`constScope`, as `specSys`'s). -/
theorem Str_spec {U : Type} (M : Model U) (h : M.Axioms) (ι : _root_.String → U)
    (v0 v1 : Val) (vs_StrAt1 : List Val) (n : _root_.Nat) (states : Option (List State))
    (enabled : Option (State → Env → Expr → Manyanlib.Ref.M Bool))
    (h_v_StrAt1 : (toLtlWorld [("t", v0), ("u", v1)] n states enabled).ev .empty [] (.op "{}" [.str "a", .str "b"]) = .ok (.set vs_StrAt1))
    (hι : M.Fresh ι)
    (h_ok : modOk? fragKinds [("t", v0), ("u", v1)] (timeless temporals D) ["done", "n"] [] [] = true)
    (h_set_StrAt1 : setE? fragKinds (opsOf (timeless temporals D) []) [] (.op "{}" [.str "a", .str "b"]) = true)
    (h_ev_StrAt1 : (tie Oracle.exec (modWorld [("t", v0), ("u", v1)] (timeless temporals D) ["done", "n"]) n).ev (.mk [] none true) [] (.op "{}" [.str "a", .str "b"]) = .ok (.set vs_StrAt1)) :
    ∃ f, toLtl (toLtlWorld [("t", v0), ("u", v1)] n states enabled) [] true (.op
  "=>"
  [.name "SSpec",
   .op
     "~>"
     [.op "\\notin" [.str "a", .name "n"],
      .op "\\in" [.str "a", .name "n"]]]) 0 = .ok f ∧
      ∀ b : _root_.Nat → _root_.String → U, f.Sat (fun a => stepI M (M.atomIn ι (M.constScope ι [("t", v0), ("u", v1)]) D a.2 a.1)) b := by
  let c : Consts U := ⟨cOf M ι [("t", v0), ("u", v1)], fun _ _ => M.default⟩
  have hκ : M.constScope ι [("t", v0), ("u", v1)] = κ M c := by rw [constScope_eq (by simp)]; rfl
  rw [hκ]
  have calm_world := calm_world [("t", v0), ("u", v1)] n states enabled
  have hd : (toLtlWorld [("t", v0), ("u", v1)] n states enabled).w.defs = (modWorld [("t", v0), ("u", v1)] D ["done", "n"]).defs := by rw [toLtlWorld_w]
  have lk : ∀ x v, (modWorld [("t", v0), ("u", v1)] D ["done", "n"]).defs.lookup x = some v → (toLtlWorld [("t", v0), ("u", v1)] n states enabled).lookup [] x = some v :=
    fun x v h => by simp [Ctx.lookup, hd, h]
  have lk_none : ∀ x, (modWorld [("t", v0), ("u", v1)] D ["done", "n"]).defs.lookup x = none → (toLtlWorld [("t", v0), ("u", v1)] n states enabled).lookup [] x = none :=
    fun x h => by simp [Ctx.lookup, hd, h]
  have nf : ∀ ρ e, (toLtlWorld [("t", v0), ("u", v1)] 0 none none).constLevel 100 ρ e = false → constBool (toLtlWorld [("t", v0), ("u", v1)] n states enabled) ρ e = none :=
    fun ρ e h => constBool_none (by rw [toLtlWorld_w, toLtlWorld_w]) (by rw [toLtlWorld_w, toLtlWorld_w]) h
  have hA : Assumed M c := trivial
  have hr : ∀ e, (∀ y, e = .op "ENABLED" [y] → enabledMarks y = none) → M.atomIn ι (κ M c) D [] e = M.den (S M c) e :=
    fun e he => (atomIn_reads e he).trans (sem_D M c e)
  have hS : M.scopeRec (κ M c ++ M.preludeScope) D = S M c := by
    rw [scopeRec_flat D_later]; rfl
  have hr_in : ∀ ρ e, (∀ y, e = .op "ENABLED" [y] → enabledMarks y = none) →
      M.atomIn ι (κ M c) D ρ e = M.den (M.constScope ι (vals ρ) ++ S M c) e :=
    fun ρ e he => by rw [atomIn_of_none he, semIn, hS]
  have lk_in : ∀ x w y, (y == x) = false → (modWorld [("t", v0), ("u", v1)] D ["done", "n"]).defs.lookup y = none →
      (toLtlWorld [("t", v0), ("u", v1)] n states enabled).lookup [(x, .val w)] y = none :=
    fun x w y hy h => by simp [Ctx.lookup, List.lookup, hy, hd, h]
  have hA_StrAt1 : ∀ m, M.den (S M c) (.op "{}" [.str "a", .str "b"]) m = M.ofVal ι (.set vs_StrAt1) :=
    fun m => by
      unfold S; rw [← hκ]
      exact den_set_of_ev (T := temporals) h hι h_ok (setE?_sound h_set_StrAt1) (by decide +kernel) (by decide +kernel) (by decide +kernel) h_ev_StrAt1 m
  exact sat_of_writes (r := fun a => M.atomIn ι (κ M c) D a.2 a.1) (ρ := []) (k := 64)
    (writes_imp (temporal_hot calm_world (.left (by decide) (.name (d := .op
  "/\\"
  [.op
     "/\\"
     [.op "=" [.name "n", .op "{}" []],
      .op
        "[]"
        [.op
           "[A]_"
           [.bind
              (.ex)
              "p"
              (.op "{}" [.str "a", .str "b"])
              (.op "Set" [.name "p", .int 0]),
            .name "n"]]],
   .bind
     (.all)
     "p"
     (.op "{}" [.str "a", .str "b"])
     (.op
       "WF_"
       [.name "n",
        .op "Set" [.name "p", .int 0]])]) (by decide +kernel) (by decide) (.inl (lk _ _ rfl)) (.left (by decide) (.right (by decide) (by decide +kernel) (.op (n := 0) (by decide)))))) (by decide)) (writes_name (temporal_hot calm_world (.name (d := .op
  "/\\"
  [.op
     "/\\"
     [.op "=" [.name "n", .op "{}" []],
      .op
        "[]"
        [.op
           "[A]_"
           [.bind
              (.ex)
              "p"
              (.op "{}" [.str "a", .str "b"])
              (.op "Set" [.name "p", .int 0]),
            .name "n"]]],
   .bind
     (.all)
     "p"
     (.op "{}" [.str "a", .str "b"])
     (.op
       "WF_"
       [.name "n",
        .op "Set" [.name "p", .int 0]])]) (by decide +kernel) (by decide) (.inl (lk _ _ rfl)) (.left (by decide) (.right (by decide) (by decide +kernel) (.op (n := 0) (by decide))))) (by decide)) (.inl (lk _ _ rfl)) (writes_and (temporal_hot calm_world (.left (by decide) (.right (by decide) (by decide +kernel) (.op (n := 0) (by decide)))) (by decide)) (writes_and (temporal_hot calm_world (.right (by decide) (by decide +kernel) (.op (n := 0) (by decide))) (by decide)) (writes_atom (temporal_calm calm_world (by decide +kernel) 64) (reads_of_atom (nf _ _ (by with_unfolding_all rfl)) (hr _ (fun _ h => by simp at h)))) (writes_box (temporal_calm calm_world (by decide +kernel) 64) (reads_of_atom (nf _ _ (by with_unfolding_all rfl)) (hr _ (fun _ h => by simp at h))))) (writes_all (x := "p") (s := .op "{}" [.str "a", .str "b"]) h_v_StrAt1 (temporal_all calm_world (by decide +kernel) (by decide) 64) (fun w _ => writes_wf_den (Δ := ("p", .exp fun _ => M.ofVal ι w) :: S M c) (S_none M c "ENABLED" (by decide +kernel)) (S_none M c "<<A>>_" (by decide +kernel)) (hr_in [("p", .val w)]) rfl rfl (lk_in "p" w "ENABLED" rfl rfl) (lk_in "p" w "<<A>>_" rfl rfl))))) (writes_leadsTo (temporal_calm calm_world (by decide +kernel) 64) (temporal_calm calm_world (by decide +kernel) 64) (reads_of_atom (nf _ _ (by with_unfolding_all rfl)) (hr _ (fun _ h => by simp at h))) (reads_of_atom (nf _ _ (by with_unfolding_all rfl)) (hr _ (fun _ h => by simp at h)))))
    (by decide) (fun b ⟨⟨H0, Hb⟩, F0⟩ => leadsTo_sat.2 (Str_steps M c h hA b (atom_sat.1 H0) (box_sat.1 Hb) ((forall_set h ι hA_StrAt1 _).1 (fun w hw => wf_sat.1 (F0 w hw)))))

end FairOne
