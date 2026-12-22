import Manyanlib.Ref.Spec.ProveFlat
import Manyanlib.Ref.Spec.Induction
import Manyanlib.Ref.Spec.Tla
import Manyanlib.Ref.Spec.Liveness

/-! Goals of the theorems of module FairAllBad, one for each step of their
proofs: of every model of TLAPS's axioms, each constant of any value (`c`)
the assumptions hold of. Written by `manyan-sem prove`. -/

set_option linter.unusedVariables false
set_option autoImplicit false

namespace FairAllBad
open Manyanlib.Ref Manyanlib.Ref.Spec Manyanlib.Ref.Spec.Model

def m : Module :=
  { name := "FairAllBad", extends_ := ["TLAPS"], consts := ["Procs"], vars := ["done"],
    arities := [], locals := [], declAt := [("Procs", 0), ("done", 0)],
    instances := [],
    assumes := [],
    defs := [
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
      ("Noop", ["p"], .op "UNCHANGED" [.name "done"]),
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
        .op "Noop" [.name "p"]])]),
      ("Live", [], .op
  "=>"
  [.name "Spec",
   .bind
     (.all)
     "p"
     (.name "Procs")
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

/-- The constants, each `c`'s value of it. -/
noncomputable def κ {U : Type} (c : _root_.String → U) : Scope U :=
  cnames.map fun y => (y, .exp fun _ => c y)

/-- What `e` means in the module as written. -/
noncomputable def sem {U : Type} (M : Model U) (c : _root_.String → U) (e : Expr) : Exp U :=
  M.modSem mods (mods.length + 1) m (κ c) e

/-- The definitions of the module and of those it extends, in order. -/
def D : List (_root_.String × List _root_.String × Expr) := flatPlain mods (mods.length + 1) m

/-- Each expression: a plain module means each as its definitions do. -/
def ok (e : Expr) : Bool := true

/-- The scope they make. -/
noncomputable def S {U : Type} (M : Model U) (c : _root_.String → U) : Scope U :=
  M.scopeOf (κ c ++ M.preludeScope) D

/-- The module as written means what its definitions do. -/
theorem sem_eq {U : Type} (M : Model U) (c : _root_.String → U) (e : Expr) (he : ok e = true) :
    sem M c e = M.den (S M c) e := by
  rw [sem, M.modSem_flat (plain?_sound (by decide +kernel)) (by decide +kernel) (scoped?_sound (by decide +kernel))
    (laterUses?_sound (by decide +kernel)), Model.sem, scopeRec_flat (laterUses?_sound (by decide +kernel))]
  rfl

/-- PTL == TRUE -/
theorem «lookup_PTL» {U : Type} (M : Model U) (c : _root_.String → U) :
    (S M c).lookup "PTL" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) (laterUses?_sound (by decide +kernel)) (by decide +kernel) (hasDef?_sound (by decide +kernel))
    (by decide +kernel)

/-- SMT == TRUE -/
theorem «lookup_SMT» {U : Type} (M : Model U) (c : _root_.String → U) :
    (S M c).lookup "SMT" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) (laterUses?_sound (by decide +kernel)) (by decide +kernel) (hasDef?_sound (by decide +kernel))
    (by decide +kernel)

/-- Zenon == TRUE -/
theorem «lookup_Zenon» {U : Type} (M : Model U) (c : _root_.String → U) :
    (S M c).lookup "Zenon" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) (laterUses?_sound (by decide +kernel)) (by decide +kernel) (hasDef?_sound (by decide +kernel))
    (by decide +kernel)

/-- vars == done -/
theorem «lookup_vars» {U : Type} (M : Model U) (c : _root_.String → U) :
    (S M c).lookup "vars" = some (.exp (M.den (S M c) (.name "done"))) :=
  lookup_flat (D := D) (ps := []) (laterUses?_sound (by decide +kernel)) (by decide +kernel) (hasDef?_sound (by decide +kernel))
    (by decide +kernel)

/-- Init == done = {} -/
theorem «lookup_Init» {U : Type} (M : Model U) (c : _root_.String → U) :
    (S M c).lookup "Init" = some (.exp (M.den (S M c) (.op "=" [.name "done", .op "{}" []]))) :=
  lookup_flat (D := D) (ps := []) (laterUses?_sound (by decide +kernel)) (by decide +kernel) (hasDef?_sound (by decide +kernel))
    (by decide +kernel)

/-- Step(p) == p \notin done /\ done' = done \cup {p} -/
theorem «lookup_Step» {U : Type} (M : Model U) (c : _root_.String → U) :
    (S M c).lookup "Step" = some (.op fun as => M.den (M.bindParams ["p"] as ++ S M c) (.op
  "/\\"
  [.op "\\notin" [.name "p", .name "done"],
   .op
     "="
     [.op "'" [.name "done"],
      .op
        "\\cup"
        [.name "done", .op "{}" [.name "p"]]]])) :=
  lookup_flat (D := D) (ps := ["p"]) (laterUses?_sound (by decide +kernel)) (by decide +kernel) (hasDef?_sound (by decide +kernel))
    (by decide +kernel)

/-- Noop(p) == UNCHANGED done -/
theorem «lookup_Noop» {U : Type} (M : Model U) (c : _root_.String → U) :
    (S M c).lookup "Noop" = some (.op fun as => M.den (M.bindParams ["p"] as ++ S M c) (.op "UNCHANGED" [.name "done"])) :=
  lookup_flat (D := D) (ps := ["p"]) (laterUses?_sound (by decide +kernel)) (by decide +kernel) (hasDef?_sound (by decide +kernel))
    (by decide +kernel)

/-- Next == \E p \in Procs : Step(p) -/
theorem «lookup_Next» {U : Type} (M : Model U) (c : _root_.String → U) :
    (S M c).lookup "Next" = some (.exp (M.den (S M c) (.bind
  (.ex)
  "p"
  (.name "Procs")
  (.op "Step" [.name "p"])))) :=
  lookup_flat (D := D) (ps := []) (laterUses?_sound (by decide +kernel)) (by decide +kernel) (hasDef?_sound (by decide +kernel))
    (by decide +kernel)

/-- Spec == Init /\ [] [Next]_vars /\ \A p \in Procs : WF_vars(Noop(p)) -/
theorem «lookup_Spec» {U : Type} (M : Model U) (c : _root_.String → U) :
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
        .op "Noop" [.name "p"]])]))) :=
  lookup_flat (D := D) (ps := []) (laterUses?_sound (by decide +kernel)) (by decide +kernel) (hasDef?_sound (by decide +kernel))
    (by decide +kernel)

/-- Live == Spec => \A p \in Procs : p \notin done ~> p \in done -/
theorem «lookup_Live» {U : Type} (M : Model U) (c : _root_.String → U) :
    (S M c).lookup "Live" = some (.exp (M.den (S M c) (.op
  "=>"
  [.name "Spec",
   .bind
     (.all)
     "p"
     (.name "Procs")
     (.op
       "~>"
       [.op
          "\\notin"
          [.name "p", .name "done"],
        .op
          "\\in"
          [.name "p", .name "done"]])]))) :=
  lookup_flat (D := D) (ps := []) (laterUses?_sound (by decide +kernel)) (by decide +kernel) (hasDef?_sound (by decide +kernel))
    (by decide +kernel)


/-- A name neither the module defines, nor a constant, nor the prelude:
a variable, or an operator TLAPS has. -/
theorem S_none {U : Type} (M : Model U) (c : _root_.String → U) (x : _root_.String)
    (h : (D.map (·.1) ++ cnames ++ prelude.map (·.1)).contains x = false) : (S M c).lookup x = none :=
  scope_none h

/-- `e` holds of every two states, in the module's definitions. -/
def Valid {U : Type} (M : Model U) (c : _root_.String → U) (e : Expr) : Prop :=
  ∀ s t, M.holds (M.den (S M c) e { cur := s, nxt := t })

/-- The assumptions hold. -/
def Assumed {U : Type} (M : Model U) (c : _root_.String → U) : Prop :=
  True

/-- INV1: `Init /\ [][Next]_v => []P` of an invariant `Inv` of `Init`
and of `[Next]_v` that gives `P`, `Inv` a state predicate. -/
theorem inv1 {U : Type} (M : Model U) (c : _root_.String → U) {i n v p : Expr} (Inv : Expr)
    (hI : stateOkR? D.reverse Inv = true) (h1 : Valid M c (.op "=>" [i, Inv]))
    (h2 : Valid M c (.op "=>" [.op "/\\" [Inv, .op "[A]_" [n, v]], .op "'" [Inv]]))
    (h3 : Valid M c (.op "=>" [Inv, p])) :
    ∀ b, M.holds (M.den (S M c) i (stepAt b 0)) → (∀ k, M.holds (M.den (S M c) (.op "[A]_" [n, v]) (stepAt b k))) →
      ∀ k, M.holds (M.den (S M c) p (stepAt b k)) := by
  intro b h0 hb k
  have hv : ∀ e, Valid M c e → ∀ s t, M.holds (M.den (S M c) e { cur := s, nxt := t }) :=
    fun e hv => hv
  have hs : ∀ o ∈ ["=>", "/\\", "'", "[A]_"], (D.map (·.1) ++ cnames ++ prelude.map (·.1)).contains o = false := by
    decide +kernel
  exact inv_rule_den (fun o ho => S_none M c o (hs o ho)) (by unfold S κ; exact statePred_of_check hI)
    (hv _ h1) (hv _ h2) (hv _ h3) b h0 hb k

/-- Refinement: `Init /\\ [][N]_v => AInit /\\ [][AN]_w` of an
invariant `Inv` under which `[N]_v`'s steps are `[AN]_w`'s. -/
theorem refine {U : Type} (M : Model U) (c : _root_.String → U) {i n v ai an w : Expr} (Inv : Expr)
    (hI : stateOkR? D.reverse Inv = true) (h1 : Valid M c (.op "=>" [i, ai])) (h2 : Valid M c (.op "=>" [i, Inv]))
    (h3 : Valid M c (.op "=>" [.op "/\\" [Inv, .op "[A]_" [n, v]], .op "'" [Inv]]))
    (h4 : Valid M c (.op "=>" [.op "/\\" [Inv, .op "[A]_" [n, v]], .op "[A]_" [an, w]])) :
    ∀ b, M.holds (M.den (S M c) i (stepAt b 0)) → (∀ k, M.holds (M.den (S M c) (.op "[A]_" [n, v]) (stepAt b k))) →
      M.holds (M.den (S M c) ai (stepAt b 0)) ∧ ∀ k, M.holds (M.den (S M c) (.op "[A]_" [an, w]) (stepAt b k)) := by
  intro b h0 hb
  have hv : ∀ e, Valid M c e → ∀ s t, M.holds (M.den (S M c) e { cur := s, nxt := t }) :=
    fun e hv => hv
  have hs : ∀ o ∈ ["=>", "/\\", "'", "[A]_"], (D.map (·.1) ++ cnames ++ prelude.map (·.1)).contains o = false := by
    decide +kernel
  exact refine_den (fun o ho => S_none M c o (hs o ho)) (by unfold S κ; exact statePred_of_check hI)
    (hv _ h1) (hv _ h2) (hv _ h3) (hv _ h4) b h0 hb

/-- The progress rule of `<<A>>_v` taken where `P` holds from some state on,
`P` and `Q` state predicates. -/
theorem progress {U : Type} (M : Model U) (c : _root_.String → U) {n v a p q : Expr}
    (hP : stateOkR? D.reverse p = true) (hQ : stateOkR? D.reverse q = true)
    (h1 : Valid M c (.op "=>" [.op "/\\" [p, .op "[A]_" [n, v]], .op "\\/" [.op "'" [p], .op "'" [q]]]))
    (h2 : Valid M c (.op "=>" [.op "/\\" [p, .op "<<A>>_" [.op "/\\" [n, a], v]], .op "'" [q]]))
    (b : _root_.Nat → _root_.String → U) (hb : ∀ k, M.holds (M.den (S M c) (.op "[A]_" [n, v]) (stepAt b k)))
    (hfair : ∀ i, (∀ j, i ≤ j → M.holds (M.den (S M c) p (stepAt b j))) →
      ∃ j, i ≤ j ∧ M.holds (M.prim "<<A>>_" [M.den (S M c) a, M.den (S M c) v] (stepAt b j))) :
    M.LeadsTo (M.den (S M c) p) (M.den (S M c) q) b := by
  have hs : ∀ o ∈ ["=>", "/\\", "\\/", "'", "[A]_", "<<A>>_"],
      (D.map (·.1) ++ cnames ++ prelude.map (·.1)).contains o = false := by
    decide +kernel
  exact progress_den (fun o ho => S_none M c o (hs o ho)) (by unfold S κ; exact statePred_of_check hP)
    (by unfold S κ; exact statePred_of_check hQ) h1 h2 b hb hfair

/-- `ENABLED <<A>>_v` of the module's definitions: the prelude's. -/
theorem den_enabled {U : Type} (M : Model U) (c : _root_.String → U) (a v : Expr) :
    M.den (S M c) (.op "ENABLED" [.op "<<A>>_" [a, v]]) =
      M.prim "ENABLED" [M.prim "<<A>>_" [M.den (S M c) a, M.den (S M c) v]] := by
  rw [den_prim1 (S_none M c _ (by decide +kernel)), den_prim2 (S_none M c _ (by decide +kernel))]

/-- WF1: `[][N]_v /\\ WF_v(A) => (P ~> Q)` of its three premises. -/
theorem wf1 {U : Type} (M : Model U) (c : _root_.String → U) {n v a p q : Expr}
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
theorem sf1 {U : Type} (M : Model U) (c : _root_.String → U) {n v a p q : Expr}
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
theorem sf1lt {U : Type} (M : Model U) (c : _root_.String → U) {n v a p q : Expr}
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
theorem wf1a {U : Type} (M : Model U) (c : _root_.String → U) {x : _root_.String} {s n v a p q : Expr}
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
      (D.map (·.1) ++ cnames ++ prelude.map (·.1)).contains o = false := by
    decide +kernel
  exact wf1_all (fun o ho => S_none M c o (hs o ho)) hx
    (fun u => by unfold S κ; exact statePred_cons_of_check hP x u)
    (fun u => by unfold S κ; exact statePred_cons_of_check hQ x u) hNv h1 h2 h3 b hb hwf

/-- SF1 of each `x \in s`. -/
theorem sf1a {U : Type} (M : Model U) (c : _root_.String → U) {x : _root_.String} {s n v a p q : Expr}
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
theorem self_imp {U : Type} (M : Model U) (c : _root_.String → U) (hs : List Hyp) (a : Expr)
    (hx : (hs.all fun | .new x _ => x != "=>" | .fact _ => true) = true) : Valid M c (closeE hs (.op "=>" [a, a])) :=
  fun _ _ => closeE_imp_self (S_none M c "=>" (by decide +kernel)) (fun x s hm => by
    have := List.all_eq_true.1 hx _ hm; simpa using this) _

/-- `PICK x \in s : p`, of a context `hs`. -/
theorem pick {U : Type} (M : Model U) (c : _root_.String → U) (hs : List Hyp) (x : _root_.String) (s p g : Expr)
    (hx : (hs.all fun | .new x _ => x != "=>" | .fact _ => true) = true) (hxx : (x != "=>") = true)
    (hg : (allNames g).contains x = false)
    (h1 : Valid M c (closeE hs (.bind .ex x s p))) (h2 : Valid M c (closeE hs (.bind .all x s (.op "=>" [p, g])))) :
    Valid M c (closeE hs g) :=
  fun s' t => closeE_pick (S_none M c "=>" (by decide +kernel)) (fun x s hm => by
    have := List.all_eq_true.1 hx _ hm; simpa using this) (by simpa using hxx) (by simpa using hg) _ (h1 s' t) (h2 s' t)

/-- Modus ponens, of a context `hs`. -/
theorem mp {U : Type} (M : Model U) (c : _root_.String → U) (hs : List Hyp) (a g : Expr)
    (hx : (hs.all fun | .new x _ => x != "=>" | .fact _ => true) = true)
    (h1 : Valid M c (closeE hs (.op "=>" [a, g]))) (h2 : Valid M c (closeE hs a)) : Valid M c (closeE hs g) :=
  fun s t => closeE_mp (S_none M c "=>" (by decide +kernel)) (fun x s hm => by
    have := List.all_eq_true.1 hx _ hm; simpa using this) _ (h1 s t) (h2 s t)

/-- `P => Q` gives `P ~> Q`. -/
theorem imp_lt {U : Type} (M : Model U) (c : _root_.String → U) {p q : Expr}
    (h : Valid M c (.op "=>" [p, q])) (b : _root_.Nat → _root_.String → U) :
    ∀ k, M.holds (M.den (S M c) p (stepAt b k)) → ∃ j, k ≤ j ∧ M.holds (M.den (S M c) q (stepAt b j)) :=
  fun k hk => ⟨k, Nat.le_refl _, by
    have h := h (b k) (b (k + 1))
    rw [den_prim2 (S_none M c "=>" (by decide +kernel))] at h
    exact holds_imp.1 h hk⟩

/-- `P \\/ Q` of the module's definitions: the prelude's. -/
theorem or_lt {U : Type} (M : Model U) (c : _root_.String → U) {p q : Expr}
    (hs : (D.map (·.1) ++ cnames ++ prelude.map (·.1)).contains "\\/" = false) (b : _root_.Nat → _root_.String → U) (k : _root_.Nat)
    (h : M.holds (M.den (S M c) (.op "\\/" [p, q]) (stepAt b k))) :
    M.holds (M.den (S M c) p (stepAt b k)) ∨ M.holds (M.den (S M c) q (stepAt b k)) := by
  rw [den_prim2 (S_none M c _ hs)] at h
  exact holds_disj.1 h

theorem const_Procs {U : Type} (M : Model U) (c : _root_.String → U) :
    (S M c).lookup "Procs" = some (.exp fun _ => c "Procs") :=
  scope_const (by decide +kernel) (by decide +kernel)

/-- done -/
theorem none_1 {U : Type} (M : Model U) (c : _root_.String → U) :
    (S M c).lookup "done" = none := S_none M c _ (by decide +kernel)

/-- = -/
theorem none_2 {U : Type} (M : Model U) (c : _root_.String → U) :
    (S M c).lookup "=" = none := S_none M c _ (by decide +kernel)

/-- {} -/
theorem none_3 {U : Type} (M : Model U) (c : _root_.String → U) :
    (S M c).lookup "{}" = none := S_none M c _ (by decide +kernel)

/-- /\ -/
theorem none_4 {U : Type} (M : Model U) (c : _root_.String → U) :
    (S M c).lookup "/\\" = none := S_none M c _ (by decide +kernel)

/-- \notin -/
theorem none_5 {U : Type} (M : Model U) (c : _root_.String → U) :
    (S M c).lookup "\\notin" = none := S_none M c _ (by decide +kernel)

/-- ' -/
theorem none_6 {U : Type} (M : Model U) (c : _root_.String → U) :
    (S M c).lookup "'" = none := S_none M c _ (by decide +kernel)

/-- \cup -/
theorem none_7 {U : Type} (M : Model U) (c : _root_.String → U) :
    (S M c).lookup "\\cup" = none := S_none M c _ (by decide +kernel)

/-- UNCHANGED -/
theorem none_8 {U : Type} (M : Model U) (c : _root_.String → U) :
    (S M c).lookup "UNCHANGED" = none := S_none M c _ (by decide +kernel)

/-- [] -/
theorem none_9 {U : Type} (M : Model U) (c : _root_.String → U) :
    (S M c).lookup "[]" = none := S_none M c _ (by decide +kernel)

/-- [A]_ -/
theorem none_10 {U : Type} (M : Model U) (c : _root_.String → U) :
    (S M c).lookup "[A]_" = none := S_none M c _ (by decide +kernel)

/-- WF_ -/
theorem none_11 {U : Type} (M : Model U) (c : _root_.String → U) :
    (S M c).lookup "WF_" = none := S_none M c _ (by decide +kernel)

/-- => -/
theorem none_12 {U : Type} (M : Model U) (c : _root_.String → U) :
    (S M c).lookup "=>" = none := S_none M c _ (by decide +kernel)

/-- ~> -/
theorem none_13 {U : Type} (M : Model U) (c : _root_.String → U) :
    (S M c).lookup "~>" = none := S_none M c _ (by decide +kernel)

/-- \in -/
theorem none_14 {U : Type} (M : Model U) (c : _root_.String → U) :
    (S M c).lookup "\\in" = none := S_none M c _ (by decide +kernel)

/-- \/ -/
theorem none_15 {U : Type} (M : Model U) (c : _root_.String → U) :
    (S M c).lookup "\\/" = none := S_none M c _ (by decide +kernel)

/-- <<A>>_ -/
theorem none_16 {U : Type} (M : Model U) (c : _root_.String → U) :
    (S M c).lookup "<<A>>_" = none := S_none M c _ (by decide +kernel)

/-- ENABLED -/
theorem none_17 {U : Type} (M : Model U) (c : _root_.String → U) :
    (S M c).lookup "ENABLED" = none := S_none M c _ (by decide +kernel)

/-- <1>1. ASSUME ... PROVE p \notin done /\ [Next]_vars => (p \notin done)' \/ (p \in done)' -/
def claim_Live_11 : Expr :=
  .bind
  (.all)
  "p"
  (.name "Procs")
  (.op
    "=>"
    [.op
       "/\\"
       [.op
          "\\notin"
          [.name "p", .name "done"],
        .op
          "[A]_"
          [.name "Next", .name "vars"]],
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

/-- <1>2. ASSUME ... PROVE p \notin done /\ <<Next /\ Step(p)>>_vars => (p \in done)' -/
def claim_Live_12 : Expr :=
  .bind
  (.all)
  "p"
  (.name "Procs")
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
             [.name "Next",
              .op "Step" [.name "p"]],
           .name "vars"]],
     .op
       "'"
       [.op
          "\\in"
          [.name "p", .name "done"]]])

/-- <1>3. ASSUME ... PROVE p \notin done => ENABLED <<Step(p)>>_vars -/
def claim_Live_13 : Expr :=
  .bind
  (.all)
  "p"
  (.name "Procs")
  (.op
    "=>"
    [.op "\\notin" [.name "p", .name "done"],
     .op
       "ENABLED"
       [.op
          "<<A>>_"
          [.op "Step" [.name "p"],
           .name "vars"]]])

/-- <1> QED of THEOREM Spec => \A p \in Procs : p \notin done ~> p \in done -/
def claim_Live_qed : Expr :=
  .op
  "=>"
  [.name "Spec",
   .bind
     (.all)
     "p"
     (.name "Procs")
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
    `(tactic| simp (config := { decide := true }) only [↓ Model.den_record, ↓ Model.den_recordSet, Valid, Model.den, Model.denList, Model.denArgs, List.lookup, List.map, String.reduceBEq, ite_true, ite_false, prim_other, actOps, free_var, prim_prime, prim_unchanged, prim_box, prim_angle, prim_enabled, prime_step, Model.bindParams, List.zip, List.zipWith_cons_cons, List.zipWith_nil_left, List.zipWith_nil_right, List.length_cons, List.length_nil, List.replicate_zero, List.cons_append, List.nil_append, List.append_nil, List.map_cons, List.map_nil, Nat.reduceAdd, Nat.reduceSub, Model.Arg.toExp, Model.denUpdates, List.foldl_cons, List.foldl_nil, claim_Live_11, claim_Live_12, claim_Live_13, claim_Live_qed, const_Procs, none_1, none_2, none_3, none_4, none_5, none_6, none_7, none_8, none_9, none_10, none_11, none_12, none_13, none_14, none_15, none_16, none_17, tla_enum, tla_tuple, tla_product, tla_if, tla_not, tla_conj, tla_disj, tla_imp, tla_iff, tla_eq, tla_neq, tla_mem, tla_notin, tla_subseteq, tla_subset, tla_supseteq, tla_supset, tla_cup, tla_cap, tla_setminus, tla_SUBSET, tla_UNION, tla_DOMAIN, tla_app, tla_funcSet, tla_oneArg, tla_extend, tla_Seq, tla_Len, tla_add, tla_sub, tla_mul, tla_div, tla_mod, tla_neg, tla_le, tla_ge, tla_lt, tla_gt, tla_intvl, $ls,*] $[$loc]?)

/-- A step's goal, and the steps it cites, unfolded (of the definitions
given) and closed by `grind`. -/
syntax "tla" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| tla [$ls,*]) => `(tactic| (unfold_defs [$ls,*] at *; tla_close h))

set_option maxHeartbeats 4000000 in
theorem Live_11 {U : Type} (M : Model U) (c : _root_.String → U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Live_11 { cur := s, nxt := t }) := by
  first | tla [] | sorry

set_option maxHeartbeats 4000000 in
theorem Live_12 {U : Type} (M : Model U) (c : _root_.String → U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Live_12 { cur := s, nxt := t }) := by
  first | tla [«lookup_vars», «lookup_Step»] | sorry

set_option maxHeartbeats 4000000 in
theorem Live_13 {U : Type} (M : Model U) (c : _root_.String → U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Live_13 { cur := s, nxt := t }) := by
  first | tla [«lookup_vars», «lookup_Step»] | sorry

theorem Live_qed {U : Type} (M : Model U) (c : _root_.String → U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_Live_11 : ∀ s t, M.holds (M.den (S M c) claim_Live_11 { cur := s, nxt := t }))
    (h_Live_12 : ∀ s t, M.holds (M.den (S M c) claim_Live_12 { cur := s, nxt := t }))
    (h_Live_13 : ∀ s t, M.holds (M.den (S M c) claim_Live_13 { cur := s, nxt := t })) :
    ∀ b, M.holds (M.den (S M c) (.name "Init") (stepAt b 0)) →
      (∀ k, M.holds (M.den (S M c) (.op "[A]_" [.name "Next", .name "vars"]) (stepAt b k))) →
      (∀ u, (∀ m, M.holds (M.mem u (M.den (S M c) (.name "Procs") m))) → M.WF (M.den (("p", .exp fun _ => u) :: S M c) (.op "Noop" [.name "p"])) (M.den (("p", .exp fun _ => u) :: S M c) (.name "vars")) b) →
      ∀ u, (∀ m, M.holds (M.mem u (M.den (S M c) (.name "Procs") m))) → ∀ k, M.holds (M.den (("p", .exp fun _ => u) :: S M c) (.op "\\notin" [.name "p", .name "done"]) (stepAt b k)) → ∃ j, k ≤ j ∧ M.holds (M.den (("p", .exp fun _ => u) :: S M c) (.op "\\in" [.name "p", .name "done"]) (stepAt b j)) := by
  sorry

/-- Live, of its steps, in the module's definitions. -/
theorem Live_steps {U : Type} (M : Model U) (c : _root_.String → U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ b, M.holds (M.den (S M c) (.name "Init") (stepAt b 0)) →
      (∀ k, M.holds (M.den (S M c) (.op "[A]_" [.name "Next", .name "vars"]) (stepAt b k))) →
      (∀ u, (∀ m, M.holds (M.mem u (M.den (S M c) (.name "Procs") m))) → M.WF (M.den (("p", .exp fun _ => u) :: S M c) (.op "Noop" [.name "p"])) (M.den (("p", .exp fun _ => u) :: S M c) (.name "vars")) b) →
      ∀ u, (∀ m, M.holds (M.mem u (M.den (S M c) (.name "Procs") m))) → ∀ k, M.holds (M.den (("p", .exp fun _ => u) :: S M c) (.op "\\notin" [.name "p", .name "done"]) (stepAt b k)) → ∃ j, k ≤ j ∧ M.holds (M.den (("p", .exp fun _ => u) :: S M c) (.op "\\in" [.name "p", .name "done"]) (stepAt b j)) :=
  (Live_qed M c h hA (Live_11 M c h hA) (Live_12 M c h hA) (Live_13 M c h hA))

/-- Live, in the module as written. -/
theorem Live_holds {U : Type} (M : Model U) (c : _root_.String → U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ b, (Ltl.atom (sem M c (.name "Init")) true).Sat (stepI M) b →
      (ltlBox (sem M c (.op "[A]_" [.name "Next", .name "vars"]))).Sat (stepI M) b →
      (∀ u, (∀ m, M.holds (M.mem u (sem M c (.name "Procs") m))) → (ltlWF M (M.den (("p", .exp fun _ => u) :: S M c) (.op "Noop" [.name "p"])) (M.den (("p", .exp fun _ => u) :: S M c) (.name "vars"))).Sat (stepI M) b) →
      ∀ u, (∀ m, M.holds (M.mem u (sem M c (.name "Procs") m))) → (ltlLeadsTo (M.den (("p", .exp fun _ => u) :: S M c) (.op "\\notin" [.name "p", .name "done"])) (M.den (("p", .exp fun _ => u) :: S M c) (.op "\\in" [.name "p", .name "done"]))).Sat (stepI M) b := by
  rw [sem_eq M c (.name "Init") (by decide +kernel), sem_eq M c (.op "[A]_" [.name "Next", .name "vars"]) (by decide +kernel), sem_eq M c (.name "Procs") (by decide +kernel)]
  simpa only [atom_sat, box_sat, wf_sat, sf_sat, leadsTo_sat, and_sat] using Live_steps M c h hA

end FairAllBad
