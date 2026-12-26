import Manyanlib.Ref.Spec.ProveFlat
import Manyanlib.Ref.Spec.OpenOnError
import Manyanlib.Ref.Spec.Induction
import Manyanlib.Ref.Spec.Tla
import Manyanlib.Ref.Spec.Liveness

/-! Goals of the theorems of module PickBad, one for each step of their
proofs: of every model of TLAPS's axioms, each constant of any value (`c`)
the assumptions hold of. Written by `manyan-sem prove`. -/

set_option linter.unusedVariables false
set_option autoImplicit false


namespace PickBad
open Manyanlib.Ref Manyanlib.Ref.Spec Manyanlib.Ref.Spec.Model
-- a theorem whose proof fails is left open, and the file builds
open Manyanlib.Ref.OpenOnError

def m : Module :=
  { name := "PickBad", extends_ := ["Naturals", "TLAPS"], consts := [], vars := [],
    arities := [], locals := [], declAt := [],
    instances := [],
    assumes := [],
    defs := [
      ("Each", [], .bind
  (.all)
  "n"
  (.name "Nat")
  (.op "<" [.name "n", .int 2])),
      ("Both", [], .op
  "=>"
  [.bind
     (.ex)
     "x"
     (.op "{}" [.int 1])
     (.bind
       (.ex)
       "y"
       (.op "{}" [.int 2])
       (.op "<" [.name "x", .name "y"])),
   .op "=" [.int 1, .int 2]])] }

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
theorem D_later_5 : laterUses? (D.drop 5) = true := by decide +kernel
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

/-- Each == \A n \in Nat : n < 2 -/
theorem «lookup_Each» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Each" = some (.exp (M.den (S M c) (.bind
  (.all)
  "n"
  (.name "Nat")
  (.op "<" [.name "n", .int 2])))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 3) rfl)
    (by decide +kernel)

/-- Both == (\E x \in {1} : \E y \in {2} : x < y) => 1 = 2 -/
theorem «lookup_Both» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Both" = some (.exp (M.den (S M c) (.op
  "=>"
  [.bind
     (.ex)
     "x"
     (.op "{}" [.int 1])
     (.bind
       (.ex)
       "y"
       (.op "{}" [.int 2])
       (.op "<" [.name "x", .name "y"])),
   .op "=" [.int 1, .int 2]]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 4) rfl)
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

/-- Nat -/
theorem none_1 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Nat" = none := S_none M c _ (by decide +kernel)

/-- < -/
theorem none_2 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "<" = none := S_none M c _ (by decide +kernel)

/-- => -/
theorem none_3 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "=>" = none := S_none M c _ (by decide +kernel)

/-- {} -/
theorem none_4 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "{}" = none := S_none M c _ (by decide +kernel)

/-- = -/
theorem none_5 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "=" = none := S_none M c _ (by decide +kernel)

/-- $any -/
theorem none_6 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "$any" = none := S_none M c _ (by decide +kernel)

/-- /\ -/
theorem none_7 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "/\\" = none := S_none M c _ (by decide +kernel)

/-- DOMAIN -/
theorem none_8 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "DOMAIN" = none := S_none M c _ (by decide +kernel)

/-- app -/
theorem none_9 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "app" = none := S_none M c _ (by decide +kernel)

/-- \in -/
theorem none_10 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "\\in" = none := S_none M c _ (by decide +kernel)

/-- # -/
theorem none_11 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "#" = none := S_none M c _ (by decide +kernel)

/-- <1>1. PICK x, y -/
def claim_Each_11 : Expr :=
  .bind
  (.ex)
  "x"
  (.op "{}" [.int 1])
  (.bind
    (.ex)
    "y"
    (.op "{}" [.int 2])
    (.op "<" [.name "y", .name "x"]))

/-- <1> QED of THEOREM \A n \in Nat : n < 2 -/
def claim_Each_11_qed : Expr :=
  .bind
  (.all)
  "x"
  (.op "{}" [.int 1])
  (.bind
    (.all)
    "y"
    (.op "{}" [.int 2])
    (.op
      "=>"
      [.op "<" [.name "y", .name "x"],
       .bind
         (.all)
         "n"
         (.name "Nat")
         (.op "<" [.name "n", .int 2])]))

/-- QED of THEOREM \A n \in Nat : n < 2 -/
def claim_Each_qed : Expr :=
  .bind
  (.all)
  "n"
  (.name "Nat")
  (.op "<" [.name "n", .int 2])

/-- <1>1. SUFFICES 1 = 2 -/
def claim_Both_11 : Expr :=
  .op
  "=>"
  [.op
     "=>"
     [.bind
        (.ex)
        "x"
        (.op "{}" [.int 1])
        (.bind
          (.ex)
          "y"
          (.op "{}" [.int 2])
          (.op "<" [.name "x", .name "y"])),
      .op "=" [.int 1, .int 2]],
   .op
     "=>"
     [.bind
        (.ex)
        "x"
        (.op "{}" [.int 1])
        (.bind
          (.ex)
          "y"
          (.op "{}" [.int 2])
          (.op "<" [.name "x", .name "y"])),
      .op "=" [.int 1, .int 2]]]

/-- <1>2. PICK x, y -/
def claim_Both_12 : Expr :=
  .op
  "=>"
  [.bind
     (.ex)
     "x"
     (.op "{}" [.int 1])
     (.bind
       (.ex)
       "y"
       (.op "{}" [.int 2])
       (.op "<" [.name "x", .name "y"])),
   .bind
     (.ex)
     "x"
     (.op "{}" [.int 1])
     (.bind
       (.ex)
       "y"
       (.op "{}" [.int 2])
       (.op "<" [.name "x", .name "y"]))]

/-- <1>3. y = 1 -/
def claim_Both_13 : Expr :=
  .op
  "=>"
  [.bind
     (.ex)
     "x"
     (.op "{}" [.int 1])
     (.bind
       (.ex)
       "y"
       (.op "{}" [.int 2])
       (.op "<" [.name "x", .name "y"])),
   .bind
     (.all)
     "x"
     (.op "{}" [.int 1])
     (.bind
       (.all)
       "y"
       (.op "{}" [.int 2])
       (.op
         "=>"
         [.op "<" [.name "x", .name "y"],
          .op "=" [.name "y", .int 1]]))]

/-- <1> QED of THEOREM (\E x \in {1} : \E y \in {2} : x < y) => 1 = 2 -/
def claim_Both_12_qed : Expr :=
  .op
  "=>"
  [.bind
     (.ex)
     "x"
     (.op "{}" [.int 1])
     (.bind
       (.ex)
       "y"
       (.op "{}" [.int 2])
       (.op "<" [.name "x", .name "y"])),
   .bind
     (.all)
     "x"
     (.op "{}" [.int 1])
     (.bind
       (.all)
       "y"
       (.op "{}" [.int 2])
       (.op
         "=>"
         [.op "<" [.name "x", .name "y"],
          .op "=" [.int 1, .int 2]]))]

/-- QED of THEOREM (\E x \in {1} : \E y \in {2} : x < y) => 1 = 2 -/
def claim_Both_11_qed : Expr :=
  .op
  "=>"
  [.bind
     (.ex)
     "x"
     (.op "{}" [.int 1])
     (.bind
       (.ex)
       "y"
       (.op "{}" [.int 2])
       (.op "<" [.name "x", .name "y"])),
   .op "=" [.int 1, .int 2]]

/-- QED of THEOREM (\E x \in {1} : \E y \in {2} : x < y) => 1 = 2 -/
def claim_Both_qed : Expr :=
  .op
  "=>"
  [.bind
     (.ex)
     "x"
     (.op "{}" [.int 1])
     (.bind
       (.ex)
       "y"
       (.op "{}" [.int 2])
       (.op "<" [.name "x", .name "y"])),
   .op "=" [.int 1, .int 2]]

/-- <1>1. SUFFICES T # {} -/
def claim_Pair_11 : Expr :=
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
         "=>"
         [.bind
            (.ex)
            "#t"
            (.name "S")
            (.op
              "/\\"
              [.op
                 "/\\"
                 [.op
                    "="
                    [.op "DOMAIN" [.name "#t"],
                     .op
                       "{}"
                       [.int 1, .int 2]],
                  .op
                    "="
                    [.name "#t",
                     .bind
                       (.fcn)
                       "#i"
                       (.op
                         "{}"
                         [.int 1, .int 2])
                       (.op
                         "app"
                         [.name "#t", .name "#i"])]],
               .letIn
                 "a"
                 []
                 (.op
                   "app"
                   [.name "#t", .int 1])
                 (.letIn
                   "b"
                   []
                   (.op
                     "app"
                     [.name "#t", .int 2])
                   (.op
                     "/\\"
                     [.op
                        "="
                        [.name "a", .name "b"],
                      .op
                        "\\in"
                        [.name "a", .name "T"]]))]),
          .op "#" [.name "T", .op "{}" []]],
       .op
         "=>"
         [.bind
            (.ex)
            "#t"
            (.name "S")
            (.op
              "/\\"
              [.op
                 "/\\"
                 [.op
                    "="
                    [.op "DOMAIN" [.name "#t"],
                     .op
                       "{}"
                       [.int 1, .int 2]],
                  .op
                    "="
                    [.name "#t",
                     .bind
                       (.fcn)
                       "#i"
                       (.op
                         "{}"
                         [.int 1, .int 2])
                       (.op
                         "app"
                         [.name "#t", .name "#i"])]],
               .letIn
                 "a"
                 []
                 (.op
                   "app"
                   [.name "#t", .int 1])
                 (.letIn
                   "b"
                   []
                   (.op
                     "app"
                     [.name "#t", .int 2])
                   (.op
                     "/\\"
                     [.op
                        "="
                        [.name "a", .name "b"],
                      .op
                        "\\in"
                        [.name "a", .name "T"]]))]),
          .op "#" [.name "T", .op "{}" []]]]))

/-- <1>2. PICK #a,b -/
def claim_Pair_12 : Expr :=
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
      [.bind
         (.ex)
         "#t"
         (.name "S")
         (.op
           "/\\"
           [.op
              "/\\"
              [.op
                 "="
                 [.op "DOMAIN" [.name "#t"],
                  .op "{}" [.int 1, .int 2]],
               .op
                 "="
                 [.name "#t",
                  .bind
                    (.fcn)
                    "#i"
                    (.op
                      "{}"
                      [.int 1, .int 2])
                    (.op
                      "app"
                      [.name "#t", .name "#i"])]],
            .letIn
              "a"
              []
              (.op "app" [.name "#t", .int 1])
              (.letIn
                "b"
                []
                (.op
                  "app"
                  [.name "#t", .int 2])
                (.op
                  "/\\"
                  [.op
                     "="
                     [.name "a", .name "b"],
                   .op
                     "\\in"
                     [.name "a", .name "T"]]))]),
       .bind
         (.ex)
         "#a,b"
         (.name "S")
         (.op
           "/\\"
           [.op
              "/\\"
              [.op
                 "="
                 [.op "DOMAIN" [.name "#a,b"],
                  .op "{}" [.int 1, .int 2]],
               .op
                 "="
                 [.name "#a,b",
                  .bind
                    (.fcn)
                    "#i"
                    (.op
                      "{}"
                      [.int 1, .int 2])
                    (.op
                      "app"
                      [.name "#a,b", .name "#i"])]],
            .letIn
              "a"
              []
              (.op
                "app"
                [.name "#a,b", .int 1])
              (.letIn
                "b"
                []
                (.op
                  "app"
                  [.name "#a,b", .int 2])
                (.op
                  "/\\"
                  [.op
                     "="
                     [.name "a", .name "b"],
                   .op
                     "\\in"
                     [.name "a", .name "T"]]))])]))

/-- <1>3. ? -/
def claim_Pair_13 : Expr :=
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
      [.bind
         (.ex)
         "#t"
         (.name "S")
         (.op
           "/\\"
           [.op
              "/\\"
              [.op
                 "="
                 [.op "DOMAIN" [.name "#t"],
                  .op "{}" [.int 1, .int 2]],
               .op
                 "="
                 [.name "#t",
                  .bind
                    (.fcn)
                    "#i"
                    (.op
                      "{}"
                      [.int 1, .int 2])
                    (.op
                      "app"
                      [.name "#t", .name "#i"])]],
            .letIn
              "a"
              []
              (.op "app" [.name "#t", .int 1])
              (.letIn
                "b"
                []
                (.op
                  "app"
                  [.name "#t", .int 2])
                (.op
                  "/\\"
                  [.op
                     "="
                     [.name "a", .name "b"],
                   .op
                     "\\in"
                     [.name "a", .name "T"]]))]),
       .bind
         (.all)
         "#a,b"
         (.name "S")
         (.op
           "=>"
           [.op
              "/\\"
              [.op
                 "/\\"
                 [.op
                    "="
                    [.op "DOMAIN" [.name "#a,b"],
                     .op
                       "{}"
                       [.int 1, .int 2]],
                  .op
                    "="
                    [.name "#a,b",
                     .bind
                       (.fcn)
                       "#i"
                       (.op
                         "{}"
                         [.int 1, .int 2])
                       (.op
                         "app"
                         [.name "#a,b", .name "#i"])]],
               .letIn
                 "a"
                 []
                 (.op
                   "app"
                   [.name "#a,b", .int 1])
                 (.letIn
                   "b"
                   []
                   (.op
                     "app"
                     [.name "#a,b", .int 2])
                   (.op
                     "/\\"
                     [.op
                        "="
                        [.name "a", .name "b"],
                      .op
                        "\\in"
                        [.name "a", .name "T"]]))],
            .op
              "#"
              [.op
                 "app"
                 [.name "#a,b", .int 1],
               .op
                 "app"
                 [.name "#a,b", .int 2]]])]))

/-- <1> QED of THEOREM \A S : \A T : (\E <<a, b>> \in S : a = b /\ a \in T) => T # {} -/
def claim_Pair_12_qed : Expr :=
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
      [.bind
         (.ex)
         "#t"
         (.name "S")
         (.op
           "/\\"
           [.op
              "/\\"
              [.op
                 "="
                 [.op "DOMAIN" [.name "#t"],
                  .op "{}" [.int 1, .int 2]],
               .op
                 "="
                 [.name "#t",
                  .bind
                    (.fcn)
                    "#i"
                    (.op
                      "{}"
                      [.int 1, .int 2])
                    (.op
                      "app"
                      [.name "#t", .name "#i"])]],
            .letIn
              "a"
              []
              (.op "app" [.name "#t", .int 1])
              (.letIn
                "b"
                []
                (.op
                  "app"
                  [.name "#t", .int 2])
                (.op
                  "/\\"
                  [.op
                     "="
                     [.name "a", .name "b"],
                   .op
                     "\\in"
                     [.name "a", .name "T"]]))]),
       .bind
         (.all)
         "#a,b"
         (.name "S")
         (.op
           "=>"
           [.op
              "/\\"
              [.op
                 "/\\"
                 [.op
                    "="
                    [.op "DOMAIN" [.name "#a,b"],
                     .op
                       "{}"
                       [.int 1, .int 2]],
                  .op
                    "="
                    [.name "#a,b",
                     .bind
                       (.fcn)
                       "#i"
                       (.op
                         "{}"
                         [.int 1, .int 2])
                       (.op
                         "app"
                         [.name "#a,b", .name "#i"])]],
               .letIn
                 "a"
                 []
                 (.op
                   "app"
                   [.name "#a,b", .int 1])
                 (.letIn
                   "b"
                   []
                   (.op
                     "app"
                     [.name "#a,b", .int 2])
                   (.op
                     "/\\"
                     [.op
                        "="
                        [.name "a", .name "b"],
                      .op
                        "\\in"
                        [.name "a", .name "T"]]))],
            .op
              "#"
              [.name "T", .op "{}" []]])]))

/-- QED of THEOREM \A S : \A T : (\E <<a, b>> \in S : a = b /\ a \in T) => T # {} -/
def claim_Pair_11_qed : Expr :=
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
      [.bind
         (.ex)
         "#t"
         (.name "S")
         (.op
           "/\\"
           [.op
              "/\\"
              [.op
                 "="
                 [.op "DOMAIN" [.name "#t"],
                  .op "{}" [.int 1, .int 2]],
               .op
                 "="
                 [.name "#t",
                  .bind
                    (.fcn)
                    "#i"
                    (.op
                      "{}"
                      [.int 1, .int 2])
                    (.op
                      "app"
                      [.name "#t", .name "#i"])]],
            .letIn
              "a"
              []
              (.op "app" [.name "#t", .int 1])
              (.letIn
                "b"
                []
                (.op
                  "app"
                  [.name "#t", .int 2])
                (.op
                  "/\\"
                  [.op
                     "="
                     [.name "a", .name "b"],
                   .op
                     "\\in"
                     [.name "a", .name "T"]]))]),
       .op "#" [.name "T", .op "{}" []]]))

/-- QED of THEOREM \A S : \A T : (\E <<a, b>> \in S : a = b /\ a \in T) => T # {} -/
def claim_Pair_qed : Expr :=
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
      [.bind
         (.ex)
         "#t"
         (.name "S")
         (.op
           "/\\"
           [.op
              "/\\"
              [.op
                 "="
                 [.op "DOMAIN" [.name "#t"],
                  .op "{}" [.int 1, .int 2]],
               .op
                 "="
                 [.name "#t",
                  .bind
                    (.fcn)
                    "#i"
                    (.op
                      "{}"
                      [.int 1, .int 2])
                    (.op
                      "app"
                      [.name "#t", .name "#i"])]],
            .letIn
              "a"
              []
              (.op "app" [.name "#t", .int 1])
              (.letIn
                "b"
                []
                (.op
                  "app"
                  [.name "#t", .int 2])
                (.op
                  "/\\"
                  [.op
                     "="
                     [.name "a", .name "b"],
                   .op
                     "\\in"
                     [.name "a", .name "T"]]))]),
       .op "#" [.name "T", .op "{}" []]]))

/-- Unfolds the claims, TLAPS's operators, and the definitions whose
`lookup_X` it is given: the others stay as they are, as `DEF` has it. -/
syntax (name := unfoldDefs) "unfold_defs" " [" Lean.Parser.Tactic.simpLemma,* "]" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| unfold_defs [$ls,*] $[$loc]?) => do
    -- the names as data: a quotation that lists them nests one level for each,
    -- past `maxRecDepth` for a long proof's
    let ds ← #[`Valid, `Model.den, `Model.denList, `Model.denArgs, `List.lookup, `List.map, `String.reduceBEq, `ite_true, `ite_false, `prim_other, `actOps, `free_var, `free_Nat, `free_Int, `free_BOOLEAN, `free_STRING, `prim_prime, `prim_unchanged, `prim_box, `prim_angle, `prim_enabled, `prime_step, `Model.bindParams, `List.zip, `List.zipWith_cons_cons, `List.zipWith_nil_left, `List.zipWith_nil_right, `List.length_cons, `List.length_nil, `List.replicate_zero, `List.cons_append, `List.nil_append, `List.append_nil, `List.map_cons, `List.map_nil, `Nat.reduceAdd, `Nat.reduceSub, `Model.Arg.toExp, `Model.denUpdates, `List.foldl_cons, `List.foldl_nil, `claim_Each_11, `claim_Each_11_qed, `claim_Each_qed, `claim_Both_11, `claim_Both_12, `claim_Both_13, `claim_Both_12_qed, `claim_Both_11_qed, `claim_Both_qed, `claim_Pair_11, `claim_Pair_12, `claim_Pair_13, `claim_Pair_12_qed, `claim_Pair_11_qed, `claim_Pair_qed, `none_1, `none_2, `none_3, `none_4, `none_5, `none_6, `none_7, `none_8, `none_9, `none_10, `none_11, `tla_enum, `tla_tuple, `tla_product, `tla_if, `tla_not, `tla_conj, `tla_disj, `tla_imp, `tla_iff, `tla_eq, `tla_neq, `tla_mem, `tla_notin, `tla_subseteq, `tla_subset, `tla_supseteq, `tla_supset, `tla_cup, `tla_cap, `tla_setminus, `tla_SUBSET, `tla_UNION, `tla_DOMAIN, `tla_app, `tla_funcSet, `tla_oneArg, `tla_extend, `tla_Seq, `tla_Len, `tla_add, `tla_sub, `tla_mul, `tla_div, `tla_mod, `tla_neg, `tla_le, `tla_ge, `tla_lt, `tla_gt, `tla_intvl].mapM fun n =>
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
theorem Each_11 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Each_11 { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla []) | sorry

set_option maxHeartbeats 9000000 in
theorem Each_11_qed {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Each_11_qed { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla []) | sorry

theorem Each_qed {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_Each_11 : ∀ s t, M.holds (M.den (S M c) claim_Each_11 { cur := s, nxt := t }))
    (h_Each_11_qed : ∀ s t, M.holds (M.den (S M c) claim_Each_11_qed { cur := s, nxt := t })) :
    ∀ s t, M.holds (M.den (S M c) claim_Each_qed { cur := s, nxt := t }) :=
  pick M c [] [("x", .op "{}" [.int 1]), ("y", .op "{}" [.int 2])] (.op "<" [.name "y", .name "x"]) (.bind
  (.all)
  "n"
  (.name "Nat")
  (.op "<" [.name "n", .int 2])) (by decide +kernel) (by decide +kernel) h_Each_11 h_Each_11_qed

/-- Each, of its steps, in the module's definitions. -/
theorem Each_steps {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Each_qed { cur := s, nxt := t }) :=
  (Each_qed M c h hA (Each_11 M c h hA) (Each_11_qed M c h hA))

/-- Each, in the module as written. -/
theorem Each_holds {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (sem M c claim_Each_qed { cur := s, nxt := t }) := by
  rw [sem_eq M c claim_Each_qed (by decide +kernel)]
  simpa only [atom_sat, box_sat, wf_sat, sf_sat, leadsTo_sat, and_sat] using Each_steps M c h hA

theorem Both_11 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Both_11 { cur := s, nxt := t }) :=
  self_imp M c [] (.op
  "=>"
  [.bind
     (.ex)
     "x"
     (.op "{}" [.int 1])
     (.bind
       (.ex)
       "y"
       (.op "{}" [.int 2])
       (.op "<" [.name "x", .name "y"])),
   .op "=" [.int 1, .int 2]]) (by decide +kernel)

theorem Both_12 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_Both_11 : ∀ s t, M.holds (M.den (S M c) claim_Both_11 { cur := s, nxt := t })) :
    ∀ s t, M.holds (M.den (S M c) claim_Both_12 { cur := s, nxt := t }) :=
  self_imp M c [] (.bind
  (.ex)
  "x"
  (.op "{}" [.int 1])
  (.bind
    (.ex)
    "y"
    (.op "{}" [.int 2])
    (.op "<" [.name "x", .name "y"]))) (by decide +kernel)

set_option maxHeartbeats 9000000 in
theorem Both_13 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_Both_12 : ∀ s t, M.holds (M.den (S M c) claim_Both_12 { cur := s, nxt := t })) :
    ∀ s t, M.holds (M.den (S M c) claim_Both_13 { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla []) | (intro s t; have := h_Both_12 s t; tla_bounded 4000000 (tla [])) | sorry

set_option maxHeartbeats 9000000 in
theorem Both_12_qed {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_Both_13 : ∀ s t, M.holds (M.den (S M c) claim_Both_13 { cur := s, nxt := t })) :
    ∀ s t, M.holds (M.den (S M c) claim_Both_12_qed { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla []) | (intro s t; have := h_Both_13 s t; tla_bounded 4000000 (tla [])) | sorry

theorem Both_11_qed {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_Both_12 : ∀ s t, M.holds (M.den (S M c) claim_Both_12 { cur := s, nxt := t }))
    (h_Both_12_qed : ∀ s t, M.holds (M.den (S M c) claim_Both_12_qed { cur := s, nxt := t })) :
    ∀ s t, M.holds (M.den (S M c) claim_Both_11_qed { cur := s, nxt := t }) :=
  pick M c [Hyp.fact
   (.bind
     (.ex)
     "x"
     (.op "{}" [.int 1])
     (.bind
       (.ex)
       "y"
       (.op "{}" [.int 2])
       (.op "<" [.name "x", .name "y"])))] [("x", .op "{}" [.int 1]), ("y", .op "{}" [.int 2])] (.op "<" [.name "x", .name "y"]) (.op "=" [.int 1, .int 2]) (by decide +kernel) (by decide +kernel) h_Both_12 h_Both_12_qed

theorem Both_qed {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_Both_11 : ∀ s t, M.holds (M.den (S M c) claim_Both_11 { cur := s, nxt := t }))
    (h_Both_11_qed : ∀ s t, M.holds (M.den (S M c) claim_Both_11_qed { cur := s, nxt := t })) :
    ∀ s t, M.holds (M.den (S M c) claim_Both_qed { cur := s, nxt := t }) :=
  mp M c [] (.op
  "=>"
  [.bind
     (.ex)
     "x"
     (.op "{}" [.int 1])
     (.bind
       (.ex)
       "y"
       (.op "{}" [.int 2])
       (.op "<" [.name "x", .name "y"])),
   .op "=" [.int 1, .int 2]]) (.op
  "=>"
  [.bind
     (.ex)
     "x"
     (.op "{}" [.int 1])
     (.bind
       (.ex)
       "y"
       (.op "{}" [.int 2])
       (.op "<" [.name "x", .name "y"])),
   .op "=" [.int 1, .int 2]]) (by decide +kernel) h_Both_11 h_Both_11_qed

/-- Both, of its steps, in the module's definitions. -/
theorem Both_steps {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Both_qed { cur := s, nxt := t }) :=
  (Both_qed M c h hA (Both_11 M c h hA) (Both_11_qed M c h hA (Both_12 M c h hA (Both_11 M c h hA)) (Both_12_qed M c h hA (Both_13 M c h hA (Both_12 M c h hA (Both_11 M c h hA))))))

/-- Both, in the module as written. -/
theorem Both_holds {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (sem M c claim_Both_qed { cur := s, nxt := t }) := by
  rw [sem_eq M c claim_Both_qed (by decide +kernel)]
  simpa only [atom_sat, box_sat, wf_sat, sf_sat, leadsTo_sat, and_sat] using Both_steps M c h hA

theorem Pair_11 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Pair_11 { cur := s, nxt := t }) :=
  self_imp M c [Hyp.new "S" (.name "$any"), Hyp.new "T" (.name "$any")] (.op
  "=>"
  [.bind
     (.ex)
     "#t"
     (.name "S")
     (.op
       "/\\"
       [.op
          "/\\"
          [.op
             "="
             [.op "DOMAIN" [.name "#t"],
              .op "{}" [.int 1, .int 2]],
           .op
             "="
             [.name "#t",
              .bind
                (.fcn)
                "#i"
                (.op "{}" [.int 1, .int 2])
                (.op
                  "app"
                  [.name "#t", .name "#i"])]],
        .letIn
          "a"
          []
          (.op "app" [.name "#t", .int 1])
          (.letIn
            "b"
            []
            (.op "app" [.name "#t", .int 2])
            (.op
              "/\\"
              [.op "=" [.name "a", .name "b"],
               .op
                 "\\in"
                 [.name "a", .name "T"]]))]),
   .op "#" [.name "T", .op "{}" []]]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
theorem Pair_12 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_Pair_11 : ∀ s t, M.holds (M.den (S M c) claim_Pair_11 { cur := s, nxt := t })) :
    ∀ s t, M.holds (M.den (S M c) claim_Pair_12 { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla []) | (intro s t; have := h_Pair_11 s t; tla_bounded 4000000 (tla [])) | sorry

set_option maxHeartbeats 9000000 in
theorem Pair_13 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_Pair_12 : ∀ s t, M.holds (M.den (S M c) claim_Pair_12 { cur := s, nxt := t })) :
    ∀ s t, M.holds (M.den (S M c) claim_Pair_13 { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla []) | (intro s t; have := h_Pair_12 s t; tla_bounded 4000000 (tla [])) | sorry

set_option maxHeartbeats 9000000 in
theorem Pair_12_qed {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_Pair_13 : ∀ s t, M.holds (M.den (S M c) claim_Pair_13 { cur := s, nxt := t })) :
    ∀ s t, M.holds (M.den (S M c) claim_Pair_12_qed { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla []) | (intro s t; have := h_Pair_13 s t; tla_bounded 4000000 (tla [])) | sorry

theorem Pair_11_qed {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_Pair_12 : ∀ s t, M.holds (M.den (S M c) claim_Pair_12 { cur := s, nxt := t }))
    (h_Pair_12_qed : ∀ s t, M.holds (M.den (S M c) claim_Pair_12_qed { cur := s, nxt := t })) :
    ∀ s t, M.holds (M.den (S M c) claim_Pair_11_qed { cur := s, nxt := t }) :=
  pick M c [Hyp.new "S" (.name "$any"),
 Hyp.new "T" (.name "$any"),
 Hyp.fact
   (.bind
     (.ex)
     "#t"
     (.name "S")
     (.op
       "/\\"
       [.op
          "/\\"
          [.op
             "="
             [.op "DOMAIN" [.name "#t"],
              .op "{}" [.int 1, .int 2]],
           .op
             "="
             [.name "#t",
              .bind
                (.fcn)
                "#i"
                (.op "{}" [.int 1, .int 2])
                (.op "app" [.name "#t", .name "#i"])]],
        .letIn
          "a"
          []
          (.op "app" [.name "#t", .int 1])
          (.letIn
            "b"
            []
            (.op "app" [.name "#t", .int 2])
            (.op
              "/\\"
              [.op "=" [.name "a", .name "b"],
               .op "\\in" [.name "a", .name "T"]]))]))] [("#a,b", .name "S")] (.op
  "/\\"
  [.op
     "/\\"
     [.op
        "="
        [.op "DOMAIN" [.name "#a,b"],
         .op "{}" [.int 1, .int 2]],
      .op
        "="
        [.name "#a,b",
         .bind
           (.fcn)
           "#i"
           (.op "{}" [.int 1, .int 2])
           (.op
             "app"
             [.name "#a,b", .name "#i"])]],
   .letIn
     "a"
     []
     (.op "app" [.name "#a,b", .int 1])
     (.letIn
       "b"
       []
       (.op "app" [.name "#a,b", .int 2])
       (.op
         "/\\"
         [.op "=" [.name "a", .name "b"],
          .op
            "\\in"
            [.name "a", .name "T"]]))]) (.op "#" [.name "T", .op "{}" []]) (by decide +kernel) (by decide +kernel) h_Pair_12 h_Pair_12_qed

theorem Pair_qed {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_Pair_11 : ∀ s t, M.holds (M.den (S M c) claim_Pair_11 { cur := s, nxt := t }))
    (h_Pair_11_qed : ∀ s t, M.holds (M.den (S M c) claim_Pair_11_qed { cur := s, nxt := t })) :
    ∀ s t, M.holds (M.den (S M c) claim_Pair_qed { cur := s, nxt := t }) :=
  mp M c [Hyp.new "S" (.name "$any"), Hyp.new "T" (.name "$any")] (.op
  "=>"
  [.bind
     (.ex)
     "#t"
     (.name "S")
     (.op
       "/\\"
       [.op
          "/\\"
          [.op
             "="
             [.op "DOMAIN" [.name "#t"],
              .op "{}" [.int 1, .int 2]],
           .op
             "="
             [.name "#t",
              .bind
                (.fcn)
                "#i"
                (.op "{}" [.int 1, .int 2])
                (.op
                  "app"
                  [.name "#t", .name "#i"])]],
        .letIn
          "a"
          []
          (.op "app" [.name "#t", .int 1])
          (.letIn
            "b"
            []
            (.op "app" [.name "#t", .int 2])
            (.op
              "/\\"
              [.op "=" [.name "a", .name "b"],
               .op
                 "\\in"
                 [.name "a", .name "T"]]))]),
   .op "#" [.name "T", .op "{}" []]]) (.op
  "=>"
  [.bind
     (.ex)
     "#t"
     (.name "S")
     (.op
       "/\\"
       [.op
          "/\\"
          [.op
             "="
             [.op "DOMAIN" [.name "#t"],
              .op "{}" [.int 1, .int 2]],
           .op
             "="
             [.name "#t",
              .bind
                (.fcn)
                "#i"
                (.op "{}" [.int 1, .int 2])
                (.op
                  "app"
                  [.name "#t", .name "#i"])]],
        .letIn
          "a"
          []
          (.op "app" [.name "#t", .int 1])
          (.letIn
            "b"
            []
            (.op "app" [.name "#t", .int 2])
            (.op
              "/\\"
              [.op "=" [.name "a", .name "b"],
               .op
                 "\\in"
                 [.name "a", .name "T"]]))]),
   .op "#" [.name "T", .op "{}" []]]) (by decide +kernel) h_Pair_11 h_Pair_11_qed

/-- Pair, of its steps, in the module's definitions. -/
theorem Pair_steps {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Pair_qed { cur := s, nxt := t }) :=
  (Pair_qed M c h hA (Pair_11 M c h hA) (Pair_11_qed M c h hA (Pair_12 M c h hA (Pair_11 M c h hA)) (Pair_12_qed M c h hA (Pair_13 M c h hA (Pair_12 M c h hA (Pair_11 M c h hA))))))

/-- Pair, in the module as written. -/
theorem Pair_holds {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (sem M c claim_Pair_qed { cur := s, nxt := t }) := by
  rw [sem_eq M c claim_Pair_qed (by decide +kernel)]
  simpa only [atom_sat, box_sat, wf_sat, sf_sat, leadsTo_sat, and_sat] using Pair_steps M c h hA

end PickBad
