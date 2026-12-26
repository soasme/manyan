import Manyanlib.Ref.Spec.ProveFlat
import Manyanlib.Ref.Spec.OpenOnError
import Manyanlib.Ref.Spec.Induction
import Manyanlib.Ref.Spec.Tla
import Manyanlib.Ref.Spec.Liveness

/-! Goals of the theorems of module Parity, one for each step of their
proofs: of every model of TLAPS's axioms, each constant of any value (`c`)
the assumptions hold of. Written by `manyan-sem prove`. -/

set_option linter.unusedVariables false
set_option autoImplicit false


namespace Parity
open Manyanlib.Ref Manyanlib.Ref.Spec Manyanlib.Ref.Spec.Model
-- a theorem whose proof fails is left open, and the file builds
open Manyanlib.Ref.OpenOnError

def m : Module :=
  { name := "Parity", extends_ := ["Integers", "TLAPS"], consts := [], vars := [],
    arities := [], locals := [], declAt := [],
    instances := [],
    assumes := [],
    defs := [
      ("Even", ["x"], .op
  "="
  [.op "%" [.name "x", .int 2],
   .int 0]),
      ("Odd", ["x"], .op
  "="
  [.op "%" [.name "x", .int 2],
   .int 1]),
      ("Min", ["m", "n"], .op
  "IF"
  [.op "<" [.name "m", .name "n"],
   .name "m",
   .name "n"]),
      ("Double", [], .bind
  (.all)
  "x"
  (.name "Nat")
  (.op
    "Even"
    [.op "+" [.name "x", .name "x"]])),
      ("Either", [], .bind
  (.all)
  "z"
  (.name "Int")
  (.op
    "\\/"
    [.op "Even" [.name "z"],
     .op "Odd" [.name "z"]])),
      ("Least", [], .bind
  (.all)
  "m"
  (.name "Nat")
  (.bind
    (.all)
    "n"
    (.name "Nat")
    (.op
      "/\\"
      [.op
         "/\\"
         [.op
            "\\in"
            [.op "Min" [.name "m", .name "n"],
             .name "Nat"],
          .op
            "<="
            [.op "Min" [.name "m", .name "n"],
             .name "m"]],
       .op
         "<="
         [.op "Min" [.name "m", .name "n"],
          .name "n"]]))),
      ("Floor", [], .bind
  (.all)
  "x"
  (.name "Int")
  (.op
    "/\\"
    [.op
       "<="
       [.op
          "*"
          [.int 2,
           .op "\\div" [.name "x", .int 2]],
        .name "x"],
     .op
       "<"
       [.name "x",
        .op
          "+"
          [.op
             "*"
             [.int 2,
              .op
                "\\div"
                [.name "x", .int 2]],
           .int 2]]])),
      ("Below", [], .op
  "/\\"
  [.op
     "="
     [.op
        "\\div"
        [.op "-" [.int 0, .int 3],
         .int 2],
      .op "-" [.int 0, .int 2]],
   .op
     "="
     [.op
        "%"
        [.op "-" [.int 0, .int 3],
         .int 2],
      .int 1]])] }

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
theorem D_later_11 : laterUses? (D.drop 11) = true := by decide +kernel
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

/-- Even(x) == x % 2 = 0 -/
theorem «lookup_Even» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Even" = some (.op fun as => M.den (M.bindParams ["x"] as ++ S M c) (.op
  "="
  [.op "%" [.name "x", .int 2],
   .int 0])) :=
  lookup_flat (D := D) (ps := ["x"]) D_later D_nodup (List.mem_of_getElem? (i := 3) rfl)
    (by decide +kernel)

/-- Odd(x) == x % 2 = 1 -/
theorem «lookup_Odd» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Odd" = some (.op fun as => M.den (M.bindParams ["x"] as ++ S M c) (.op
  "="
  [.op "%" [.name "x", .int 2],
   .int 1])) :=
  lookup_flat (D := D) (ps := ["x"]) D_later D_nodup (List.mem_of_getElem? (i := 4) rfl)
    (by decide +kernel)

/-- Min(m, n) == IF m < n THEN m ELSE n -/
theorem «lookup_Min» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Min" = some (.op fun as => M.den (M.bindParams ["m", "n"] as ++ S M c) (.op
  "IF"
  [.op "<" [.name "m", .name "n"],
   .name "m",
   .name "n"])) :=
  lookup_flat (D := D) (ps := ["m", "n"]) D_later D_nodup (List.mem_of_getElem? (i := 5) rfl)
    (by decide +kernel)

/-- Double == \A x \in Nat : Even(x + x) -/
theorem «lookup_Double» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Double" = some (.exp (M.den (S M c) (.bind
  (.all)
  "x"
  (.name "Nat")
  (.op
    "Even"
    [.op "+" [.name "x", .name "x"]])))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 6) rfl)
    (by decide +kernel)

/-- Either == \A z \in Int : Even(z) \/ Odd(z) -/
theorem «lookup_Either» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Either" = some (.exp (M.den (S M c) (.bind
  (.all)
  "z"
  (.name "Int")
  (.op
    "\\/"
    [.op "Even" [.name "z"],
     .op "Odd" [.name "z"]])))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 7) rfl)
    (by decide +kernel)

/-- Least == \A m \in Nat : \A n \in Nat : Min(m, n) \in Nat /\ Min(m, n) <= m /\ Min(m, n) <= n -/
theorem «lookup_Least» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Least" = some (.exp (M.den (S M c) (.bind
  (.all)
  "m"
  (.name "Nat")
  (.bind
    (.all)
    "n"
    (.name "Nat")
    (.op
      "/\\"
      [.op
         "/\\"
         [.op
            "\\in"
            [.op "Min" [.name "m", .name "n"],
             .name "Nat"],
          .op
            "<="
            [.op "Min" [.name "m", .name "n"],
             .name "m"]],
       .op
         "<="
         [.op "Min" [.name "m", .name "n"],
          .name "n"]]))))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 8) rfl)
    (by decide +kernel)

/-- Floor == \A x \in Int : 2 * (x \div 2) <= x /\ x < 2 * (x \div 2) + 2 -/
theorem «lookup_Floor» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Floor" = some (.exp (M.den (S M c) (.bind
  (.all)
  "x"
  (.name "Int")
  (.op
    "/\\"
    [.op
       "<="
       [.op
          "*"
          [.int 2,
           .op "\\div" [.name "x", .int 2]],
        .name "x"],
     .op
       "<"
       [.name "x",
        .op
          "+"
          [.op
             "*"
             [.int 2,
              .op
                "\\div"
                [.name "x", .int 2]],
           .int 2]]])))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 9) rfl)
    (by decide +kernel)

/-- Below == (0 - 3) \div 2 = 0 - 2 /\ (0 - 3) % 2 = 1 -/
theorem «lookup_Below» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Below" = some (.exp (M.den (S M c) (.op
  "/\\"
  [.op
     "="
     [.op
        "\\div"
        [.op "-" [.int 0, .int 3],
         .int 2],
      .op "-" [.int 0, .int 2]],
   .op
     "="
     [.op
        "%"
        [.op "-" [.int 0, .int 3],
         .int 2],
      .int 1]]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 10) rfl)
    (by decide +kernel)


/-- A name neither the module defines, nor a constant, nor the prelude:
a variable, or an operator TLAPS has. -/
theorem S_none {U : Type} (M : Model U) (c : Consts U) (x : _root_.String)
    (h : (D.map (·.1) ++ (cnames ++ onames) ++ prelude.map (·.1)).contains x = false) : (S M c).lookup x = none :=
  constsScope_none h

/-- The names a definition may mean: the module's, its constants' and the prelude's. -/
def defNames : List _root_.String := D.map (·.1) ++ (cnames ++ onames) ++ prelude.map (·.1)

/-- Even reads each argument only where it is applied, as each operator it applies does. -/
theorem «pw_Even» {U : Type} (M : Model U) (c : Consts U) : PwScope M none defNames ["Even"] (S M c) :=
  PwScope.op (PwScope.nil (fr := none) fun x hx => S_none M c x hx) («lookup_Even» M c) (by kdecide)

/-- Even of arguments that mean the same at a moment means the same there. -/
theorem «agree_Even» {U : Type} (M : Model U) (c : Consts U) :
    ∀ f, (S M c).lookup "Even" = some (.op f) → ∀ as as' m, ArgsAt m m as as' → f as m = f as' m :=
  fun f hf as as' m => PwScope.agree («pw_Even» M c) (by decide +kernel) hf (Model.FreeAgree.refl _ m) as as'

/-- Even reads no variable: it reads each argument only where it is applied, at any moment. -/
theorem «rigid_Even» {U : Type} (M : Model U) (c : Consts U) : PwScope M (some stdNames) defNames ["Even"] (S M c) :=
  PwScope.op (PwScope.nil (fr := (some stdNames)) fun x hx => S_none M c x hx) («lookup_Even» M c) (by kdecide)

/-- Even of expressions means a function of their values, at any moment. -/
theorem «val_Even» {U : Type} (M : Model U) (c : Consts U) :
    ∀ f, (S M c).lookup "Even" = some (.op f) → ∃ g : List U → U, (∀ (e1 : Exp U) (m : Moment U), f [.exp e1] m = g [e1 m]) ∧
      ∀ (ae1 : U) (m : Moment U), f [.const ae1] m = g [ae1] :=
  fun f hf => (PwScope.val («rigid_Even» M c) (by decide +kernel) hf).imp fun g hg =>
    ⟨fun e1 m => hg [e1] m, fun ae1 m => hg [fun _ => ae1] m⟩

/-- Odd reads each argument only where it is applied, as each operator it applies does. -/
theorem «pw_Odd» {U : Type} (M : Model U) (c : Consts U) : PwScope M none defNames ["Odd", "Even"] (S M c) :=
  PwScope.op («pw_Even» M c) («lookup_Odd» M c) (by kdecide)

/-- Odd of arguments that mean the same at a moment means the same there. -/
theorem «agree_Odd» {U : Type} (M : Model U) (c : Consts U) :
    ∀ f, (S M c).lookup "Odd" = some (.op f) → ∀ as as' m, ArgsAt m m as as' → f as m = f as' m :=
  fun f hf as as' m => PwScope.agree («pw_Odd» M c) (by decide +kernel) hf (Model.FreeAgree.refl _ m) as as'

/-- Odd reads no variable: it reads each argument only where it is applied, at any moment. -/
theorem «rigid_Odd» {U : Type} (M : Model U) (c : Consts U) : PwScope M (some stdNames) defNames ["Odd", "Even"] (S M c) :=
  PwScope.op («rigid_Even» M c) («lookup_Odd» M c) (by kdecide)

/-- Odd of expressions means a function of their values, at any moment. -/
theorem «val_Odd» {U : Type} (M : Model U) (c : Consts U) :
    ∀ f, (S M c).lookup "Odd" = some (.op f) → ∃ g : List U → U, (∀ (e1 : Exp U) (m : Moment U), f [.exp e1] m = g [e1 m]) ∧
      ∀ (ae1 : U) (m : Moment U), f [.const ae1] m = g [ae1] :=
  fun f hf => (PwScope.val («rigid_Odd» M c) (by decide +kernel) hf).imp fun g hg =>
    ⟨fun e1 m => hg [e1] m, fun ae1 m => hg [fun _ => ae1] m⟩

/-- Min reads each argument only where it is applied, as each operator it applies does. -/
theorem «pw_Min» {U : Type} (M : Model U) (c : Consts U) : PwScope M none defNames ["Min", "Odd", "Even"] (S M c) :=
  PwScope.op («pw_Odd» M c) («lookup_Min» M c) (by kdecide)

/-- Min of arguments that mean the same at a moment means the same there. -/
theorem «agree_Min» {U : Type} (M : Model U) (c : Consts U) :
    ∀ f, (S M c).lookup "Min" = some (.op f) → ∀ as as' m, ArgsAt m m as as' → f as m = f as' m :=
  fun f hf as as' m => PwScope.agree («pw_Min» M c) (by decide +kernel) hf (Model.FreeAgree.refl _ m) as as'

/-- Min reads no variable: it reads each argument only where it is applied, at any moment. -/
theorem «rigid_Min» {U : Type} (M : Model U) (c : Consts U) : PwScope M (some stdNames) defNames ["Min", "Odd", "Even"] (S M c) :=
  PwScope.op («rigid_Odd» M c) («lookup_Min» M c) (by kdecide)

/-- Min of expressions means a function of their values, at any moment. -/
theorem «val_Min» {U : Type} (M : Model U) (c : Consts U) :
    ∀ f, (S M c).lookup "Min" = some (.op f) → ∃ g : List U → U, (∀ (e1 e2 : Exp U) (m : Moment U), f [.exp e1, .exp e2] m = g [e1 m, e2 m]) ∧
      ∀ (ae1 ae2 : U) (m : Moment U), f [.const ae1, .const ae2] m = g [ae1, ae2] :=
  fun f hf => (PwScope.val («rigid_Min» M c) (by decide +kernel) hf).imp fun g hg =>
    ⟨fun e1 e2 m => hg [e1, e2] m, fun ae1 ae2 m => hg [fun _ => ae1, fun _ => ae2] m⟩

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

/-- = -/
theorem none_1 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "=" = none := S_none M c _ (by decide +kernel)

/-- % -/
theorem none_2 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "%" = none := S_none M c _ (by decide +kernel)

/-- IF -/
theorem none_3 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "IF" = none := S_none M c _ (by decide +kernel)

/-- < -/
theorem none_4 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "<" = none := S_none M c _ (by decide +kernel)

/-- Nat -/
theorem none_5 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Nat" = none := S_none M c _ (by decide +kernel)

/-- + -/
theorem none_6 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "+" = none := S_none M c _ (by decide +kernel)

/-- Int -/
theorem none_7 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Int" = none := S_none M c _ (by decide +kernel)

/-- \/ -/
theorem none_8 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "\\/" = none := S_none M c _ (by decide +kernel)

/-- /\ -/
theorem none_9 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "/\\" = none := S_none M c _ (by decide +kernel)

/-- \in -/
theorem none_10 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "\\in" = none := S_none M c _ (by decide +kernel)

/-- <= -/
theorem none_11 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "<=" = none := S_none M c _ (by decide +kernel)

/-- * -/
theorem none_12 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "*" = none := S_none M c _ (by decide +kernel)

/-- \div -/
theorem none_13 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "\\div" = none := S_none M c _ (by decide +kernel)

/-- - -/
theorem none_14 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "-" = none := S_none M c _ (by decide +kernel)

/-- THEOREM \A x \in Nat : Even(x + x) -/
def claim_Double : Expr :=
  .bind
  (.all)
  "x"
  (.name "Nat")
  (.op
    "Even"
    [.op "+" [.name "x", .name "x"]])

/-- THEOREM \A z \in Int : Even(z) \/ Odd(z) -/
def claim_Either : Expr :=
  .bind
  (.all)
  "z"
  (.name "Int")
  (.op
    "\\/"
    [.op "Even" [.name "z"],
     .op "Odd" [.name "z"]])

/-- THEOREM \A m \in Nat : \A n \in Nat : Min(m, n) \in Nat /\ Min(m, n) <= m /\ Min(m, n) <= n -/
def claim_Least : Expr :=
  .bind
  (.all)
  "m"
  (.name "Nat")
  (.bind
    (.all)
    "n"
    (.name "Nat")
    (.op
      "/\\"
      [.op
         "/\\"
         [.op
            "\\in"
            [.op "Min" [.name "m", .name "n"],
             .name "Nat"],
          .op
            "<="
            [.op "Min" [.name "m", .name "n"],
             .name "m"]],
       .op
         "<="
         [.op "Min" [.name "m", .name "n"],
          .name "n"]]))

/-- THEOREM \A x \in Int : 2 * (x \div 2) <= x /\ x < 2 * (x \div 2) + 2 -/
def claim_Floor : Expr :=
  .bind
  (.all)
  "x"
  (.name "Int")
  (.op
    "/\\"
    [.op
       "<="
       [.op
          "*"
          [.int 2,
           .op "\\div" [.name "x", .int 2]],
        .name "x"],
     .op
       "<"
       [.name "x",
        .op
          "+"
          [.op
             "*"
             [.int 2,
              .op
                "\\div"
                [.name "x", .int 2]],
           .int 2]]])

/-- THEOREM (0 - 3) \div 2 = 0 - 2 /\ (0 - 3) % 2 = 1 -/
def claim_Below : Expr :=
  .op
  "/\\"
  [.op
     "="
     [.op
        "\\div"
        [.op "-" [.int 0, .int 3],
         .int 2],
      .op "-" [.int 0, .int 2]],
   .op
     "="
     [.op
        "%"
        [.op "-" [.int 0, .int 3],
         .int 2],
      .int 1]]

/-- Unfolds the claims, TLAPS's operators, and the definitions whose
`lookup_X` it is given: the others stay as they are, as `DEF` has it. -/
syntax (name := unfoldDefs) "unfold_defs" " [" Lean.Parser.Tactic.simpLemma,* "]" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| unfold_defs [$ls,*] $[$loc]?) => do
    -- the names as data: a quotation that lists them nests one level for each,
    -- past `maxRecDepth` for a long proof's
    let ds ← #[`Valid, `Model.den, `Model.denList, `Model.denArgs, `List.lookup, `List.map, `String.reduceBEq, `ite_true, `ite_false, `prim_other, `actOps, `free_var, `free_Nat, `free_Int, `free_BOOLEAN, `free_STRING, `prim_prime, `prim_unchanged, `prim_box, `prim_angle, `prim_enabled, `prime_step, `Model.bindParams, `List.zip, `List.zipWith_cons_cons, `List.zipWith_nil_left, `List.zipWith_nil_right, `List.length_cons, `List.length_nil, `List.replicate_zero, `List.cons_append, `List.nil_append, `List.append_nil, `List.map_cons, `List.map_nil, `Nat.reduceAdd, `Nat.reduceSub, `Model.Arg.toExp, `Model.denUpdates, `List.foldl_cons, `List.foldl_nil, `claim_Double, `claim_Either, `claim_Least, `claim_Floor, `claim_Below, `none_1, `none_2, `none_3, `none_4, `none_5, `none_6, `none_7, `none_8, `none_9, `none_10, `none_11, `none_12, `none_13, `none_14, `tla_enum, `tla_tuple, `tla_product, `tla_if, `tla_not, `tla_conj, `tla_disj, `tla_imp, `tla_iff, `tla_eq, `tla_neq, `tla_mem, `tla_notin, `tla_subseteq, `tla_subset, `tla_supseteq, `tla_supset, `tla_cup, `tla_cap, `tla_setminus, `tla_SUBSET, `tla_UNION, `tla_DOMAIN, `tla_app, `tla_funcSet, `tla_oneArg, `tla_extend, `tla_Seq, `tla_Len, `tla_add, `tla_sub, `tla_mul, `tla_div, `tla_mod, `tla_neg, `tla_le, `tla_ge, `tla_lt, `tla_gt, `tla_intvl].mapM fun n =>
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
theorem Double {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Double { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla [«lookup_Even»]) | sorry

/-- Double, of its steps, in the module's definitions. -/
theorem Double_steps {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Double { cur := s, nxt := t }) :=
  (Double M c h hA)

/-- Double, in the module as written. -/
theorem Double_holds {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (sem M c claim_Double { cur := s, nxt := t }) := by
  rw [sem_eq M c claim_Double (by decide +kernel)]
  simpa only [atom_sat, box_sat, wf_sat, sf_sat, leadsTo_sat, and_sat] using Double_steps M c h hA

set_option maxHeartbeats 9000000 in
theorem Either {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Either { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla [«lookup_Even», «lookup_Odd»]) | sorry

/-- Either, of its steps, in the module's definitions. -/
theorem Either_steps {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Either { cur := s, nxt := t }) :=
  (Either M c h hA)

/-- Either, in the module as written. -/
theorem Either_holds {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (sem M c claim_Either { cur := s, nxt := t }) := by
  rw [sem_eq M c claim_Either (by decide +kernel)]
  simpa only [atom_sat, box_sat, wf_sat, sf_sat, leadsTo_sat, and_sat] using Either_steps M c h hA

set_option maxHeartbeats 9000000 in
theorem Least {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Least { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla [«lookup_Min»]) | sorry

/-- Least, of its steps, in the module's definitions. -/
theorem Least_steps {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Least { cur := s, nxt := t }) :=
  (Least M c h hA)

/-- Least, in the module as written. -/
theorem Least_holds {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (sem M c claim_Least { cur := s, nxt := t }) := by
  rw [sem_eq M c claim_Least (by decide +kernel)]
  simpa only [atom_sat, box_sat, wf_sat, sf_sat, leadsTo_sat, and_sat] using Least_steps M c h hA

set_option maxHeartbeats 9000000 in
theorem Floor {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Floor { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla []) | sorry

/-- Floor, of its steps, in the module's definitions. -/
theorem Floor_steps {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Floor { cur := s, nxt := t }) :=
  (Floor M c h hA)

/-- Floor, in the module as written. -/
theorem Floor_holds {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (sem M c claim_Floor { cur := s, nxt := t }) := by
  rw [sem_eq M c claim_Floor (by decide +kernel)]
  simpa only [atom_sat, box_sat, wf_sat, sf_sat, leadsTo_sat, and_sat] using Floor_steps M c h hA

set_option maxHeartbeats 9000000 in
theorem Below {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Below { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla []) | sorry

/-- Below, of its steps, in the module's definitions. -/
theorem Below_steps {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Below { cur := s, nxt := t }) :=
  (Below M c h hA)

/-- Below, in the module as written. -/
theorem Below_holds {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (sem M c claim_Below { cur := s, nxt := t }) := by
  rw [sem_eq M c claim_Below (by decide +kernel)]
  simpa only [atom_sat, box_sat, wf_sat, sf_sat, leadsTo_sat, and_sat] using Below_steps M c h hA

end Parity
