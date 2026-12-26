import Manyanlib.Ref.Spec.ProveFlat
import Manyanlib.Ref.Spec.OpenOnError
import Manyanlib.Ref.Spec.Induction
import Manyanlib.Ref.Spec.Tla
import Manyanlib.Ref.Spec.Liveness
import Manyanlib.Ref.Spec.ToLtl
import Manyanlib.Ref.Spec.Diamond
import Manyanlib.Ref.Spec.Prune

/-! Goals of the theorems of module UnghostBad, one for each step of their
proofs: of every model of TLAPS's axioms, each constant of any value (`c`)
the assumptions hold of. Written by `manyan-sem prove`. -/

set_option linter.unusedVariables false
set_option autoImplicit false
-- one theorem is checked at a time: those checked together share a machine's memory
set_option Elab.async false


namespace UnghostBad
open Manyanlib.Ref Manyanlib.Ref.Spec Manyanlib.Ref.Spec.Model
-- a theorem whose proof fails is left open, and the file builds
open Manyanlib.Ref.OpenOnError

def m : Module :=
  { name := "UnghostBad", extends_ := ["UnghostBase", "UnghostLib", "TLAPS"], consts := [], vars := ["x"],
    arities := [], locals := [], declAt := [("x", 0)],
    instances := [],
    assumes := [],
    defs := [
      ("Init", [], .op "=" [.name "x", .int 0]),
      ("Next", [], .op
  "="
  [.op "'" [.name "x"],
   .op
     "+"
     [.op "Double" [.name "x"], .int 1]]),
      ("Spec", [], .op
  "/\\"
  [.name "Init",
   .op
     "[]"
     [.op "[A]_" [.name "Next", .name "x"]]]),
      ("Inv", [], .op "=" [.name "x", .int 0]),
      ("Safe", [], .op
  "=>"
  [.name "Spec", .op "[]" [.name "Inv"]])] }

def mods : List Module := [
  { name := "UnghostBase", extends_ := ["Naturals"], consts := [], vars := [],
    arities := [], locals := [], declAt := [],
    instances := [],
    assumes := [],
    defs := [
      ("Double", ["n"], .op "+" [.name "n", .name "n"])] },
  { name := "UnghostLib", extends_ := ["UnghostBase"], consts := [], vars := [],
    arities := [], locals := [], declAt := [],
    instances := [],
    assumes := [],
    defs := [
      ("DoubleZero", [], .op
  "="
  [.op "Double" [.int 0], .int 0])] },
  { name := "UnghostNone", extends_ := ["Naturals"], consts := [], vars := [],
    arities := [], locals := [], declAt := [],
    instances := [],
    assumes := [],
    defs := [
      ("Hidden", [], .int 0)] },
  { name := "TLAPS", extends_ := [], consts := [], vars := [],
    arities := [], locals := [], declAt := [],
    instances := [],
    assumes := [],
    defs := [
      ("PTL", [], .bool true),
      ("SMT", [], .bool true),
      ("Zenon", [], .bool true)] }]

/-- The modules as written: `mods` is them without the `LOCAL INSTANCE`s of
those `dropped` names, which no definition of theirs uses. -/
def mods0 : List Module := [
  { name := "UnghostBase", extends_ := ["Naturals"], consts := [], vars := [],
    arities := [], locals := [], declAt := [],
    instances := [],
    assumes := [],
    defs := [
      ("Double", ["n"], .op "+" [.name "n", .name "n"])] },
  { name := "UnghostLib", extends_ := ["UnghostBase"], consts := [], vars := [],
    arities := [], locals := [], declAt := [],
    instances := [{ name := "", params := [], module := "UnghostNone", substs := [], isLocal := true, after := 0 }],
    assumes := [],
    defs := [
      ("DoubleZero", [], .op
  "="
  [.op "Double" [.int 0], .int 0])] },
  { name := "UnghostNone", extends_ := ["Naturals"], consts := [], vars := [],
    arities := [], locals := [], declAt := [],
    instances := [],
    assumes := [],
    defs := [
      ("Hidden", [], .int 0)] },
  { name := "TLAPS", extends_ := [], consts := [], vars := [],
    arities := [], locals := [], declAt := [],
    instances := [],
    assumes := [],
    defs := [
      ("PTL", [], .bool true),
      ("SMT", [], .bool true),
      ("Zenon", [], .bool true)] }]

def dropped : List _root_.String := ["UnghostLib"]

theorem mods_eq : mods0.map (Spec.Model.prune dropped) = mods := by rfl

theorem prunable : Spec.Model.prunes? mods0 dropped (mods.length + 1) m = true := by decide +kernel

/-- The constants, of the module and those it extends. -/
def cnames : List _root_.String := []

/-- The operator constants, of the module and those it extends. -/
def onames : List _root_.String := []

/-- The constants, each `c`'s value or operator of values. -/
noncomputable def κ {U : Type} (M : Model U) (c : Consts U) : Scope U :=
  M.constsScope cnames onames c

/-- What `e` means in the module as written. -/
noncomputable def sem {U : Type} (M : Model U) (c : Consts U) (e : Expr) : Exp U :=
  M.modSem mods0 (mods.length + 1) m (κ M c) e

/-- The definitions of the module and of those it extends, in order, each
once: some module is reached twice. -/
def D : List (_root_.String × List _root_.String × Expr) := [
  ("Double", ["n"], .op "+" [.name "n", .name "n"]),
  ("DoubleZero", [], .op
  "="
  [.op "Double" [.int 0], .int 0]),
  ("PTL", [], .bool true),
  ("SMT", [], .bool true),
  ("Zenon", [], .bool true),
  ("Init", [], .op "=" [.name "x", .int 0]),
  ("Next", [], .op
  "="
  [.op "'" [.name "x"],
   .op
     "+"
     [.op "Double" [.name "x"], .int 1]]),
  ("Spec", [], .op
  "/\\"
  [.name "Init",
   .op
     "[]"
     [.op "[A]_" [.name "Next", .name "x"]]]),
  ("Inv", [], .op "=" [.name "x", .int 0]),
  ("Safe", [], .op
  "=>"
  [.name "Spec", .op "[]" [.name "Inv"]])]

def ok (e : Expr) : Bool := true

/-- The scope they make. -/
noncomputable def S {U : Type} (M : Model U) (c : Consts U) : Scope U :=
  M.scopeOf (κ M c ++ M.preludeScope) D

/-- Each definition uses only what is defined before it, and no name twice:
checked once, as each lemma below needs both. -/
theorem D_later_10 : laterUses? (D.drop 10) = true := by decide +kernel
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
/-- The modules `m` extends, each with the depth `once?` reaches it at. -/
def onceL : List (_root_.Nat × _root_.String) := [(4, "TLAPS"), (4, "UnghostLib"), (3, "UnghostBase"), (4, "UnghostBase")]

theorem OA_3_1 : laterUses? ((modDefs mods "UnghostBase").drop 1) = true := by decide +kernel
theorem OA_3_0 : laterUses? ((modDefs mods "UnghostBase").drop 0) = true := laterUses?_at (by decide +kernel) OA_3_1
theorem OB_3_1 : ((modDefs mods "UnghostBase").drop 1).all (onceB? D) = true := by decide +kernel
theorem OB_3_0 : ((modDefs mods "UnghostBase").drop 0).all (onceB? D) = true := all_at (by decide +kernel) OB_3_1
theorem OC_3_1 : ((modDefs mods "UnghostBase").drop 1).all (onceC? D (modOwn mods 4 "UnghostBase")) = true := by decide +kernel
theorem OC_3_0 : ((modDefs mods "UnghostBase").drop 0).all (onceC? D (modOwn mods 4 "UnghostBase")) = true := all_at (by decide +kernel) OC_3_1
theorem O_3 : OnceIn mods D (onceL.drop 3) :=
  onceIn_at (n := 3) (x := "UnghostBase") (by decide +kernel) OA_3_0 OB_3_0 OC_3_0 (by decide +kernel) (onceIn_drop (by decide +kernel))
theorem OA_2_1 : laterUses? ((modDefs mods "UnghostBase").drop 1) = true := by decide +kernel
theorem OA_2_0 : laterUses? ((modDefs mods "UnghostBase").drop 0) = true := laterUses?_at (by decide +kernel) OA_2_1
theorem OB_2_1 : ((modDefs mods "UnghostBase").drop 1).all (onceB? D) = true := by decide +kernel
theorem OB_2_0 : ((modDefs mods "UnghostBase").drop 0).all (onceB? D) = true := all_at (by decide +kernel) OB_2_1
theorem OC_2_1 : ((modDefs mods "UnghostBase").drop 1).all (onceC? D (modOwn mods 3 "UnghostBase")) = true := by decide +kernel
theorem OC_2_0 : ((modDefs mods "UnghostBase").drop 0).all (onceC? D (modOwn mods 3 "UnghostBase")) = true := all_at (by decide +kernel) OC_2_1
theorem O_2 : OnceIn mods D (onceL.drop 2) :=
  onceIn_at (n := 2) (x := "UnghostBase") (by decide +kernel) OA_2_0 OB_2_0 OC_2_0 (by decide +kernel) O_3
theorem OA_1_1 : laterUses? ((modDefs mods "UnghostLib").drop 1) = true := by decide +kernel
theorem OA_1_0 : laterUses? ((modDefs mods "UnghostLib").drop 0) = true := laterUses?_at (by decide +kernel) OA_1_1
theorem OB_1_1 : ((modDefs mods "UnghostLib").drop 1).all (onceB? D) = true := by decide +kernel
theorem OB_1_0 : ((modDefs mods "UnghostLib").drop 0).all (onceB? D) = true := all_at (by decide +kernel) OB_1_1
theorem OC_1_1 : ((modDefs mods "UnghostLib").drop 1).all (onceC? D (modOwn mods 4 "UnghostLib")) = true := by decide +kernel
theorem OC_1_0 : ((modDefs mods "UnghostLib").drop 0).all (onceC? D (modOwn mods 4 "UnghostLib")) = true := all_at (by decide +kernel) OC_1_1
theorem O_1 : OnceIn mods D (onceL.drop 1) :=
  onceIn_at (n := 3) (x := "UnghostLib") (by decide +kernel) OA_1_0 OB_1_0 OC_1_0 (by decide +kernel) O_2
theorem OA_0_3 : laterUses? ((modDefs mods "TLAPS").drop 3) = true := by decide +kernel
theorem OA_0_2 : laterUses? ((modDefs mods "TLAPS").drop 2) = true := laterUses?_at (by decide +kernel) OA_0_3
theorem OA_0_1 : laterUses? ((modDefs mods "TLAPS").drop 1) = true := laterUses?_at (by decide +kernel) OA_0_2
theorem OA_0_0 : laterUses? ((modDefs mods "TLAPS").drop 0) = true := laterUses?_at (by decide +kernel) OA_0_1
theorem OB_0_3 : ((modDefs mods "TLAPS").drop 3).all (onceB? D) = true := by decide +kernel
theorem OB_0_2 : ((modDefs mods "TLAPS").drop 2).all (onceB? D) = true := all_at (by decide +kernel) OB_0_3
theorem OB_0_1 : ((modDefs mods "TLAPS").drop 1).all (onceB? D) = true := all_at (by decide +kernel) OB_0_2
theorem OB_0_0 : ((modDefs mods "TLAPS").drop 0).all (onceB? D) = true := all_at (by decide +kernel) OB_0_1
theorem OC_0_3 : ((modDefs mods "TLAPS").drop 3).all (onceC? D (modOwn mods 4 "TLAPS")) = true := by decide +kernel
theorem OC_0_2 : ((modDefs mods "TLAPS").drop 2).all (onceC? D (modOwn mods 4 "TLAPS")) = true := all_at (by decide +kernel) OC_0_3
theorem OC_0_1 : ((modDefs mods "TLAPS").drop 1).all (onceC? D (modOwn mods 4 "TLAPS")) = true := all_at (by decide +kernel) OC_0_2
theorem OC_0_0 : ((modDefs mods "TLAPS").drop 0).all (onceC? D (modOwn mods 4 "TLAPS")) = true := all_at (by decide +kernel) OC_0_1
theorem O_0 : OnceIn mods D (onceL.drop 0) :=
  onceIn_at (n := 3) (x := "TLAPS") (by decide +kernel) OA_0_0 OB_0_0 OC_0_0 (by decide +kernel) O_1

theorem once_ok : once? mods D (mods.length + 1) m = true :=
  once?_of_kids (L := onceL) (by decide +kernel) (by decide +kernel) O_0

set_option maxHeartbeats 4000000 in
/-- The module as written means what its definitions do. -/
theorem sem_eq {U : Type} (M : Model U) (c : Consts U) (e : Expr) (he : ok e = true) :
    sem M c e = M.den (S M c) e := by
  rw [sem, ← M.modSem_prune dropped mods0 (mods.length + 1) m prunable (by rfl), mods_eq, M.modSem_once (plain?_sound (by kdecide)) D_later D_nodup once_ok (by kdecide), Model.sem, scopeRec_flat D_later]
  rfl

/-- Double(n) == n + n -/
theorem «lookup_Double» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Double" = some (.op fun as => M.den (M.bindParams ["n"] as ++ S M c) (.op "+" [.name "n", .name "n"])) :=
  lookup_flat (D := D) (ps := ["n"]) D_later D_nodup (List.mem_of_getElem? (i := 0) rfl)
    (by decide +kernel)

/-- DoubleZero == Double(0) = 0 -/
theorem «lookup_DoubleZero» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "DoubleZero" = some (.exp (M.den (S M c) (.op
  "="
  [.op "Double" [.int 0], .int 0]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 1) rfl)
    (by decide +kernel)

/-- PTL == TRUE -/
theorem «lookup_PTL» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "PTL" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 2) rfl)
    (by decide +kernel)

/-- SMT == TRUE -/
theorem «lookup_SMT» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "SMT" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 3) rfl)
    (by decide +kernel)

/-- Zenon == TRUE -/
theorem «lookup_Zenon» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Zenon" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 4) rfl)
    (by decide +kernel)

/-- Init == x = 0 -/
theorem «lookup_Init» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Init" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 0]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 5) rfl)
    (by decide +kernel)

/-- Next == x' = Double(x) + 1 -/
theorem «lookup_Next» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Next" = some (.exp (M.den (S M c) (.op
  "="
  [.op "'" [.name "x"],
   .op
     "+"
     [.op "Double" [.name "x"], .int 1]]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 6) rfl)
    (by decide +kernel)

/-- Spec == Init /\ [] [Next]_x -/
theorem «lookup_Spec» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Spec" = some (.exp (M.den (S M c) (.op
  "/\\"
  [.name "Init",
   .op
     "[]"
     [.op "[A]_" [.name "Next", .name "x"]]]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 7) rfl)
    (by decide +kernel)

/-- Inv == x = 0 -/
theorem «lookup_Inv» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Inv" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 0]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 8) rfl)
    (by decide +kernel)

/-- Safe == Spec => [] Inv -/
theorem «lookup_Safe» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Safe" = some (.exp (M.den (S M c) (.op
  "=>"
  [.name "Spec", .op "[]" [.name "Inv"]]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 9) rfl)
    (by decide +kernel)


/-- A name neither the module defines, nor a constant, nor the prelude:
a variable, or an operator TLAPS has. -/
theorem S_none {U : Type} (M : Model U) (c : Consts U) (x : _root_.String)
    (h : (D.map (·.1) ++ (cnames ++ onames) ++ prelude.map (·.1)).contains x = false) : (S M c).lookup x = none :=
  constsScope_none h

/-- The names a definition may mean: the module's, its constants' and the prelude's. -/
def defNames : List _root_.String := D.map (·.1) ++ (cnames ++ onames) ++ prelude.map (·.1)

/-- Double reads each argument only where it is applied, as each operator it applies does. -/
theorem «pw_Double» {U : Type} (M : Model U) (c : Consts U) : PwScope M none defNames ["Double"] (S M c) :=
  PwScope.op (PwScope.nil (fr := none) fun x hx => S_none M c x hx) («lookup_Double» M c) (by kdecide)

/-- Double of arguments that mean the same at a moment means the same there. -/
theorem «agree_Double» {U : Type} (M : Model U) (c : Consts U) :
    ∀ f, (S M c).lookup "Double" = some (.op f) → ∀ as as' m, ArgsAt m m as as' → f as m = f as' m :=
  fun f hf as as' m => PwScope.agree («pw_Double» M c) (by decide +kernel) hf (Model.FreeAgree.refl _ m) as as'

/-- Double reads no variable: it reads each argument only where it is applied, at any moment. -/
theorem «rigid_Double» {U : Type} (M : Model U) (c : Consts U) : PwScope M (some stdNames) defNames ["Double"] (S M c) :=
  PwScope.op (PwScope.nil (fr := (some stdNames)) fun x hx => S_none M c x hx) («lookup_Double» M c) (by kdecide)

/-- Double of expressions means a function of their values, at any moment. -/
theorem «val_Double» {U : Type} (M : Model U) (c : Consts U) :
    ∀ f, (S M c).lookup "Double" = some (.op f) → ∃ g : List U → U, (∀ (e1 : Exp U) (m : Moment U), f [.exp e1] m = g [e1 m]) ∧
      ∀ (ae1 : U) (m : Moment U), f [.const ae1] m = g [ae1] :=
  fun f hf => (PwScope.val («rigid_Double» M c) (by decide +kernel) hf).imp fun g hg =>
    ⟨fun e1 m => hg [e1] m, fun ae1 m => hg [fun _ => ae1] m⟩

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

/-- + -/
theorem none_1 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "+" = none := S_none M c _ (by decide +kernel)

/-- = -/
theorem none_2 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "=" = none := S_none M c _ (by decide +kernel)

/-- x -/
theorem none_3 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "x" = none := S_none M c _ (by decide +kernel)

/-- ' -/
theorem none_4 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "'" = none := S_none M c _ (by decide +kernel)

/-- /\ -/
theorem none_5 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "/\\" = none := S_none M c _ (by decide +kernel)

/-- [] -/
theorem none_6 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "[]" = none := S_none M c _ (by decide +kernel)

/-- [A]_ -/
theorem none_7 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "[A]_" = none := S_none M c _ (by decide +kernel)

/-- => -/
theorem none_8 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "=>" = none := S_none M c _ (by decide +kernel)

/-- THEOREM Double(0) = 0 -/
def claim_DoubleZero : Expr :=
  .op
  "="
  [.op "Double" [.int 0], .int 0]

/-- <1>1. Init => Inv -/
def claim_Safe_11 : Expr :=
  .op "=>" [.name "Init", .name "Inv"]

/-- <1>2. Inv /\ [Next]_x => Inv' -/
def claim_Safe_12 : Expr :=
  .op
  "=>"
  [.op
     "/\\"
     [.name "Inv",
      .op "[A]_" [.name "Next", .name "x"]],
   .op "'" [.name "Inv"]]

/-- <1> QED of THEOREM Spec => [] Inv -/
def claim_Safe_qed : Expr :=
  .op
  "=>"
  [.name "Spec", .op "[]" [.name "Inv"]]

/-- Unfolds the claims, TLAPS's operators, and the definitions whose
`lookup_X` it is given: the others stay as they are, as `DEF` has it. -/
syntax (name := unfoldDefs) "unfold_defs" " [" Lean.Parser.Tactic.simpLemma,* "]" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| unfold_defs [$ls,*] $[$loc]?) => do
    -- the names as data: a quotation that lists them nests one level for each,
    -- past `maxRecDepth` for a long proof's
    let ds ← #[`Valid, `Model.den, `Model.denList, `Model.denArgs, `List.lookup, `List.map, `String.reduceBEq, `ite_true, `ite_false, `prim_other, `actOps, `free_var, `free_Nat, `free_Int, `free_BOOLEAN, `free_STRING, `prim_prime, `prim_unchanged, `prim_box, `prim_angle, `prim_enabled, `prime_step, `Model.bindParams, `List.zip, `List.zipWith_cons_cons, `List.zipWith_nil_left, `List.zipWith_nil_right, `List.length_cons, `List.length_nil, `List.replicate_zero, `List.cons_append, `List.nil_append, `List.append_nil, `List.map_cons, `List.map_nil, `Nat.reduceAdd, `Nat.reduceSub, `Model.Arg.toExp, `Model.denUpdates, `List.foldl_cons, `List.foldl_nil, `claim_DoubleZero, `claim_Safe_11, `claim_Safe_12, `claim_Safe_qed, `none_1, `none_2, `none_3, `none_4, `none_5, `none_6, `none_7, `none_8, `tla_enum, `tla_tuple, `tla_product, `tla_if, `tla_not, `tla_conj, `tla_disj, `tla_imp, `tla_iff, `tla_eq, `tla_neq, `tla_mem, `tla_notin, `tla_subseteq, `tla_subset, `tla_supseteq, `tla_supset, `tla_cup, `tla_cap, `tla_setminus, `tla_SUBSET, `tla_UNION, `tla_DOMAIN, `tla_app, `tla_funcSet, `tla_oneArg, `tla_extend, `tla_Seq, `tla_Len, `tla_add, `tla_sub, `tla_mul, `tla_div, `tla_mod, `tla_neg, `tla_le, `tla_ge, `tla_lt, `tla_gt, `tla_intvl].mapM fun n =>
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
theorem DoubleZero {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_DoubleZero { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla [«lookup_Double»]) | sorry

/-- DoubleZero, of its steps, in the module's definitions. -/
theorem DoubleZero_steps {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_DoubleZero { cur := s, nxt := t }) :=
  (DoubleZero M c h hA)

/-- DoubleZero, in the module as written. -/
theorem DoubleZero_holds {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (sem M c claim_DoubleZero { cur := s, nxt := t }) := by
  rw [sem_eq M c claim_DoubleZero (by decide +kernel)]
  simpa only [atom_sat, box_sat, wf_sat, sf_sat, leadsTo_sat, and_sat] using DoubleZero_steps M c h hA

set_option maxHeartbeats 9000000 in
theorem Safe_11 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Safe_11 { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla [«lookup_Init», «lookup_Inv»]) | (intro s t; have late_0 := (DoubleZero_steps M c h hA) s t; tla_bounded 1000000 (tla [«lookup_Init», «lookup_Inv»])) | tla_capped (intro s t; have late_0 := (DoubleZero_steps M c h hA) s t; tla [«lookup_Init», «lookup_Inv», «lookup_Double»]) | sorry

set_option maxHeartbeats 9000000 in
theorem Safe_12 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Safe_12 { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla [«lookup_Double», «lookup_Next», «lookup_Inv»]) | sorry

theorem Safe_qed {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_Safe_11 : ∀ s t, M.holds (M.den (S M c) claim_Safe_11 { cur := s, nxt := t }))
    (h_Safe_12 : ∀ s t, M.holds (M.den (S M c) claim_Safe_12 { cur := s, nxt := t })) :
    ∀ b, M.holds (M.den (S M c) (.name "Init") (stepAt b 0)) →
      (∀ k, M.holds (M.den (S M c) (.op "[A]_" [.name "Next", .name "x"]) (stepAt b k))) →
      ∀ k, M.holds (M.den (S M c) (.name "Inv") (stepAt b k)) :=
  inv1 M c (.name "Inv") (by decide +kernel) h_Safe_11 h_Safe_12 (fun _ _ => closeE_imp_self (hs := []) (S_none M c "=>" (by decide +kernel)) (by simp) _)

/-- Safe, of its steps, in the module's definitions. -/
theorem Safe_steps {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ b, M.holds (M.den (S M c) (.name "Init") (stepAt b 0)) →
      (∀ k, M.holds (M.den (S M c) (.op "[A]_" [.name "Next", .name "x"]) (stepAt b k))) →
      ∀ k, M.holds (M.den (S M c) (.name "Inv") (stepAt b k)) :=
  (Safe_qed M c h hA (Safe_11 M c h hA) (Safe_12 M c h hA))

/-- Safe, in the module as written. -/
theorem Safe_holds {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ b, (Ltl.atom (sem M c (.name "Init")) true).Sat (stepI M) b →
      (ltlBox (sem M c (.op "[A]_" [.name "Next", .name "x"]))).Sat (stepI M) b →
      (ltlBox (sem M c (.name "Inv"))).Sat (stepI M) b := by
  rw [sem_eq M c (.name "Init") (by decide +kernel), sem_eq M c (.op "[A]_" [.name "Next", .name "x"]) (by decide +kernel), sem_eq M c (.name "Inv") (by decide +kernel)]
  simpa only [atom_sat, box_sat, wf_sat, sf_sat, leadsTo_sat, and_sat] using Safe_steps M c h hA

/-- The checker's context of the module's definitions, its constants
given `Γ`'s values, evaluating `n` deep, `states` and `enabled` what it has
found. -/
def toLtlWorld (Γ : List (_root_.String × Val)) (n : _root_.Nat) (states : Option (List State))
    (enabled : Option (State → Env → Expr → Manyanlib.Ref.M Bool)) : Ctx :=
  tie Oracle.exec { modWorld Γ D ["x"] with states, enabled } n

theorem toLtlWorld_w (Γ n states enabled) :
    (toLtlWorld Γ n states enabled).w = { modWorld Γ D ["x"] with states, enabled } := by
  cases n <;> rfl

/-- Its temporal definitions. -/
def temporals : List _root_.String := ["Spec", "Safe"]

theorem calm_world (Γ n states enabled) : CalmWorld (toLtlWorld Γ n states enabled) temporals :=
  calmWorld_of (D := D) (vars := ["x"]) (by rw [toLtlWorld_w]) (by decide +kernel)

/-- The scope `atomIn` reads an expression in, of this module, is `S`. -/
theorem sem_D {U : Type} (M : Model U) (c : Consts U) (e : Expr) : M.sem (κ M c) D e = M.den (S M c) e := by
  rw [Model.sem, scopeRec_flat D_later]
  rfl

set_option maxRecDepth 8192 in
/-- Safe, of the formula `toLtl` writes of it in a context of the module's
definitions, its constants of any values `v`: each behavior satisfies it,
its atoms read as the checker's `atomIn` has them, the constants the same
values' (`constScope`, as `specSys`'s). -/
theorem Safe_toLtl {U : Type} (M : Model U) (h : M.Axioms) (ι : _root_.String → U)
    (n : _root_.Nat) (states : Option (List State))
    (enabled : Option (State → Env → Expr → Manyanlib.Ref.M Bool)) :
    ∃ f, toLtl (toLtlWorld [] n states enabled) [] true (.op
  "=>"
  [.name "Spec", .op "[]" [.name "Inv"]]) 0 = .ok f ∧
      ∀ b : _root_.Nat → _root_.String → U, f.Sat (fun a => stepI M (M.atomIn ι (M.constScope ι []) D a.2 a.1)) b := by
  let c : Consts U := ⟨cOf M ι [], fun _ _ => M.default⟩
  have hκ : M.constScope ι [] = κ M c := by rw [constScope_eq (by simp)]; rfl
  rw [hκ]
  have calm_world := calm_world [] n states enabled
  have hd : (toLtlWorld [] n states enabled).w.defs = (modWorld [] D ["x"]).defs := by rw [toLtlWorld_w]
  have lk : ∀ x v, (modWorld [] D ["x"]).defs.lookup x = some v → (toLtlWorld [] n states enabled).lookup [] x = some v :=
    fun x v h => by simp [Ctx.lookup, hd, h]
  have lk_none : ∀ x, (modWorld [] D ["x"]).defs.lookup x = none → (toLtlWorld [] n states enabled).lookup [] x = none :=
    fun x h => by simp [Ctx.lookup, hd, h]
  have nf : ∀ ρ e, (toLtlWorld [] 0 none none).constLevel 100 ρ e = false → constBool (toLtlWorld [] n states enabled) ρ e = none :=
    fun ρ e h => constBool_none (by rw [toLtlWorld_w, toLtlWorld_w]) (by rw [toLtlWorld_w, toLtlWorld_w]) h
  have hA : Assumed M c := trivial
  have hr : ∀ e, (∀ y, e = .op "ENABLED" [y] → enabledMarks y = none) → M.atomIn ι (κ M c) D [] e = M.den (S M c) e :=
    fun e he => (atomIn_reads e he).trans (sem_D M c e)
  exact sat_of_writes (r := fun a => M.atomIn ι (κ M c) D a.2 a.1) (ρ := []) (k := 64)
    (writes_imp (temporal_hot calm_world (.left (by decide) (.name (d := .op
  "/\\"
  [.name "Init",
   .op
     "[]"
     [.op "[A]_" [.name "Next", .name "x"]]]) (by decide +kernel) (by decide) (.inl (lk _ _ rfl)) (.right (by decide) (by decide +kernel) (.op (n := 0) (by decide))))) (by decide)) (writes_name (temporal_hot calm_world (.name (d := .op
  "/\\"
  [.name "Init",
   .op
     "[]"
     [.op "[A]_" [.name "Next", .name "x"]]]) (by decide +kernel) (by decide) (.inl (lk _ _ rfl)) (.right (by decide) (by decide +kernel) (.op (n := 0) (by decide)))) (by decide)) (.inl (lk _ _ rfl)) (writes_and (temporal_hot calm_world (.right (by decide) (by decide +kernel) (.op (n := 0) (by decide))) (by decide)) (writes_atom (temporal_calm calm_world (by decide +kernel) 64) (reads_of_atom (nf _ _ (by decide +kernel)) (hr _ (fun _ h => by simp at h)))) (writes_box (temporal_calm calm_world (by decide +kernel) 64) (reads_of_atom (nf _ _ (by decide +kernel)) (hr _ (fun _ h => by simp at h)))))) (writes_box (temporal_calm calm_world (by decide +kernel) 64) (reads_of_atom (nf _ _ (by decide +kernel)) (hr _ (fun _ h => by simp at h)))))
    (by decide) (fun b ⟨H0, Hb⟩ => box_sat.2 (Safe_steps M c h hA b (atom_sat.1 H0) (box_sat.1 Hb)))

set_option maxRecDepth 8192 in
/-- Safe: `Inv` holds at each state of each behavior of
`specSys` where the constants have `Γ`'s values and the model `md` has
`Init` as an atom of the first state and `[Next]_x` as an action of each step. -/
theorem Safe_spec {U : Type} (M : Model U) (h : M.Axioms) (ι : _root_.String → U)
    (Γ : List (_root_.String × Val)) (hΓ : Γ.map (·.1) = cnames) (hA : Assumed M (⟨cOf M ι Γ, fun _ _ => M.default⟩)) (md : Manyanlib.Ref.Model)
    (hi : Ltl.atom ((.name "Init" : Expr), ([] : Env)) true ∈ md.init)
    (hb : ((.op "[A]_" [.name "Next", .name "x"] : Expr), ([] : Env)) ∈ md.box) :
    ∀ b, (specSys M ι Γ D md).Behaves b →
      ∀ k, M.holds (M.sem (M.constScope ι Γ) D (.name "Inv") (M.moment ι (b k) (b k))) :=
  spec_of_steps (ρ := S M (⟨cOf M ι Γ, fun _ _ => M.default⟩))
    (by rw [constScope_eq (by rw [hΓ]; decide +kernel), hΓ]; rfl)
    D_later (S_none M _ _ (by kdecide))
    (by unfold S; exact statePred_of_scope (constsScope_state _ _ _) (by kdecide))
    (by unfold S; exact statePred_of_scope (constsScope_state _ _ _) (by kdecide))
    (by unfold S; exact statePred_of_scope (constsScope_state _ _ _) (by kdecide))
    (Safe_steps M (⟨cOf M ι Γ, fun _ _ => M.default⟩) h hA) hi hb

end UnghostBad
