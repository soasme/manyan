import Manyanlib.Ref.Spec.ProveFlat
import Manyanlib.Ref.Spec.Induction
import Manyanlib.Ref.Spec.Tla
import Manyanlib.Ref.Spec.Liveness
import Manyanlib.Ref.Spec.Diamond
import Manyanlib.Ref.Spec.DropLocal

/-! Goals of the theorems of module DropBad, one for each step of their
proofs: of every model of TLAPS's axioms, each constant of any value (`c`)
the assumptions hold of. Written by `manyan-sem prove`. -/

set_option linter.unusedVariables false
set_option autoImplicit false

namespace DropBad
open Manyanlib.Ref Manyanlib.Ref.Spec Manyanlib.Ref.Spec.Model

def m : Module :=
  { name := "DropBad", extends_ := ["DropS", "DropQ", "DropR", "TLAPS"], consts := [], vars := [],
    arities := [], locals := [], declAt := [],
    instances := [],
    assumes := [],
    defs := [
      ("Both", [], .op
  "/\\"
  [.op
     "/\\"
     [.op
        "="
        [.op "Twice" [.name "Zero"], .int 3],
      .op
        "="
        [.op "Inc" [.int 1], .int 2]],
   .name "Fact"])] }

def mods : List Module := [
  { name := "DropS", extends_ := ["Naturals"], consts := [], vars := [],
    arities := [], locals := [], declAt := [],
    instances := [],
    assumes := [],
    defs := [
      ("Fact", [], .bind
  (.all)
  "n"
  (.name "Nat")
  (.op
    ">"
    [.op "+" [.name "n", .int 1],
     .name "n"]))] },
  { name := "DropP", extends_ := ["Naturals"], consts := [], vars := [],
    arities := [], locals := [], declAt := [],
    instances := [],
    assumes := [],
    defs := [
      ("Zero", [], .int 0),
      ("Succ", ["n"], .op "+" [.name "n", .int 1])] },
  { name := "DropQ", extends_ := ["DropP"], consts := [], vars := [],
    arities := [], locals := [], declAt := [],
    instances := [],
    assumes := [],
    defs := [
      ("Twice", ["n"], .op "Succ" [.op "Succ" [.name "n"]])] },
  { name := "DropR", extends_ := ["DropP"], consts := [], vars := [],
    arities := [], locals := [], declAt := [],
    instances := [],
    assumes := [],
    defs := [
      ("Inc", ["n"], .op "Succ" [.name "n"])] },
  { name := "TLAPS", extends_ := [], consts := [], vars := [],
    arities := [], locals := [], declAt := [],
    instances := [],
    assumes := [],
    defs := [
      ("PTL", [], .bool true),
      ("SMT", [], .bool true),
      ("Zenon", [], .bool true)] }]

/-- The modules as written: `mods` has none of the `LOCAL INSTANCE`s of those
whose definitions mention none of what they instance, which they export as they do without. -/
def modsL : List Module := [
  { name := "DropS", extends_ := ["Naturals"], consts := [], vars := [],
    arities := [], locals := [], declAt := [],
    instances := [{ name := "", params := [], module := "DropP", substs := [], isLocal := true, after := 0 }],
    assumes := [],
    defs := [
      ("Fact", [], .bind
  (.all)
  "n"
  (.name "Nat")
  (.op
    ">"
    [.op "+" [.name "n", .int 1],
     .name "n"]))] },
  { name := "DropP", extends_ := ["Naturals"], consts := [], vars := [],
    arities := [], locals := [], declAt := [],
    instances := [],
    assumes := [],
    defs := [
      ("Zero", [], .int 0),
      ("Succ", ["n"], .op "+" [.name "n", .int 1])] },
  { name := "DropQ", extends_ := ["DropP"], consts := [], vars := [],
    arities := [], locals := [], declAt := [],
    instances := [],
    assumes := [],
    defs := [
      ("Twice", ["n"], .op "Succ" [.op "Succ" [.name "n"]])] },
  { name := "DropR", extends_ := ["DropP"], consts := [], vars := [],
    arities := [], locals := [], declAt := [],
    instances := [],
    assumes := [],
    defs := [
      ("Inc", ["n"], .op "Succ" [.name "n"])] },
  { name := "TLAPS", extends_ := [], consts := [], vars := [],
    arities := [], locals := [], declAt := [],
    instances := [],
    assumes := [],
    defs := [
      ("PTL", [], .bool true),
      ("SMT", [], .bool true),
      ("Zenon", [], .bool true)] }]

theorem mods_drop : modsL.map Spec.Model.dropLocal = mods := by rfl

theorem drop_ok : Spec.Model.drops? modsL (mods.length + 1) m = true := by decide +kernel

theorem drop_loc : Spec.Model.localInst? m = false := by decide +kernel

/-- The constants, of the module and those it extends. -/
def cnames : List _root_.String := []

/-- The operator constants, of the module and those it extends. -/
def onames : List _root_.String := []

/-- The constants, each `c`'s value or operator of values. -/
noncomputable def κ {U : Type} (M : Model U) (c : Consts U) : Scope U :=
  M.constsScope cnames onames c

/-- What `e` means in the module as written. -/
noncomputable def sem {U : Type} (M : Model U) (c : Consts U) (e : Expr) : Exp U :=
  M.modSem modsL (mods.length + 1) m (κ M c) e

/-- The definitions of the module and of those it extends, in order, each
once: some module is reached twice. -/
def D : List (_root_.String × List _root_.String × Expr) := [
  ("Fact", [], .bind
  (.all)
  "n"
  (.name "Nat")
  (.op
    ">"
    [.op "+" [.name "n", .int 1],
     .name "n"])),
  ("Zero", [], .int 0),
  ("Succ", ["n"], .op "+" [.name "n", .int 1]),
  ("Twice", ["n"], .op "Succ" [.op "Succ" [.name "n"]]),
  ("Inc", ["n"], .op "Succ" [.name "n"]),
  ("PTL", [], .bool true),
  ("SMT", [], .bool true),
  ("Zenon", [], .bool true),
  ("Both", [], .op
  "/\\"
  [.op
     "/\\"
     [.op
        "="
        [.op "Twice" [.name "Zero"], .int 3],
      .op
        "="
        [.op "Inc" [.int 1], .int 2]],
   .name "Fact"])]

def ok (e : Expr) : Bool := true

/-- The scope they make. -/
noncomputable def S {U : Type} (M : Model U) (c : Consts U) : Scope U :=
  M.scopeOf (κ M c ++ M.preludeScope) D

/-- Each definition uses only what is defined before it, and no name twice:
checked once, as each lemma below needs both. -/
theorem D_later_9 : laterUses? (D.drop 9) = true := by decide +kernel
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
def onceT : List (_root_.Nat × Module) := onceTree mods (mods.length + 1) m
theorem oh_0 : onceHead? D (onceT.getD 0 (0, m)).2 = true := by decide +kernel
theorem oc_0_0 : onceChunk? mods D (onceT.getD 0 (0, m)).1 (onceT.getD 0 (0, m)).2 0 1 = true := by decide +kernel
theorem oc_0_1 : onceChunk? mods D (onceT.getD 0 (0, m)).1 (onceT.getD 0 (0, m)).2 1 1 = true := by decide +kernel
theorem oc_0_2 : onceChunk? mods D (onceT.getD 0 (0, m)).1 (onceT.getD 0 (0, m)).2 2 1 = true := by decide +kernel
theorem oc_0_3 : onceChunk? mods D (onceT.getD 0 (0, m)).1 (onceT.getD 0 (0, m)).2 3 1 = true := by decide +kernel
theorem ol_0 : onceLevel? mods D (onceT.getD 0 (0, m)).1 (onceT.getD 0 (0, m)).2 = true :=
  onceLevel?_of_chunks (by decide +kernel) oh_0 1 4 (by decide +kernel) fun j hj => match j, hj with
    | 0, _ => oc_0_0 | 1, _ => oc_0_1 | 2, _ => oc_0_2 | 3, _ => oc_0_3
    | _ + 4, h => absurd h (by omega)
theorem oh_1 : onceHead? D (onceT.getD 1 (0, m)).2 = true := by decide +kernel
theorem oc_1_0 : onceChunk? mods D (onceT.getD 1 (0, m)).1 (onceT.getD 1 (0, m)).2 0 1 = true := by decide +kernel
theorem oc_1_1 : onceChunk? mods D (onceT.getD 1 (0, m)).1 (onceT.getD 1 (0, m)).2 1 1 = true := by decide +kernel
theorem oc_1_2 : onceChunk? mods D (onceT.getD 1 (0, m)).1 (onceT.getD 1 (0, m)).2 2 1 = true := by decide +kernel
theorem oc_1_3 : onceChunk? mods D (onceT.getD 1 (0, m)).1 (onceT.getD 1 (0, m)).2 3 1 = true := by decide +kernel
theorem ol_1 : onceLevel? mods D (onceT.getD 1 (0, m)).1 (onceT.getD 1 (0, m)).2 = true :=
  onceLevel?_of_chunks (by decide +kernel) oh_1 1 4 (by decide +kernel) fun j hj => match j, hj with
    | 0, _ => oc_1_0 | 1, _ => oc_1_1 | 2, _ => oc_1_2 | 3, _ => oc_1_3
    | _ + 4, h => absurd h (by omega)
theorem oh_2 : onceHead? D (onceT.getD 2 (0, m)).2 = true := by decide +kernel
theorem oc_2_0 : onceChunk? mods D (onceT.getD 2 (0, m)).1 (onceT.getD 2 (0, m)).2 0 1 = true := by decide +kernel
theorem oc_2_1 : onceChunk? mods D (onceT.getD 2 (0, m)).1 (onceT.getD 2 (0, m)).2 1 1 = true := by decide +kernel
theorem oc_2_2 : onceChunk? mods D (onceT.getD 2 (0, m)).1 (onceT.getD 2 (0, m)).2 2 1 = true := by decide +kernel
theorem oc_2_3 : onceChunk? mods D (onceT.getD 2 (0, m)).1 (onceT.getD 2 (0, m)).2 3 1 = true := by decide +kernel
theorem ol_2 : onceLevel? mods D (onceT.getD 2 (0, m)).1 (onceT.getD 2 (0, m)).2 = true :=
  onceLevel?_of_chunks (by decide +kernel) oh_2 1 4 (by decide +kernel) fun j hj => match j, hj with
    | 0, _ => oc_2_0 | 1, _ => oc_2_1 | 2, _ => oc_2_2 | 3, _ => oc_2_3
    | _ + 4, h => absurd h (by omega)
theorem oh_3 : onceHead? D (onceT.getD 3 (0, m)).2 = true := by decide +kernel
theorem oc_3_0 : onceChunk? mods D (onceT.getD 3 (0, m)).1 (onceT.getD 3 (0, m)).2 0 1 = true := by decide +kernel
theorem oc_3_1 : onceChunk? mods D (onceT.getD 3 (0, m)).1 (onceT.getD 3 (0, m)).2 1 1 = true := by decide +kernel
theorem oc_3_2 : onceChunk? mods D (onceT.getD 3 (0, m)).1 (onceT.getD 3 (0, m)).2 2 1 = true := by decide +kernel
theorem oc_3_3 : onceChunk? mods D (onceT.getD 3 (0, m)).1 (onceT.getD 3 (0, m)).2 3 1 = true := by decide +kernel
theorem ol_3 : onceLevel? mods D (onceT.getD 3 (0, m)).1 (onceT.getD 3 (0, m)).2 = true :=
  onceLevel?_of_chunks (by decide +kernel) oh_3 1 4 (by decide +kernel) fun j hj => match j, hj with
    | 0, _ => oc_3_0 | 1, _ => oc_3_1 | 2, _ => oc_3_2 | 3, _ => oc_3_3
    | _ + 4, h => absurd h (by omega)
theorem oh_4 : onceHead? D (onceT.getD 4 (0, m)).2 = true := by decide +kernel
theorem oc_4_0 : onceChunk? mods D (onceT.getD 4 (0, m)).1 (onceT.getD 4 (0, m)).2 0 1 = true := by decide +kernel
theorem oc_4_1 : onceChunk? mods D (onceT.getD 4 (0, m)).1 (onceT.getD 4 (0, m)).2 1 1 = true := by decide +kernel
theorem oc_4_2 : onceChunk? mods D (onceT.getD 4 (0, m)).1 (onceT.getD 4 (0, m)).2 2 1 = true := by decide +kernel
theorem oc_4_3 : onceChunk? mods D (onceT.getD 4 (0, m)).1 (onceT.getD 4 (0, m)).2 3 1 = true := by decide +kernel
theorem ol_4 : onceLevel? mods D (onceT.getD 4 (0, m)).1 (onceT.getD 4 (0, m)).2 = true :=
  onceLevel?_of_chunks (by decide +kernel) oh_4 1 4 (by decide +kernel) fun j hj => match j, hj with
    | 0, _ => oc_4_0 | 1, _ => oc_4_1 | 2, _ => oc_4_2 | 3, _ => oc_4_3
    | _ + 4, h => absurd h (by omega)
theorem oh_5 : onceHead? D (onceT.getD 5 (0, m)).2 = true := by decide +kernel
theorem oc_5_0 : onceChunk? mods D (onceT.getD 5 (0, m)).1 (onceT.getD 5 (0, m)).2 0 1 = true := by decide +kernel
theorem oc_5_1 : onceChunk? mods D (onceT.getD 5 (0, m)).1 (onceT.getD 5 (0, m)).2 1 1 = true := by decide +kernel
theorem oc_5_2 : onceChunk? mods D (onceT.getD 5 (0, m)).1 (onceT.getD 5 (0, m)).2 2 1 = true := by decide +kernel
theorem oc_5_3 : onceChunk? mods D (onceT.getD 5 (0, m)).1 (onceT.getD 5 (0, m)).2 3 1 = true := by decide +kernel
theorem ol_5 : onceLevel? mods D (onceT.getD 5 (0, m)).1 (onceT.getD 5 (0, m)).2 = true :=
  onceLevel?_of_chunks (by decide +kernel) oh_5 1 4 (by decide +kernel) fun j hj => match j, hj with
    | 0, _ => oc_5_0 | 1, _ => oc_5_1 | 2, _ => oc_5_2 | 3, _ => oc_5_3
    | _ + 4, h => absurd h (by omega)
theorem oh_6 : onceHead? D (onceT.getD 6 (0, m)).2 = true := by decide +kernel
theorem oc_6_0 : onceChunk? mods D (onceT.getD 6 (0, m)).1 (onceT.getD 6 (0, m)).2 0 1 = true := by decide +kernel
theorem oc_6_1 : onceChunk? mods D (onceT.getD 6 (0, m)).1 (onceT.getD 6 (0, m)).2 1 1 = true := by decide +kernel
theorem oc_6_2 : onceChunk? mods D (onceT.getD 6 (0, m)).1 (onceT.getD 6 (0, m)).2 2 1 = true := by decide +kernel
theorem oc_6_3 : onceChunk? mods D (onceT.getD 6 (0, m)).1 (onceT.getD 6 (0, m)).2 3 1 = true := by decide +kernel
theorem ol_6 : onceLevel? mods D (onceT.getD 6 (0, m)).1 (onceT.getD 6 (0, m)).2 = true :=
  onceLevel?_of_chunks (by decide +kernel) oh_6 1 4 (by decide +kernel) fun j hj => match j, hj with
    | 0, _ => oc_6_0 | 1, _ => oc_6_1 | 2, _ => oc_6_2 | 3, _ => oc_6_3
    | _ + 4, h => absurd h (by omega)
theorem once_len : (onceTree mods (mods.length + 1) m).length = 7 := by decide +kernel
theorem once_ok : once? mods D (mods.length + 1) m = true :=
  once?_of_tree _ _ (forall_mem_of_getD (onceTree mods (mods.length + 1) m) (fun p => onceLevel? mods D p.1 p.2 = true) (0, m)
    fun i hi => match i, hi with
    | 0, _ => ol_0
    | 1, _ => ol_1
    | 2, _ => ol_2
    | 3, _ => ol_3
    | 4, _ => ol_4
    | 5, _ => ol_5
    | 6, _ => ol_6
    | _ + 7, h => by have := once_len; omega)
theorem once_D : D.all (fun q => ((flatPlain mods (mods.length + 1) m).map (·.1)).contains q.1) = true :=
  of_decide_eq_true (by decide +kernel)

/-- The module as written means what its definitions do. -/
theorem sem_eq {U : Type} (M : Model U) (c : Consts U) (e : Expr) (he : ok e = true) :
    sem M c e = M.den (S M c) e := by
  rw [sem, M.modSem_drop drop_ok drop_loc, mods_drop, M.modSem_once (plain?_sound (by decide +kernel)) D_later D_nodup once_ok once_D, Model.sem, scopeRec_flat D_later]
  rfl

/-- Fact == \A n \in Nat : n + 1 > n -/
theorem «lookup_Fact» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Fact" = some (.exp (M.den (S M c) (.bind
  (.all)
  "n"
  (.name "Nat")
  (.op
    ">"
    [.op "+" [.name "n", .int 1],
     .name "n"])))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 0) rfl)
    (by decide +kernel)

/-- Zero == 0 -/
theorem «lookup_Zero» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Zero" = some (.exp (M.den (S M c) (.int 0))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 1) rfl)
    (by decide +kernel)

/-- Succ(n) == n + 1 -/
theorem «lookup_Succ» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Succ" = some (.op fun as => M.den (M.bindParams ["n"] as ++ S M c) (.op "+" [.name "n", .int 1])) :=
  lookup_flat (D := D) (ps := ["n"]) D_later D_nodup (List.mem_of_getElem? (i := 2) rfl)
    (by decide +kernel)

/-- Twice(n) == Succ(Succ(n)) -/
theorem «lookup_Twice» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Twice" = some (.op fun as => M.den (M.bindParams ["n"] as ++ S M c) (.op "Succ" [.op "Succ" [.name "n"]])) :=
  lookup_flat (D := D) (ps := ["n"]) D_later D_nodup (List.mem_of_getElem? (i := 3) rfl)
    (by decide +kernel)

/-- Inc(n) == Succ(n) -/
theorem «lookup_Inc» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Inc" = some (.op fun as => M.den (M.bindParams ["n"] as ++ S M c) (.op "Succ" [.name "n"])) :=
  lookup_flat (D := D) (ps := ["n"]) D_later D_nodup (List.mem_of_getElem? (i := 4) rfl)
    (by decide +kernel)

/-- PTL == TRUE -/
theorem «lookup_PTL» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "PTL" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 5) rfl)
    (by decide +kernel)

/-- SMT == TRUE -/
theorem «lookup_SMT» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "SMT" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 6) rfl)
    (by decide +kernel)

/-- Zenon == TRUE -/
theorem «lookup_Zenon» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Zenon" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 7) rfl)
    (by decide +kernel)

/-- Both == Twice(Zero) = 3 /\ Inc(1) = 2 /\ Fact -/
theorem «lookup_Both» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Both" = some (.exp (M.den (S M c) (.op
  "/\\"
  [.op
     "/\\"
     [.op
        "="
        [.op "Twice" [.name "Zero"], .int 3],
      .op
        "="
        [.op "Inc" [.int 1], .int 2]],
   .name "Fact"]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 8) rfl)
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

/-- > -/
theorem none_2 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup ">" = none := S_none M c _ (by decide +kernel)

/-- + -/
theorem none_3 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "+" = none := S_none M c _ (by decide +kernel)

/-- /\ -/
theorem none_4 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "/\\" = none := S_none M c _ (by decide +kernel)

/-- = -/
theorem none_5 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "=" = none := S_none M c _ (by decide +kernel)

/-- THEOREM Twice(Zero) = 3 /\ Inc(1) = 2 /\ Fact -/
def claim_Both : Expr :=
  .op
  "/\\"
  [.op
     "/\\"
     [.op
        "="
        [.op "Twice" [.name "Zero"], .int 3],
      .op
        "="
        [.op "Inc" [.int 1], .int 2]],
   .name "Fact"]

/-- Unfolds the claims, TLAPS's operators, and the definitions whose
`lookup_X` it is given: the others stay as they are, as `DEF` has it. -/
syntax "unfold_defs" " [" Lean.Parser.Tactic.simpLemma,* "]" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| unfold_defs [$ls,*] $[$loc]?) =>
    `(tactic| simp (config := { decide := true }) only [↓ Model.den_record, ↓ Model.den_recordSet, Valid, Model.den, Model.denList, Model.denArgs, List.lookup, List.map, String.reduceBEq, ite_true, ite_false, prim_other, actOps, free_var, free_Nat, free_Int, free_BOOLEAN, free_STRING, prim_prime, prim_unchanged, prim_box, prim_angle, prim_enabled, prime_step, Model.bindParams, List.zip, List.zipWith_cons_cons, List.zipWith_nil_left, List.zipWith_nil_right, List.length_cons, List.length_nil, List.replicate_zero, List.cons_append, List.nil_append, List.append_nil, List.map_cons, List.map_nil, Nat.reduceAdd, Nat.reduceSub, Model.Arg.toExp, Model.denUpdates, List.foldl_cons, List.foldl_nil, claim_Both, none_1, none_2, none_3, none_4, none_5, tla_enum, tla_tuple, tla_product, tla_if, tla_not, tla_conj, tla_disj, tla_imp, tla_iff, tla_eq, tla_neq, tla_mem, tla_notin, tla_subseteq, tla_subset, tla_supseteq, tla_supset, tla_cup, tla_cap, tla_setminus, tla_SUBSET, tla_UNION, tla_DOMAIN, tla_app, tla_funcSet, tla_oneArg, tla_extend, tla_Seq, tla_Len, tla_add, tla_sub, tla_mul, tla_div, tla_mod, tla_neg, tla_le, tla_ge, tla_lt, tla_gt, tla_intvl, $ls,*] $[$loc]?)

/-- A step's goal, and the steps it cites, unfolded (of the definitions
given) and closed by `grind`. -/
syntax "tla" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| tla [$ls,*]) => `(tactic| (unfold_defs [$ls,*] at *; tla_close h))

set_option maxHeartbeats 4000000 in
theorem Both {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Both { cur := s, nxt := t }) := by
  first | tla [«lookup_Fact», «lookup_Zero», «lookup_Succ», «lookup_Twice», «lookup_Inc»] | sorry

/-- Both, of its steps, in the module's definitions. -/
theorem Both_steps {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Both { cur := s, nxt := t }) :=
  (Both M c h hA)

/-- Both, in the module as written. -/
theorem Both_holds {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (sem M c claim_Both { cur := s, nxt := t }) := by
  rw [sem_eq M c claim_Both (by decide +kernel)]
  simpa only [atom_sat, box_sat, wf_sat, sf_sat, leadsTo_sat, and_sat] using Both_steps M c h hA

end DropBad
