import Manyanlib.Ref.Spec.ProveFlat
import Manyanlib.Ref.Spec.OpenOnError
import Manyanlib.Ref.Spec.Induction
import Manyanlib.Ref.Spec.Tla
import Manyanlib.Ref.Spec.Liveness
import Manyanlib.Ref.Spec.ToLtl

/-! Goals of the theorems of module InstRecordBad, one for each step of their
proofs: of every model of TLAPS's axioms, each constant of any value (`c`)
the assumptions hold of. Written by `manyan-sem prove`. -/

set_option linter.unusedVariables false
set_option autoImplicit false


namespace InstRecordBad
open Manyanlib.Ref Manyanlib.Ref.Spec Manyanlib.Ref.Spec.Model
-- a theorem whose proof fails is left open, and the file builds
open Manyanlib.Ref.OpenOnError

def m : Module :=
  { name := "InstRecordBad", extends_ := ["Naturals", "TLAPS"], consts := ["P"], vars := ["s"],
    arities := [], locals := [], declAt := [("P", 0), ("s", 0)],
    instances := [{ name := "C", params := [], module := "InstRecordBase", substs := [], isLocal := false, after := 7 }],
    assumes := [],
    defs := [
      ("T", [], .recordSet
  [("lo", .name "Nat"), ("hi", .name "Nat")]),
      ("TypeOK", [], .op
  "\\in"
  [.name "s",
   .op "->" [.name "P", .name "T"]]),
      ("Init", [], .op
  "="
  [.name "s",
   .bind
     (.fcn)
     "p"
     (.name "P")
     (.record
       [("lo", .int 0), ("hi", .int 0)])]),
      ("Set", ["p", "b"], .op
  "/\\"
  [.op
     "<="
     [.op
        "app"
        [.op "app" [.name "s", .name "p"],
         .str "lo"],
      .name "b"],
   .op
     "="
     [.op "'" [.name "s"],
      .except
        (.name "s")
        [([.name "p", .str "lo"],
          .name "b")]]]),
      ("Next", [], .bind
  (.ex)
  "p"
  (.name "P")
  (.bind
    (.ex)
    "b"
    (.name "Nat")
    (.op "Set" [.name "p", .name "b"]))),
      ("Spec", [], .op
  "/\\"
  [.name "Init",
   .op
     "[]"
     [.op "[A]_" [.name "Next", .name "s"]]]),
      ("m", [], .bind
  (.fcn)
  "p"
  (.name "P")
  (.op
    "app"
    [.op "app" [.name "s", .name "p"],
     .str "lo"])),
      ("Refines", [], .op "=>" [.name "Spec", .name "C!Spec"])] }

def mods : List Module := [
  { name := "TLAPS", extends_ := [], consts := [], vars := [],
    arities := [], locals := [], declAt := [],
    instances := [],
    assumes := [],
    defs := [
      ("PTL", [], .bool true),
      ("SMT", [], .bool true),
      ("Zenon", [], .bool true)] },
  { name := "InstRecordBase", extends_ := ["Naturals"], consts := ["P"], vars := ["m"],
    arities := [], locals := [], declAt := [("P", 0), ("m", 0)],
    instances := [],
    assumes := [],
    defs := [
      ("Init", [], .op
  "="
  [.name "m",
   .bind
     (.fcn)
     "p"
     (.name "P")
     (.int 0)]),
      ("Raise", ["p", "b"], .op
  "/\\"
  [.op
     "<"
     [.op "app" [.name "m", .name "p"],
      .name "b"],
   .op
     "="
     [.op "'" [.name "m"],
      .except
        (.name "m")
        [([.name "p"], .name "b")]]]),
      ("Next", [], .bind
  (.ex)
  "p"
  (.name "P")
  (.bind
    (.ex)
    "b"
    (.name "Nat")
    (.op "Raise" [.name "p", .name "b"]))),
      ("Spec", [], .op
  "/\\"
  [.name "Init",
   .op
     "[]"
     [.op "[A]_" [.name "Next", .name "m"]]])] }]

/-- The constants, of the module and those it extends. -/
def cnames : List _root_.String := ["P"]

/-- The operator constants, of the module and those it extends. -/
def onames : List _root_.String := []

/-- The constants, each `c`'s value or operator of values. -/
noncomputable def κ {U : Type} (M : Model U) (c : Consts U) : Scope U :=
  M.constsScope cnames onames c

/-- What `e` means in the module as written. -/
noncomputable def sem {U : Type} (M : Model U) (c : Consts U) (e : Expr) : Exp U :=
  M.modSem mods (mods.length + 1) m (κ M c) e

/-- The module flattened, as `ref` flattens its instances (its static
checks left out: they reject a module and change no definition). -/
def fm : Module := okOr (flattenParts mods m [] (mods.length + 1) false) m

theorem hfl : flattenParts mods m [] (mods.length + 1) false = .ok fm :=
  eq_ok_of_isOk (x := flattenParts mods m [] (mods.length + 1) false) m (by decide +kernel)

/-- Its definitions, in order. -/
def D : List (_root_.String × List _root_.String × Expr) := [
  ("PTL", [], .bool true),
  ("SMT", [], .bool true),
  ("Zenon", [], .bool true),
  ("T", [], .recordSet
  [("lo", .name "Nat"), ("hi", .name "Nat")]),
  ("TypeOK", [], .op
  "\\in"
  [.name "s",
   .op "->" [.name "P", .name "T"]]),
  ("Init", [], .op
  "="
  [.name "s",
   .bind
     (.fcn)
     "p"
     (.name "P")
     (.record
       [("lo", .int 0), ("hi", .int 0)])]),
  ("Set", ["p", "b"], .op
  "/\\"
  [.op
     "<="
     [.op
        "app"
        [.op "app" [.name "s", .name "p"],
         .str "lo"],
      .name "b"],
   .op
     "="
     [.op "'" [.name "s"],
      .except
        (.name "s")
        [([.name "p", .str "lo"],
          .name "b")]]]),
  ("Next", [], .bind
  (.ex)
  "p"
  (.name "P")
  (.bind
    (.ex)
    "b"
    (.name "Nat")
    (.op "Set" [.name "p", .name "b"]))),
  ("Spec", [], .op
  "/\\"
  [.name "Init",
   .op
     "[]"
     [.op "[A]_" [.name "Next", .name "s"]]]),
  ("m", [], .bind
  (.fcn)
  "p"
  (.name "P")
  (.op
    "app"
    [.op "app" [.name "s", .name "p"],
     .str "lo"])),
  ("C!$m", [], .name "m"),
  ("C!$P", [], .name "P"),
  ("C!Init", [], .op
  "="
  [.name "C!$m",
   .bind
     (.fcn)
     "p"
     (.name "C!$P")
     (.int 0)]),
  ("C!Raise", ["p", "b"], .op
  "/\\"
  [.op
     "<"
     [.op "app" [.name "C!$m", .name "p"],
      .name "b"],
   .op
     "="
     [.op "'" [.name "C!$m"],
      .except
        (.name "C!$m")
        [([.name "p"], .name "b")]]]),
  ("C!Next", [], .bind
  (.ex)
  "p"
  (.name "C!$P")
  (.bind
    (.ex)
    "b"
    (.name "Nat")
    (.op "C!Raise" [.name "p", .name "b"]))),
  ("C!Spec", [], .op
  "/\\"
  [.name "C!Init",
   .op
     "[]"
     [.op
        "[A]_"
        [.name "C!Next", .name "C!$m"]]]),
  ("Refines", [], .op "=>" [.name "Spec", .name "C!Spec"])]

/-- An expression that names none of the names the flattening makes. -/
def bad : List _root_.String := ["C!$m", "C!$P"]

-- listed once: a `sem_eq` whose `ok` rebuilt the list would cost it each time (PConProof)
set_option maxHeartbeats 4000000 in
theorem bad_eq : m.instances.flatMap (instSubsts mods mods.length) ++ hidExt mods mods.length m = bad := by kdecide

def ok (e : Expr) : Bool := avoids? bad e

/-- The scope they make. -/
noncomputable def S {U : Type} (M : Model U) (c : Consts U) : Scope U :=
  M.scopeOf (κ M c ++ M.preludeScope) D

/-- Each definition uses only what is defined before it, and no name twice:
checked once, as each lemma below needs both. -/
theorem D_later_17 : laterUses? (D.drop 17) = true := by decide +kernel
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

theorem fm_defs : fm.defs = D := sameDefs?_sound (by kdecide)

theorem W_eq : extFlat mods mods.length m ++ (units m).flatMap (unitDefs mods mods.length m) = D := sameDefs?_sound (by kdecide)

def I0 : Instance := m.instances[0]'(by decide)
def N0 : Module := (mods.find? (·.name == I0.module)).getD m
def F0 : Module := okOr (flattenParts mods N0 [] mods.length false) m
theorem F0_flat : flattenParts mods N0 [] mods.length false = .ok F0 :=
  eq_ok_of_isOk (x := flattenParts mods N0 [] mods.length false) m (by kdecide)
theorem I0_nodup : ((hideLocals F0).vars ++ (hideLocals F0).consts).Nodup := nodup_of_keys (by kdecide)
theorem I0_names : ((hideLocals F0).defs.map (·.1)).Nodup := nodup_of_keys (by kdecide)
theorem I0_plain : plain? mods mods.length N0 = true := by kdecide
theorem I0_twin : untwinned? mods mods.length N0 = true := by kdecide
theorem I0_scoped : scopedFast? mods ((flatPlain mods mods.length N0).map (·.1)) mods.length N0 = true := by kdecide
theorem I0_enabled : sameDefs? (instEnabledAll I0.module (instXs I0 (hideLocals F0)) (hideLocals F0).defs (hideLocals F0).defs) (hideLocals F0).defs = true := by kdecide
theorem I0_apart : (((hideLocals F0).vars ++ (hideLocals F0).consts).all (fun c => !((hideLocals F0).defs.map (·.1)).contains c) && ((hideLocals F0).vars ++ (hideLocals F0).consts).all (fun c => ((hideLocals F0).defs.map (·.1)).all fun x => instInner I0 (hideLocals F0) c != instPre I0 ++ x)) = true := by kdecide
theorem I0_kept : (((hideLocals F0).vars ++ (hideLocals F0).consts).all (fun c => !instKept I0 c || (!(substNames I0 (hideLocals F0)).contains c && (isExp? ((extFlat mods mods.length m) ++ (((units m).drop 0).take 7).flatMap (unitDefs mods mods.length m)) cnames c || unbound? ((extFlat mods mods.length m) ++ (((units m).drop 0).take 7).flatMap (unitDefs mods mods.length m)) (cnames ++ onames) c && keptFree? I0 (hideLocals F0) c))) && ((hideLocals F0).vars ++ (hideLocals F0).consts).all (fun c => !instKept I0 c || declaredArity mods mods.length N0 c == 0)) = true := by kdecide
theorem I0_subs : ((((hideLocals F0).vars ++ (hideLocals F0).consts).filter (!instKept I0 ·)).all (fun c => (substNames I0 (hideLocals F0)).all fun z => (instSub I0 (hideLocals F0) c).1.contains z || !mentions? z (instSub I0 (hideLocals F0) c).2) && (((hideLocals F0).vars ++ (hideLocals F0).consts).filter (!instKept I0 ·)).all (subOk? mods mods.length N0 I0 (hideLocals F0) ((extFlat mods mods.length m) ++ (((units m).drop 0).take 7).flatMap (unitDefs mods mods.length m)) onames)) = true := by kdecide
theorem I0_self : (hideLocals F0).defs.all (fun q => !mentions? q.1 q.2.2) = true := by kdecide
theorem I0_later : laterUses? (hideLocals F0).defs = true := by kdecide
theorem I0_free : freeAll (fun y => ((hideLocals F0).vars ++ (hideLocals F0).consts).contains y || (!(((hideLocals F0).vars ++ (hideLocals F0).consts).map (instInner I0 (hideLocals F0))).contains y && bare? ((extFlat mods mods.length m) ++ (((units m).drop 0).take 7).flatMap (unitDefs mods mods.length m)) (cnames ++ onames) y)) [] (hideLocals F0).defs = true := by kdecide
theorem I0_untouched : untouched? I0 (hideLocals F0) ["@", "$self", "$any", "SelectSeq"] = true := by kdecide
theorem I0_clash : ((hideLocals F0).defs.all fun q => untouched? I0 (hideLocals F0) q.2.2.binders && untouched? I0 (hideLocals F0) q.2.1 && (allNames q.2.2).all fun z => !mentions? z q.2.2 || (((hideLocals F0).vars ++ (hideLocals F0).consts) ++ ((hideLocals F0).defs.map (·.1))).contains z || (((hideLocals F0).vars ++ (hideLocals F0).consts) ++ ((hideLocals F0).defs.map (·.1))).all fun y => instInner I0 (hideLocals F0) y != z) = true := by kdecide
theorem I0_inner : (instNames mods mods.length I0 N0 (hideLocals F0)).all bad.contains = true := by kdecide
theorem I0_args : (declared mods mods.length N0).all (fun c => avoids? bad (instEs I0 c)) = true := by kdecide
theorem I0_drop : dropOk? ((extFlat mods mods.length m) ++ (((units m).drop 0).take 7).flatMap (unitDefs mods mods.length m)) (earlier m I0) (instanceDefs I0 (hideLocals F0)) [] (instanceDefs I0 (hideLocals F0)) = true := by kdecide
theorem I0_unit : unitOk? mods mods.length (nestOk? mods mods.length) bad m ((extFlat mods mods.length m) ++ (((units m).drop 0).take 7).flatMap (unitDefs mods mods.length m)) cnames onames (.inr I0) = true :=
  unitOk?_inst (N := N0) (by rfl) F0_flat
    (instOk?_parts (by kdecide) I0_plain I0_twin I0_scoped I0_enabled I0_nodup I0_names I0_apart
      I0_kept I0_subs I0_self I0_later I0_free I0_untouched I0_clash) I0_inner I0_args I0_drop

theorem units_ok : unitsOk? mods mods.length (nestOk? mods mods.length) bad m cnames onames (extFlat mods mods.length m) (units m) = true := by
  rw [show units m = (((units m).drop 0).take 7) ++ .inr I0 :: (((units m).drop 8)) from by kernel_rfl]
  exact unitsOk?_split (by kdecide) I0_unit ((by kdecide))

theorem flat_ok : flatOk? mods mods.length m fm D cnames onames (.name "TRUE") = true :=
  flatOk?_parts bad_eq W_eq fm_defs (by kdecide) units_ok D_nodup D_later_0 (by kdecide) (by kdecide)

set_option maxHeartbeats 4000000 in
/-- The module as written means what its definitions do. -/
theorem sem_eq {U : Type} (M : Model U) (c : Consts U) (e : Expr) (he : ok e = true) :
    sem M c e = M.den (S M c) e := by
  rw [sem, M.modSem_flatOk (κ := κ M c) (D := D)
    (valScope_constsScope cnames onames c) hfl
    (flatOk?_avoids (e := .name "TRUE") flat_ok (by rw [bad_eq]; exact he)), Model.sem, scopeRec_flat D_later]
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

/-- T == [lo : Nat, hi : Nat] -/
theorem «lookup_T» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "T" = some (.exp (M.den (S M c) (.recordSet
  [("lo", .name "Nat"), ("hi", .name "Nat")]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 3) rfl)
    (by decide +kernel)

/-- TypeOK == s \in [P -> T] -/
theorem «lookup_TypeOK» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "TypeOK" = some (.exp (M.den (S M c) (.op
  "\\in"
  [.name "s",
   .op "->" [.name "P", .name "T"]]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 4) rfl)
    (by decide +kernel)

/-- Init == s = [p \in P |-> [lo |-> 0, hi |-> 0]] -/
theorem «lookup_Init» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Init" = some (.exp (M.den (S M c) (.op
  "="
  [.name "s",
   .bind
     (.fcn)
     "p"
     (.name "P")
     (.record
       [("lo", .int 0), ("hi", .int 0)])]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 5) rfl)
    (by decide +kernel)

/-- Set(p, b) == s[p]["lo"] <= b /\ s' = [s EXCEPT ![p]["lo"] = b] -/
theorem «lookup_Set» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Set" = some (.op fun as => M.den (M.bindParams ["p", "b"] as ++ S M c) (.op
  "/\\"
  [.op
     "<="
     [.op
        "app"
        [.op "app" [.name "s", .name "p"],
         .str "lo"],
      .name "b"],
   .op
     "="
     [.op "'" [.name "s"],
      .except
        (.name "s")
        [([.name "p", .str "lo"],
          .name "b")]]])) :=
  lookup_flat (D := D) (ps := ["p", "b"]) D_later D_nodup (List.mem_of_getElem? (i := 6) rfl)
    (by decide +kernel)

/-- Next == \E p \in P : \E b \in Nat : Set(p, b) -/
theorem «lookup_Next» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Next" = some (.exp (M.den (S M c) (.bind
  (.ex)
  "p"
  (.name "P")
  (.bind
    (.ex)
    "b"
    (.name "Nat")
    (.op "Set" [.name "p", .name "b"]))))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 7) rfl)
    (by decide +kernel)

/-- Spec == Init /\ [] [Next]_s -/
theorem «lookup_Spec» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Spec" = some (.exp (M.den (S M c) (.op
  "/\\"
  [.name "Init",
   .op
     "[]"
     [.op "[A]_" [.name "Next", .name "s"]]]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 8) rfl)
    (by decide +kernel)

/-- m == [p \in P |-> s[p]["lo"]] -/
theorem «lookup_m» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "m" = some (.exp (M.den (S M c) (.bind
  (.fcn)
  "p"
  (.name "P")
  (.op
    "app"
    [.op "app" [.name "s", .name "p"],
     .str "lo"])))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 9) rfl)
    (by decide +kernel)

/-- C!$m == m -/
theorem «lookup_C!$m» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C!$m" = some (.exp (M.den (S M c) (.name "m"))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 10) rfl)
    (by decide +kernel)

/-- C!$P == P -/
theorem «lookup_C!$P» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C!$P" = some (.exp (M.den (S M c) (.name "P"))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 11) rfl)
    (by decide +kernel)

/-- C!Init == ? -/
theorem «lookup_C!Init» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C!Init" = some (.exp (M.den (S M c) (.op
  "="
  [.name "C!$m",
   .bind
     (.fcn)
     "p"
     (.name "C!$P")
     (.int 0)]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 12) rfl)
    (by decide +kernel)

/-- C!Raise(p, b) == ? -/
theorem «lookup_C!Raise» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C!Raise" = some (.op fun as => M.den (M.bindParams ["p", "b"] as ++ S M c) (.op
  "/\\"
  [.op
     "<"
     [.op "app" [.name "C!$m", .name "p"],
      .name "b"],
   .op
     "="
     [.op "'" [.name "C!$m"],
      .except
        (.name "C!$m")
        [([.name "p"], .name "b")]]])) :=
  lookup_flat (D := D) (ps := ["p", "b"]) D_later D_nodup (List.mem_of_getElem? (i := 13) rfl)
    (by decide +kernel)

/-- C!Next == ? -/
theorem «lookup_C!Next» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C!Next" = some (.exp (M.den (S M c) (.bind
  (.ex)
  "p"
  (.name "C!$P")
  (.bind
    (.ex)
    "b"
    (.name "Nat")
    (.op "C!Raise" [.name "p", .name "b"]))))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 14) rfl)
    (by decide +kernel)

/-- C!Spec == ? -/
theorem «lookup_C!Spec» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C!Spec" = some (.exp (M.den (S M c) (.op
  "/\\"
  [.name "C!Init",
   .op
     "[]"
     [.op
        "[A]_"
        [.name "C!Next", .name "C!$m"]]]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 15) rfl)
    (by decide +kernel)

/-- Refines == Spec => C!Spec -/
theorem «lookup_Refines» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Refines" = some (.exp (M.den (S M c) (.op "=>" [.name "Spec", .name "C!Spec"]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 16) rfl)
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

theorem const_P {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "P" = some (.exp fun _ => c.val "P") :=
  constsScope_const (by decide +kernel) (by decide +kernel)

/-- Nat -/
theorem none_1 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Nat" = none := S_none M c _ (by decide +kernel)

/-- \in -/
theorem none_2 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "\\in" = none := S_none M c _ (by decide +kernel)

/-- s -/
theorem none_3 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "s" = none := S_none M c _ (by decide +kernel)

/-- -> -/
theorem none_4 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "->" = none := S_none M c _ (by decide +kernel)

/-- = -/
theorem none_5 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "=" = none := S_none M c _ (by decide +kernel)

/-- /\ -/
theorem none_6 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "/\\" = none := S_none M c _ (by decide +kernel)

/-- <= -/
theorem none_7 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "<=" = none := S_none M c _ (by decide +kernel)

/-- app -/
theorem none_8 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "app" = none := S_none M c _ (by decide +kernel)

/-- ' -/
theorem none_9 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "'" = none := S_none M c _ (by decide +kernel)

/-- [] -/
theorem none_10 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "[]" = none := S_none M c _ (by decide +kernel)

/-- [A]_ -/
theorem none_11 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "[A]_" = none := S_none M c _ (by decide +kernel)

/-- < -/
theorem none_12 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "<" = none := S_none M c _ (by decide +kernel)

/-- => -/
theorem none_13 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "=>" = none := S_none M c _ (by decide +kernel)

/-- UNCHANGED -/
theorem none_14 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "UNCHANGED" = none := S_none M c _ (by decide +kernel)

/-- <1>1. Init => C!Init -/
def claim_Refines_11 : Expr :=
  .op "=>" [.name "Init", .name "C!Init"]

/-- <1>2. Init => TypeOK -/
def claim_Refines_12 : Expr :=
  .op "=>" [.name "Init", .name "TypeOK"]

/-- <1>3. TypeOK /\ [Next]_s => TypeOK' -/
def claim_Refines_13 : Expr :=
  .op
  "=>"
  [.op
     "/\\"
     [.name "TypeOK",
      .op "[A]_" [.name "Next", .name "s"]],
   .op "'" [.name "TypeOK"]]

/-- <2>1. UNCHANGED s => UNCHANGED m -/
def claim_Refines_14_21 : Expr :=
  .op
  "=>"
  [.op "UNCHANGED" [.name "s"],
   .op "UNCHANGED" [.name "m"]]

/-- <3>. SUFFICES C!Raise(p, b) -/
def claim_Refines_14_22_3 : Expr :=
  .op
  "=>"
  [.bind
     (.all)
     "p"
     (.name "P")
     (.bind
       (.all)
       "b"
       (.name "Nat")
       (.op
         "=>"
         [.name "TypeOK",
          .op
            "=>"
            [.op "Set" [.name "p", .name "b"],
             .op
               "C!Raise"
               [.name "p", .name "b"]]])),
   .op
     "=>"
     [.op
        "/\\"
        [.name "TypeOK", .name "Next"],
      .name "C!Next"]]

/-- <3>1. m[p] < b -/
def claim_Refines_14_22_31 : Expr :=
  .bind
  (.all)
  "p"
  (.name "P")
  (.bind
    (.all)
    "b"
    (.name "Nat")
    (.op
      "=>"
      [.name "TypeOK",
       .op
         "=>"
         [.op "Set" [.name "p", .name "b"],
          .op
            "<"
            [.op "app" [.name "m", .name "p"],
             .name "b"]]]))

/-- <3>2. m' = [m EXCEPT ![p] = b] -/
def claim_Refines_14_22_32 : Expr :=
  .bind
  (.all)
  "p"
  (.name "P")
  (.bind
    (.all)
    "b"
    (.name "Nat")
    (.op
      "=>"
      [.name "TypeOK",
       .op
         "=>"
         [.op "Set" [.name "p", .name "b"],
          .op
            "="
            [.op "'" [.name "m"],
             .except
               (.name "m")
               [([.name "p"], .name "b")]]]]))

/-- <3>3 QED of <2>2. TypeOK /\ Next => C!Next -/
def claim_Refines_14_22_3_qed : Expr :=
  .bind
  (.all)
  "p"
  (.name "P")
  (.bind
    (.all)
    "b"
    (.name "Nat")
    (.op
      "=>"
      [.name "TypeOK",
       .op
         "=>"
         [.op "Set" [.name "p", .name "b"],
          .op
            "C!Raise"
            [.name "p", .name "b"]]]))

/-- QED of <2>2. TypeOK /\ Next => C!Next -/
def claim_Refines_14_22_qed : Expr :=
  .op
  "=>"
  [.op "/\\" [.name "TypeOK", .name "Next"],
   .name "C!Next"]

/-- <2>3 QED of <1>4. TypeOK /\ [Next]_s => [C!Next]_m -/
def claim_Refines_14_qed : Expr :=
  .op
  "=>"
  [.op
     "/\\"
     [.name "TypeOK",
      .op "[A]_" [.name "Next", .name "s"]],
   .op "[A]_" [.name "C!Next", .name "m"]]

/-- <1> QED of THEOREM Spec => C!Spec -/
def claim_Refines_qed : Expr :=
  .op "=>" [.name "Spec", .name "C!Spec"]

/-- Unfolds the claims, TLAPS's operators, and the definitions whose
`lookup_X` it is given: the others stay as they are, as `DEF` has it. -/
syntax (name := unfoldDefs) "unfold_defs" " [" Lean.Parser.Tactic.simpLemma,* "]" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| unfold_defs [$ls,*] $[$loc]?) => do
    -- the names as data: a quotation that lists them nests one level for each,
    -- past `maxRecDepth` for a long proof's
    let ds ← #[`Valid, `Model.den, `Model.denList, `Model.denArgs, `List.lookup, `List.map, `String.reduceBEq, `ite_true, `ite_false, `prim_other, `actOps, `free_var, `free_Nat, `free_Int, `free_BOOLEAN, `free_STRING, `prim_prime, `prim_unchanged, `prim_box, `prim_angle, `prim_enabled, `prime_step, `Model.bindParams, `List.zip, `List.zipWith_cons_cons, `List.zipWith_nil_left, `List.zipWith_nil_right, `List.length_cons, `List.length_nil, `List.replicate_zero, `List.cons_append, `List.nil_append, `List.append_nil, `List.map_cons, `List.map_nil, `Nat.reduceAdd, `Nat.reduceSub, `Model.Arg.toExp, `Model.denUpdates, `List.foldl_cons, `List.foldl_nil, `claim_Refines_11, `claim_Refines_12, `claim_Refines_13, `claim_Refines_14_21, `claim_Refines_14_22_3, `claim_Refines_14_22_31, `claim_Refines_14_22_32, `claim_Refines_14_22_3_qed, `claim_Refines_14_22_qed, `claim_Refines_14_qed, `claim_Refines_qed, `const_P, `none_1, `none_2, `none_3, `none_4, `none_5, `none_6, `none_7, `none_8, `none_9, `none_10, `none_11, `none_12, `none_13, `none_14, `tla_enum, `tla_tuple, `tla_product, `tla_if, `tla_not, `tla_conj, `tla_disj, `tla_imp, `tla_iff, `tla_eq, `tla_neq, `tla_mem, `tla_notin, `tla_subseteq, `tla_subset, `tla_supseteq, `tla_supset, `tla_cup, `tla_cap, `tla_setminus, `tla_SUBSET, `tla_UNION, `tla_DOMAIN, `tla_app, `tla_funcSet, `tla_oneArg, `tla_extend, `tla_Seq, `tla_Len, `tla_add, `tla_sub, `tla_mul, `tla_div, `tla_mod, `tla_neg, `tla_le, `tla_ge, `tla_lt, `tla_gt, `tla_intvl].mapM fun n =>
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
theorem Refines_11 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Refines_11 { cur := s, nxt := t }) := by
  first | tla_bounded 2000000 (tla [«lookup_Init», «lookup_m», «lookup_C!$m», «lookup_C!$P», «lookup_C!Init»]) | sorry

set_option maxHeartbeats 9000000 in
theorem Refines_12 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Refines_12 { cur := s, nxt := t }) := by
  first | tla_bounded 2000000 (tla [«lookup_T», «lookup_TypeOK», «lookup_Init», «lookup_m», «lookup_C!$m», «lookup_C!$P»]) | sorry

set_option maxHeartbeats 9000000 in
theorem Refines_13 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Refines_13 { cur := s, nxt := t }) := by
  first | tla_bounded 2000000 (tla [«lookup_T», «lookup_TypeOK», «lookup_Set», «lookup_Next», «lookup_m», «lookup_C!$m», «lookup_C!$P»]) | sorry

set_option maxHeartbeats 9000000 in
theorem Refines_14_21 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Refines_14_21 { cur := s, nxt := t }) := by
  first | tla_bounded 2000000 (tla [«lookup_m», «lookup_C!$m», «lookup_C!$P»]) | sorry

set_option maxHeartbeats 9000000 in
theorem Refines_14_22_3 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Refines_14_22_3 { cur := s, nxt := t }) := by
  first | tla_bounded 2000000 (tla [«lookup_Next», «lookup_m», «lookup_C!$m», «lookup_C!$P», «lookup_C!Next»]) | sorry

set_option maxHeartbeats 9000000 in
theorem Refines_14_22_31 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Refines_14_22_31 { cur := s, nxt := t }) := by
  first | tla_bounded 2000000 (tla [«lookup_Set», «lookup_m», «lookup_C!$m», «lookup_C!$P»]) | sorry

set_option maxHeartbeats 9000000 in
theorem Refines_14_22_32 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Refines_14_22_32 { cur := s, nxt := t }) := by
  first | tla_bounded 2000000 (tla [«lookup_T», «lookup_TypeOK», «lookup_Set», «lookup_m», «lookup_C!$m», «lookup_C!$P»]) | sorry

set_option maxHeartbeats 9000000 in
theorem Refines_14_22_3_qed {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_Refines_14_22_31 : ∀ s t, M.holds (M.den (S M c) claim_Refines_14_22_31 { cur := s, nxt := t }))
    (h_Refines_14_22_32 : ∀ s t, M.holds (M.den (S M c) claim_Refines_14_22_32 { cur := s, nxt := t })) :
    ∀ s t, M.holds (M.den (S M c) claim_Refines_14_22_3_qed { cur := s, nxt := t }) := by
  first | tla_bounded 2000000 (tla [«lookup_m», «lookup_C!$m», «lookup_C!$P», «lookup_C!Raise»]) | (intro s t; have := h_Refines_14_22_31 s t; have := h_Refines_14_22_32 s t; tla_bounded 2000000 (tla [«lookup_m», «lookup_C!$m», «lookup_C!$P», «lookup_C!Raise»])) | sorry

theorem Refines_14_22_qed {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_Refines_14_22_3 : ∀ s t, M.holds (M.den (S M c) claim_Refines_14_22_3 { cur := s, nxt := t }))
    (h_Refines_14_22_3_qed : ∀ s t, M.holds (M.den (S M c) claim_Refines_14_22_3_qed { cur := s, nxt := t })) :
    ∀ s t, M.holds (M.den (S M c) claim_Refines_14_22_qed { cur := s, nxt := t }) :=
  mp M c [] (.bind
  (.all)
  "p"
  (.name "P")
  (.bind
    (.all)
    "b"
    (.name "Nat")
    (.op
      "=>"
      [.name "TypeOK",
       .op
         "=>"
         [.op "Set" [.name "p", .name "b"],
          .op
            "C!Raise"
            [.name "p", .name "b"]]]))) (.op
  "=>"
  [.op "/\\" [.name "TypeOK", .name "Next"],
   .name "C!Next"]) (by decide +kernel) h_Refines_14_22_3 h_Refines_14_22_3_qed

set_option maxHeartbeats 9000000 in
theorem Refines_14_qed {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_Refines_14_21 : ∀ s t, M.holds (M.den (S M c) claim_Refines_14_21 { cur := s, nxt := t }))
    (h_Refines_14_22_qed : ∀ s t, M.holds (M.den (S M c) claim_Refines_14_22_qed { cur := s, nxt := t })) :
    ∀ s t, M.holds (M.den (S M c) claim_Refines_14_qed { cur := s, nxt := t }) := by
  first | tla_bounded 2000000 (tla [«lookup_m», «lookup_C!$m», «lookup_C!$P»]) | (intro s t; have := h_Refines_14_21 s t; have := h_Refines_14_22_qed s t; tla_bounded 2000000 (tla [«lookup_m», «lookup_C!$m», «lookup_C!$P»])) | sorry

theorem Refines_qed {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_Refines_11 : ∀ s t, M.holds (M.den (S M c) claim_Refines_11 { cur := s, nxt := t }))
    (h_Refines_12 : ∀ s t, M.holds (M.den (S M c) claim_Refines_12 { cur := s, nxt := t }))
    (h_Refines_13 : ∀ s t, M.holds (M.den (S M c) claim_Refines_13 { cur := s, nxt := t }))
    (h_Refines_14_qed : ∀ s t, M.holds (M.den (S M c) claim_Refines_14_qed { cur := s, nxt := t })) :
    ∀ b, M.holds (M.den (S M c) (.name "Init") (stepAt b 0)) →
      (∀ k, M.holds (M.den (S M c) (.op "[A]_" [.name "Next", .name "s"]) (stepAt b k))) →
      M.holds (M.den (S M c) (.name "C!Init") (stepAt b 0)) ∧
        ∀ k, M.holds (M.den (S M c) (.op "[A]_" [.name "C!Next", .name "m"]) (stepAt b k)) :=
  refine M c (.name "TypeOK") (by decide +kernel) h_Refines_11 h_Refines_12 h_Refines_13 h_Refines_14_qed

/-- Refines, of its steps, in the module's definitions. -/
theorem Refines_steps {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ b, M.holds (M.den (S M c) (.name "Init") (stepAt b 0)) →
      (∀ k, M.holds (M.den (S M c) (.op "[A]_" [.name "Next", .name "s"]) (stepAt b k))) →
      M.holds (M.den (S M c) (.name "C!Init") (stepAt b 0)) ∧
        ∀ k, M.holds (M.den (S M c) (.op "[A]_" [.name "C!Next", .name "m"]) (stepAt b k)) :=
  (Refines_qed M c h hA (Refines_11 M c h hA) (Refines_12 M c h hA) (Refines_13 M c h hA) (Refines_14_qed M c h hA (Refines_14_21 M c h hA) (Refines_14_22_qed M c h hA (Refines_14_22_3 M c h hA) (Refines_14_22_3_qed M c h hA (Refines_14_22_31 M c h hA) (Refines_14_22_32 M c h hA)))))

/-- Refines, in the module as written. -/
theorem Refines_holds {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ b, (Ltl.atom (sem M c (.name "Init")) true).Sat (stepI M) b →
      (ltlBox (sem M c (.op "[A]_" [.name "Next", .name "s"]))).Sat (stepI M) b →
      (Ltl.and (.atom (sem M c (.name "C!Init")) true) (ltlBox (sem M c (.op "[A]_" [.name "C!Next", .name "m"])))).Sat (stepI M) b := by
  rw [sem_eq M c (.name "Init") (by decide +kernel), sem_eq M c (.op "[A]_" [.name "Next", .name "s"]) (by decide +kernel), sem_eq M c (.name "C!Init") (by decide +kernel), sem_eq M c (.op "[A]_" [.name "C!Next", .name "m"]) (by decide +kernel)]
  simpa only [atom_sat, box_sat, wf_sat, sf_sat, leadsTo_sat, and_sat] using Refines_steps M c h hA

/-- The checker's context of the module's definitions, its constants
given `Γ`'s values, evaluating `n` deep, `states` and `enabled` what it has
found. -/
def toLtlWorld (Γ : List (_root_.String × Val)) (n : _root_.Nat) (states : Option (List State))
    (enabled : Option (State → Env → Expr → Manyanlib.Ref.M Bool)) : Ctx :=
  tie Oracle.exec { modWorld Γ D ["s"] with states, enabled } n

theorem toLtlWorld_w (Γ n states enabled) :
    (toLtlWorld Γ n states enabled).w = { modWorld Γ D ["s"] with states, enabled } := by
  cases n <;> rfl

/-- Its temporal definitions. -/
def temporals : List _root_.String := ["Spec", "C!Spec", "Refines"]

theorem calm_world (Γ n states enabled) : CalmWorld (toLtlWorld Γ n states enabled) temporals :=
  calmWorld_of (D := D) (vars := ["s"]) (by rw [toLtlWorld_w]) (by decide +kernel)

/-- The scope `atomIn` reads an expression in, of this module, is `S`. -/
theorem sem_D {U : Type} (M : Model U) (c : Consts U) (e : Expr) : M.sem (κ M c) D e = M.den (S M c) e := by
  rw [Model.sem, scopeRec_flat D_later]
  rfl

set_option maxRecDepth 8192 in
/-- Refines, of the formula `toLtl` writes of it in a context of the module's
definitions, its constants of any values `v`: each behavior satisfies it,
its atoms read as the checker's `atomIn` has them, the constants the same
values' (`constScope`, as `specSys`'s). -/
theorem Refines_spec {U : Type} (M : Model U) (h : M.Axioms) (ι : _root_.String → U)
    (v0 : Val) (n : _root_.Nat) (states : Option (List State))
    (enabled : Option (State → Env → Expr → Manyanlib.Ref.M Bool)) :
    ∃ f, toLtl (toLtlWorld [("P", v0)] n states enabled) [] true (.op "=>" [.name "Spec", .name "C!Spec"]) 0 = .ok f ∧
      ∀ b : _root_.Nat → _root_.String → U, f.Sat (fun a => stepI M (M.atomIn ι (M.constScope ι [("P", v0)]) D a.2 a.1)) b := by
  let c : Consts U := ⟨cOf M ι [("P", v0)], fun _ _ => M.default⟩
  have hκ : M.constScope ι [("P", v0)] = κ M c := by rw [constScope_eq (by simp)]; rfl
  rw [hκ]
  have calm_world := calm_world [("P", v0)] n states enabled
  have hd : (toLtlWorld [("P", v0)] n states enabled).w.defs = (modWorld [("P", v0)] D ["s"]).defs := by rw [toLtlWorld_w]
  have lk : ∀ x v, (modWorld [("P", v0)] D ["s"]).defs.lookup x = some v → (toLtlWorld [("P", v0)] n states enabled).lookup [] x = some v :=
    fun x v h => by simp [Ctx.lookup, hd, h]
  have lk_none : ∀ x, (modWorld [("P", v0)] D ["s"]).defs.lookup x = none → (toLtlWorld [("P", v0)] n states enabled).lookup [] x = none :=
    fun x h => by simp [Ctx.lookup, hd, h]
  have nf : ∀ ρ e, (toLtlWorld [("P", v0)] 0 none none).constLevel 100 ρ e = false → constBool (toLtlWorld [("P", v0)] n states enabled) ρ e = none :=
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
     [.op "[A]_" [.name "Next", .name "s"]]]) (by decide +kernel) (by decide) (.inl (lk _ _ rfl)) (.right (by decide) (by decide +kernel) (.op (n := 0) (by decide))))) (by decide)) (writes_name (temporal_hot calm_world (.name (d := .op
  "/\\"
  [.name "Init",
   .op
     "[]"
     [.op "[A]_" [.name "Next", .name "s"]]]) (by decide +kernel) (by decide) (.inl (lk _ _ rfl)) (.right (by decide) (by decide +kernel) (.op (n := 0) (by decide)))) (by decide)) (.inl (lk _ _ rfl)) (writes_and (temporal_hot calm_world (.right (by decide) (by decide +kernel) (.op (n := 0) (by decide))) (by decide)) (writes_atom (temporal_calm calm_world (by decide +kernel) 64) (reads_of_atom (nf _ _ (by with_unfolding_all rfl)) (hr _ (fun _ h => by simp at h)))) (writes_box (temporal_calm calm_world (by decide +kernel) 64) (reads_of_atom (nf _ _ (by with_unfolding_all rfl)) (hr _ (fun _ h => by simp at h)))))) (writes_name (temporal_hot calm_world (.name (d := .op
  "/\\"
  [.name "C!Init",
   .op
     "[]"
     [.op
        "[A]_"
        [.name "C!Next", .name "C!$m"]]]) (by decide +kernel) (by decide) (.inl (lk _ _ rfl)) (.right (by decide) (by decide +kernel) (.op (n := 0) (by decide)))) (by decide)) (.inl (lk _ _ rfl)) (writes_and (temporal_hot calm_world (.right (by decide) (by decide +kernel) (.op (n := 0) (by decide))) (by decide)) (writes_atom (temporal_calm calm_world (by decide +kernel) 64) (reads_of_atom (nf _ _ (by with_unfolding_all rfl)) (hr _ (fun _ h => by simp at h)))) (writes_box (temporal_calm calm_world (by decide +kernel) 64) (reads_of_atom (nf _ _ (by with_unfolding_all rfl)) ((hr _ (fun _ h => by simp at h)).trans (by first | (unfold_defs [«lookup_m», «lookup_C!$m», «lookup_C!$P»]; done) | sorry)))))))
    (by decide) (fun b ⟨H0, Hb⟩ => ⟨atom_sat.2 (Refines_steps M c h hA b (atom_sat.1 H0) (box_sat.1 Hb)).1, box_sat.2 (Refines_steps M c h hA b (atom_sat.1 H0) (box_sat.1 Hb)).2⟩)

end InstRecordBad
