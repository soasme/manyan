import Manyanlib.Ref.Spec.Decide
import Manyanlib.Ref.Spec.Temporal

/-!
# What ref finds of a temporal formula, as `tden` means it

`toLtl` writes a temporal formula in negation normal form, its parts that
are not temporal atoms. Where the checker `bridgeOk?` finds the formula
of the shape this file covers, the formula `toLtl` writes holds of a
behavior of a model, its atoms read as `atomIn` reads them, just where
`tden` says the formula does (`toLtl_tden`). `worldOk?` finds the kinds of
a module's definitions; where it holds, `tscopeOf` gives them those
(`tscopeOf_wscope`), so the formula of a module's formula holds where
`tsem` says (`toLtl_tsem`, of `tsemOk?`), and what `ref model` reports of
a property is so of `tsem` (`model_property_holds_tsem`,
`model_property_violated_tsem`).

`tem` decides which parts `tden` reads as atoms, by the temporal scope;
`temW?` and `quiet?` are what ref can see of it: a part `temW?` finds
temporal is (`temW_sound`), and one `quiet?` finds quiet is not
(`quiet_sound`).
-/
namespace Manyanlib.Ref.Spec
open Manyanlib.Ref
open Model (Mentions)
universe u

/-- `x` names a temporal formula in `τ`, as `tem` reads a name. -/
def tflag {U : Type u} (τ : TScope U) (x : _root_.String) : Bool :=
  match τ.lookup x with
  | some (some (true, _)) => true
  | _ => false

theorem tflag_cons_ne {U : Type u} {τ : TScope U} {x y : _root_.String} {t : Option (TEntry U)} (h : y ≠ x) :
    tflag ((x, t) :: τ) y = tflag τ y := by
  simp [tflag, List.lookup, beq_false_of_ne h]

theorem tflag_none {U : Type u} {τ : TScope U} {x y : _root_.String} (h : tflag ((x, none) :: τ) y = true) :
    tflag τ y = true := by
  by_cases e : y = x
  · subst e; simp [tflag, List.lookup] at h
  · rwa [tflag_cons_ne e] at h

theorem tflag_params {U : Type u} {τ : TScope U} {y : _root_.String} :
    ∀ {ps : List _root_.String}, y ∉ ps → tflag (ps.map ((·, (none : Option (TEntry U)))) ++ τ) y = tflag τ y
  | [], _ => rfl
  | p :: ps, h => by
    simp only [List.mem_cons, not_or] at h
    rw [List.map_cons, List.cons_append, tflag_cons_ne h.1, tflag_params h.2]

theorem tflag_params_none {U : Type u} {τ : TScope U} {y : _root_.String} :
    ∀ {ps : List _root_.String}, tflag (ps.map ((·, (none : Option (TEntry U)))) ++ τ) y = true → tflag τ y = true
  | [], h => h
  | _ :: _, h => tflag_params_none (tflag_none h)

/-! ## What ref sees of `tem` -/

mutual
/-- `e` is temporal whatever the scope, where each name `T` gives that `e`
mentions is temporal there. -/
def temW? (T : _root_.String → Bool) : Expr → Bool
  | .name x => T x
  | .op o args => temporalOps.contains o || T o || temWList T args
  | .bind _ x s body => temW? T s || temW? (fun y => y != x && T y) body
  | .letIn x ps d body => temW? (fun y => !ps.contains y && T y) d || temW? (fun y => y != x && T y) body
  | .lambda ps body => temW? (fun y => !ps.contains y && T y) body
  | .case arms o => temWArms T arms || (match o with
    | some e => temW? T e
    | none => false)
  | _ => false
  termination_by structural e => e

def temWList (T : _root_.String → Bool) : List Expr → Bool
  | [] => false
  | e :: es => temW? T e || temWList T es
  termination_by structural l => l

def temWArms (T : _root_.String → Bool) : List (Expr × Expr) → Bool
  | [] => false
  | (p, e) :: as => temW? T p || temW? T e || temWArms T as
  termination_by structural l => l
end

mutual
/-- `e` applies no temporal operator and names none of `Mb`, those names
that may be temporal. -/
def quiet? (Mb : _root_.String → Bool) : Expr → Bool
  | .name x => !Mb x
  | .op o args => !temporalOps.contains o && !Mb o && quietList Mb args
  | .bind _ _ s body => quiet? Mb s && quiet? Mb body
  | .letIn _ _ d body => quiet? Mb d && quiet? Mb body
  | .lambda _ body => quiet? Mb body
  | .case arms o => quietArms Mb arms && (match o with
    | some e => quiet? Mb e
    | none => true)
  | _ => true
  termination_by structural e => e

def quietList (Mb : _root_.String → Bool) : List Expr → Bool
  | [] => true
  | e :: es => quiet? Mb e && quietList Mb es
  termination_by structural l => l

def quietArms (Mb : _root_.String → Bool) : List (Expr × Expr) → Bool
  | [] => true
  | (p, e) :: as => quiet? Mb p && quiet? Mb e && quietArms Mb as
  termination_by structural l => l
end

mutual
theorem temW_sound {U : Type u} {T : _root_.String → Bool} : ∀ {τ : TScope U} {e : Expr},
    (∀ y, T y = true → Mentions y e → tflag τ y = true) → temW? T e = true → tem τ e = true
  | τ, .name x, hT, h => by
    rw [temW?] at h; have := hT x h .name; unfold tflag at this; unfold tem; split <;> simp_all
  | τ, .op o args, hT, h => by
    rw [temW?] at h; unfold tem
    simp only [Bool.or_eq_true] at h ⊢
    rcases h with (h | h) | h
    · exact .inl (.inl h)
    · have := hT o h .op; unfold tflag at this; refine .inl (.inr ?_); split <;> simp_all
    · exact .inr (temWList_sound (fun y hy a ha hm => hT y hy (.arg ha hm)) h)
  | τ, .bind _ x s body, hT, h => by
    rw [temW?] at h; unfold tem
    simp only [Bool.or_eq_true] at h ⊢
    rcases h with h | h
    · exact .inl (temW_sound (fun y hy hm => hT y hy (.bindSet hm)) h)
    · refine .inr (temW_sound (fun y hy hm => ?_) h)
      simp only [Bool.and_eq_true, bne_iff_ne] at hy
      rw [tflag_cons_ne hy.1]; exact hT y hy.2 (.bindBody hy.1 hm)
  | τ, .letIn x ps d body, hT, h => by
    rw [temW?] at h; unfold tem
    simp only [Bool.or_eq_true] at h ⊢
    rcases h with h | h
    · refine .inl (temW_sound (fun y hy hm => ?_) h)
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hy
      rw [tflag_params (by simpa using hy.1)]; exact hT y hy.2 (.letDef hm)
    · refine .inr (temW_sound (fun y hy hm => ?_) h)
      simp only [Bool.and_eq_true, bne_iff_ne] at hy
      rw [tflag_cons_ne hy.1]; exact hT y hy.2 (.letBody hy.1 hm)
  | τ, .lambda ps body, hT, h => by
    rw [temW?] at h; unfold tem
    refine temW_sound (fun y hy hm => ?_) h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hy
    rw [tflag_params (by simpa using hy.1)]; exact hT y hy.2 (.lamBody hm)
  | τ, .case arms none, hT, h => by
    simp only [temW?, Bool.or_false] at h; simp only [tem, Bool.or_false]
    exact temWArms_sound (fun y hy a ha hm => hT y hy (by
      rcases hm with hm | hm
      · exact .guard ha hm
      · exact .arm ha hm)) h
  | τ, .case arms (some e), hT, h => by
    simp only [temW?, Bool.or_eq_true] at h; simp only [tem, Bool.or_eq_true]
    rcases h with h | h
    · exact .inl (temWArms_sound (fun y hy a ha hm => hT y hy (by
        rcases hm with hm | hm
        · exact .guard ha hm
        · exact .arm ha hm)) h)
    · exact .inr (temW_sound (fun y hy hm => hT y hy (.other hm)) h)
  | _, .bool _, _, h | _, .int _, _, h | _, .str _, _, h | _, .record _, _, h | _, .recordSet _, _, h
  | _, .except _ _, _, h => by simp [temW?] at h
  termination_by structural _ e => e

theorem temWList_sound {U : Type u} {T : _root_.String → Bool} : ∀ {τ : TScope U} {l : List Expr},
    (∀ y, T y = true → ∀ a ∈ l, Mentions y a → tflag τ y = true) → temWList T l = true → temList τ l = true
  | _, [], _, h => by rw [temWList] at h; cases h
  | τ, e :: es, hT, h => by
    rw [temWList] at h; unfold temList
    simp only [Bool.or_eq_true] at h ⊢
    rcases h with h | h
    · exact .inl (temW_sound (fun y hy hm => hT y hy e (.head _) hm) h)
    · exact .inr (temWList_sound (fun y hy a ha hm => hT y hy a (.tail _ ha) hm) h)
  termination_by structural _ l => l

theorem temWArms_sound {U : Type u} {T : _root_.String → Bool} : ∀ {τ : TScope U} {l : List (Expr × Expr)},
    (∀ y, T y = true → ∀ a ∈ l, Mentions y a.1 ∨ Mentions y a.2 → tflag τ y = true) → temWArms T l = true →
      temArms τ l = true
  | _, [], _, h => by rw [temWArms] at h; cases h
  | τ, (p, e) :: as, hT, h => by
    rw [temWArms] at h; unfold temArms
    simp only [Bool.or_eq_true] at h ⊢
    rcases h with (h | h) | h
    · exact .inl (.inl (temW_sound (fun y hy hm => hT y hy _ (.head _) (.inl hm)) h))
    · exact .inl (.inr (temW_sound (fun y hy hm => hT y hy _ (.head _) (.inr hm)) h))
    · exact .inr (temWArms_sound (fun y hy a ha hm => hT y hy a (.tail _ ha) hm) h)
  termination_by structural _ l => l
end

mutual
theorem quiet_sound {U : Type u} {Mb : _root_.String → Bool} : ∀ {τ : TScope U} {e : Expr},
    (∀ y, tflag τ y = true → Mb y = true) → quiet? Mb e = true → tem τ e = false
  | τ, .name x, hM, h => by
    rw [quiet?] at h; unfold tem
    have : tflag τ x = false := by
      cases e : tflag τ x
      · rfl
      · simp [hM x e] at h
    unfold tflag at this; split <;> simp_all
  | τ, .op o args, hM, h => by
    rw [quiet?] at h; unfold tem
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    have : tflag τ o = false := by
      cases e : tflag τ o
      · rfl
      · simp [hM o e] at h
    unfold tflag at this
    rw [h.1.1, quietList_sound hM h.2]
    split <;> simp_all
  | τ, .bind _ x s body, hM, h => by
    rw [quiet?] at h; unfold tem
    simp only [Bool.and_eq_true] at h
    rw [quiet_sound hM h.1, quiet_sound (fun y hy => hM y (tflag_none hy)) h.2]; rfl
  | τ, .letIn x ps d body, hM, h => by
    rw [quiet?] at h; unfold tem
    simp only [Bool.and_eq_true] at h
    rw [quiet_sound (fun y hy => hM y (tflag_params_none hy)) h.1,
      quiet_sound (fun y hy => hM y (tflag_none hy)) h.2]; rfl
  | τ, .lambda ps body, hM, h => by
    rw [quiet?] at h; unfold tem
    exact quiet_sound (fun y hy => hM y (tflag_params_none hy)) h
  | τ, .case arms none, hM, h => by
    simp only [quiet?, Bool.and_true] at h; simp only [tem, Bool.or_false]
    exact quietArms_sound hM h
  | τ, .case arms (some e), hM, h => by
    simp only [quiet?, Bool.and_eq_true] at h; simp only [tem]
    rw [quietArms_sound hM h.1, quiet_sound hM h.2]; rfl
  | _, .bool _, _, _ | _, .int _, _, _ | _, .str _, _, _ | _, .record _, _, _ | _, .recordSet _, _, _
  | _, .except _ _, _, _ => by simp [tem]
  termination_by structural _ e => e

theorem quietList_sound {U : Type u} {Mb : _root_.String → Bool} : ∀ {τ : TScope U} {l : List Expr},
    (∀ y, tflag τ y = true → Mb y = true) → quietList Mb l = true → temList τ l = false
  | _, [], _, _ => by unfold temList; rfl
  | τ, e :: es, hM, h => by
    rw [quietList] at h; unfold temList
    simp only [Bool.and_eq_true] at h
    rw [quiet_sound hM h.1, quietList_sound hM h.2]; rfl
  termination_by structural _ l => l

theorem quietArms_sound {U : Type u} {Mb : _root_.String → Bool} : ∀ {τ : TScope U} {l : List (Expr × Expr)},
    (∀ y, tflag τ y = true → Mb y = true) → quietArms Mb l = true → temArms τ l = false
  | _, [], _, _ => by unfold temArms; rfl
  | τ, (p, e) :: as, hM, h => by
    rw [quietArms] at h; unfold temArms
    simp only [Bool.and_eq_true] at h
    rw [quiet_sound hM h.1.1, quiet_sound hM h.1.2, quietArms_sound hM h.2]; rfl
  termination_by structural _ l => l
end

namespace Model

section
variable {U : Type u} (M : Model U)

/-! ## `tden` of a part that is not temporal, and of a list -/

/-- A part `tem` finds not temporal is its atom. -/
theorem tden_quiet {ρ : Scope U} {τ : TScope U} {e : Expr} (h : tem τ e = false) (b : Behavior U) :
    M.tden ρ τ e b ↔ M.atom ρ e b := by
  cases e with
  | name x =>
    unfold tem at h; unfold tden
    split
    · next t ht => rw [ht] at h; cases h
    · rfl
  | op o args => unfold tden; rw [h]; rfl
  | bind k x s body =>
    cases k <;> (unfold tden; rw [h]; rfl)
  | letIn x ps d body => unfold tden; rw [h]; rfl
  | case arms o => unfold tden; rw [h]; rfl
  | _ => unfold tden; rw [h]; rfl

/-- An atom other than `ENABLED` of an action an instance marks is what
`den` says of the first step. -/
theorem atom_plain {ρ : Scope U} {e : Expr} (h : ∀ y, e = .op "ENABLED" [y] → enabledMarks y = none)
    (b : Behavior U) : M.atom ρ e b ↔ M.holds (M.den ρ e ⟨b 0, b 1, false⟩) := by
  unfold atom
  split
  · next y => rw [h y rfl]
  · rfl

theorem tdenList_eq {ρ : Scope U} {τ : TScope U} :
    ∀ (l : List Expr) (k : List (TProp U) → Prop), M.tdenList ρ τ l k ↔ k (l.map (M.tden ρ τ))
  | [], k => by unfold tdenList; rfl
  | e :: es, k => by unfold tdenList; rw [tdenList_eq es]; rfl

theorem tdenArgs_eq {ρ : Scope U} {τ : TScope U} :
    ∀ (l : List Expr) (k : List (TArg U) → Prop), M.tdenArgs ρ τ l k ↔
      k (l.map fun e => M.targ ρ τ e (M.tden ρ τ e) (fun ρ τ => M.tdenLam ρ τ e))
  | [], k => by unfold tdenArgs; rfl
  | e :: es, k => by unfold tdenArgs; rw [tdenArgs_eq es]; rfl

theorem tdenArms_eq {ρ : Scope U} {τ : TScope U} (b : Behavior U) :
    ∀ (l : List (Expr × Expr)) (k : List (Prop × Prop) → Prop), M.tdenArms ρ τ l b k ↔
      k (l.map fun q => (M.atom ρ q.1 b, M.tden ρ τ q.2 b))
  | [], k => by unfold tdenArms; rfl
  | (p, e) :: as, k => by unfold tdenArms; rw [tdenArms_eq b as]; rfl

theorem tdenOther_eq {ρ : Scope U} {τ : TScope U} (b : Behavior U) :
    ∀ (o : Option Expr) (k : Option Prop → Prop), M.tdenOther ρ τ o b k ↔ k (o.map fun e => M.tden ρ τ e b)
  | none, k => by unfold tdenOther; rfl
  | some e, k => by unfold tdenOther; rfl

/-- A connective, temporal: what `tprim` says of its arguments' meanings. -/
theorem tden_prim {ρ : Scope U} {τ : TScope U} {o : _root_.String} {args : List Expr}
    (ht : tem τ (.op o args) = true) (hl : τ.lookup o = none) (b : Behavior U) :
    M.tden ρ τ (.op o args) b ↔ M.tprim ρ o args (args.map (M.tden ρ τ)) b := by
  rw [tden]; simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hl]
  exact M.tdenList_eq args _

/-- An operator of the scope, the formula temporal: its entry's meaning,
of the arguments. -/
theorem tden_entry {ρ : Scope U} {τ : TScope U} {o : _root_.String} {args : List Expr} {k : Bool} {t : TFn U}
    (ht : tem τ (.op o args) = true) (hl : τ.lookup o = some (some (k, t))) (b : Behavior U) :
    M.tden ρ τ (.op o args) b ↔
      t (M.denArgs ρ args) (args.map fun e => M.targ ρ τ e (M.tden ρ τ e) (fun ρ τ => M.tdenLam ρ τ e)) b := by
  rw [tden]; simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hl]
  exact M.tdenArgs_eq args _

/-- An operator's entry, applied: its body, read where the arguments put it. -/
theorem entry_apply {ρ : Scope U} {τ : TScope U} {ps : List _root_.String} {d : Expr} (hps : ps ≠ [])
    (as : List (Arg U)) (ts : List (TArg U)) (b : Behavior U) :
    ∃ k t, M.entry ρ τ ps d (fun ρ τ => M.tden ρ τ d) = some (k, t) ∧
      (t as ts b ↔ M.tden (M.bindParams ps as ++ ρ) (bindTemporal ps ts ++ τ) d b) := by
  cases ps with
  | nil => exact absurd rfl hps
  | cons p ps =>
    refine ⟨_, _, rfl, ?_⟩
    dsimp only
    cases ht : tem (bindTemporal (p :: ps) ts ++ τ) d
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact (M.tden_quiet ht b).symm
    · simp only [↓reduceIte]

end

/-! ## The checker -/

section
variable (c : Ctx) (θ : Kinds) (O Rs : List _root_.String) (T Mb : _root_.String → Bool)

/-- `ENABLED` of an action an instance marks names its twin's variables'
values in the module's scope: none of them bound in `ρ`. -/
def marksOk? (ρ : Env) : Expr → Bool
  | .op "ENABLED" [y] => match enabledMarks y with
    | some (xs, _) => xs.all fun p => (ρ.lookup p.2).isNone
    | none => true
  | _ => true

/-- No `ENABLED` at the top. -/
def enabledFree : Expr → Bool
  | .op "ENABLED" _ => false
  | _ => true

/-- A part not temporal is of the fragment where `toLtl` folds it to a
constant, else an atom. -/
def leafOk? (ρ : Env) (e : Expr) : Bool :=
  match constBool c ρ e with
  | some _ => core? θ O Rs e && enabledFree e
  | none => marksOk? ρ e

/-- `v`, ref's value of `a` with `ρ`, is the value of `a` where the state
is primed too: so of every moment. -/
def foldOk? (ρ : Env) (a : Expr) : Def → Bool
  | .val v => core? θ O Rs a && match c.ev (.mk [] none true) ρ a with
    | .ok v' => match c.eq v v' with
      | .ok true => true
      | _ => false
    | _ => false
  | _ => false

/-- A quantifier's bound that is a set, not `$any`. -/
def bounded : Expr → Bool
  | .name "$any" => false
  | _ => true

/-- An argument `toLtl` folds: not an operator. -/
def argOk? (ρ : Env) : Expr → Bool
  | .lambda .. => false
  | .name g => (ρ.lookup g).isSome
  | _ => true

/-- Whether `bridgeOk?` covers `e` (`~e`, if not `pos`), as `toLtl` writes
it: each part `toLtl` makes an atom or a constant quiet (`quiet?`) and of
the fragment where it is a constant; each it reads as temporal temporal
whatever the scope (`temW?`), its names of `T`; each name it expands a
definition of the module, of `T`, its arguments values ref has whole,
the same at every moment; a `CASE` whose guards are constants, or some are not and each arm is covered, a `LET` of
a constant without parameters, and `\A`, `\E` over a set ref has whole,
the same at every moment, each bound value of the fragment. -/
def bridgeOk? (ρ : Env) (pos : Bool) (e : Expr) (depth : _root_.Nat := 0) : Bool :=
  if !temporal c ρ 64 e then quiet? Mb e && leafOk? c θ O Rs ρ e else
  if _h : depth > 1000 then false else
  temW? (fun y => T y && (ρ.lookup y).isNone) e && (match e with
    | .op o _ => (ρ.lookup o).isNone
    | _ => true) && match e with
  | .op "~" [a] => bridgeOk? ρ (!pos) a depth
  | .op "/\\" [a, b] => bridgeOk? ρ pos a depth && bridgeOk? ρ pos b depth
  | .op "\\/" [a, b] => bridgeOk? ρ pos a depth && bridgeOk? ρ pos b depth
  | .op "=>" [a, b] => bridgeOk? ρ (!pos) a depth && bridgeOk? ρ pos b depth
  | .op "<=>" [a, b] => bridgeOk? ρ (!pos) a depth && bridgeOk? ρ pos b depth &&
      bridgeOk? ρ (!pos) b depth && bridgeOk? ρ pos a depth
  | .op "[]" [a] => bridgeOk? ρ pos a depth
  | .op "<>" [a] => bridgeOk? ρ pos a depth
  | .op "~>" [a, b] => bridgeOk? ρ (!pos) a depth && bridgeOk? ρ pos b depth
  | .op "WF_" [v, a] => leafOk? c θ O Rs ρ (.op "ENABLED" [.op "<<A>>_" [a, v]]) &&
      leafOk? c θ O Rs ρ (.op "<<A>>_" [a.unmark, v])
  | .op "SF_" [v, a] => leafOk? c θ O Rs ρ (.op "ENABLED" [.op "<<A>>_" [a, v]]) &&
      leafOk? c θ O Rs ρ (.op "<<A>>_" [a.unmark, v])
  | .op "IF" [p, a, b] => leafOk? c θ O Rs ρ p && match constBool c ρ p with
    | some g => bridgeOk? ρ pos (if g then a else b) depth
    | none => bridgeOk? ρ pos a depth && bridgeOk? ρ pos b depth
  | .case arms other => arms.all (fun q => leafOk? c θ O Rs ρ q.1) && match h : caseArm c ρ arms other with
    | some a => have := caseArm_lt h; bridgeOk? ρ pos a depth
    | none => !arms.all (fun q => (constBool c ρ q.1).isSome) &&
        arms.attach.all (fun q => bridgeOk? ρ pos q.1.2 depth) && (match other with | some o => bridgeOk? ρ pos o depth | none => true)
  | .letIn x ps d body => ps.isEmpty && quiet? Mb d && match foldDef c (.expr d ρ) with
    | .val v => foldOk? c θ O Rs ρ d (.val v) && valsOk? Rs [(x, .val v)] && bridgeOk? ((x, .val v) :: ρ) pos body depth
    | _ => false
  | .bind .all x s body => bounded s && match c.ev .empty ρ s with
    | .ok (.set vs) => foldOk? c θ O Rs ρ s (.val (.set vs)) &&
        vs.all fun v => valsOk? Rs [(x, .val v)] && bridgeOk? ((x, .val v) :: ρ) pos body depth
    | _ => false
  | .bind .ex x s body => bounded s && match c.ev .empty ρ s with
    | .ok (.set vs) => foldOk? c θ O Rs ρ s (.val (.set vs)) &&
        vs.all fun v => valsOk? Rs [(x, .val v)] && bridgeOk? ((x, .val v) :: ρ) pos body depth
    | _ => false
  | .name x => T x && (ρ.lookup x).isNone && match c.lookup ρ x with
    | some (.expr d []) => bridgeOk? [] pos d (depth + 1)
    | _ => false
  | .op f args => T f && match c.lookup ρ f with
    | some (.op ps body []) =>
      let ds := args.map (foldDef c ∘ c.arg ρ)
      args.all (argOk? ρ) && quietList Mb args && (args.zip ds).all (fun (a, d) => foldOk? c θ O Rs ρ a d) &&
        ps.length == args.length && valsOk? Rs (ps.zip ds) && bridgeOk? (ps.zip ds) pos body (depth + 1)
    | _ => false
  | _ => false
termination_by (1001 - depth, sizeOf e)
decreasing_by all_goals first | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; assumption) | (apply Prod.Lex.right; split <;> simp <;> omega) | (apply Prod.Lex.right; simp; omega) | (apply Prod.Lex.right; have := List.sizeOf_lt_of_mem (Subtype.property ‹{x // x ∈ arms}›); have := pair_snd_lt (Subtype.val ‹{x // x ∈ arms}›); simp at *; omega)

end

/-! ## Leaves -/

theorem lookup_append_none {α} {l r : List (_root_.String × α)} {y : _root_.String} (h : l.lookup y = none) :
    (l ++ r).lookup y = r.lookup y := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨k, v⟩ := p
    by_cases e : y = k
    · subst e; simp [List.lookup] at h
    · simp only [List.lookup, beq_false_of_ne e] at h
      simp only [List.cons_append, List.lookup, beq_false_of_ne e]; exact ih h

theorem constScope_vals_none {U : Type u} {M : Model U} {ι : _root_.String → U} {y : _root_.String} :
    ∀ {ρ : Env}, ρ.lookup y = none → (M.constScope ι (vals ρ)).lookup y = none
  | [], _ => rfl
  | (k, d) :: ρ, h => by
    have hk : y ≠ k := fun e => by subst e; simp [List.lookup] at h
    simp only [List.lookup, beq_false_of_ne hk] at h
    cases d <;> simp only [vals, constScope, List.map_cons, List.lookup, beq_false_of_ne hk] <;>
      exact constScope_vals_none h

/-- An atom `(e, ρ)` is `pos` of the step from `s` to `t` in a model: as
`atomIn` reads it. -/
abbrev AtomSat {U : Type u} (M : Model U) (ι : _root_.String → U) (κ : Scope U)
    (defs : List (_root_.String × List _root_.String × Expr)) (a : Expr × Env) (s t : _root_.String → U) (pos : Bool) :
    Prop :=
  M.holds (atomIn M ι κ defs a.2 a.1 ⟨s, t, false⟩) ↔ pos = true

/-- The connectives `toLtl` reads, which no definition may be. -/
def connectives : List _root_.String := ["~", "/\\", "\\/", "=>", "<=>", "[]", "<>", "~>", "WF_", "SF_", "IF"]

/-- A temporal scope of the module's definitions `defs` above `ρ0`: each
name it gives a temporal formula is of `Mb`, no connective is in it, and
each definition of `T` it gives a temporal formula has its entry, made in
a scope of the same kind where each name of `T` that the definition uses
is temporal. -/
inductive WScope {U : Type u} (M : Model U) (ρ0 : Scope U) (defs : List (_root_.String × List _root_.String × Expr))
    (T Mb : _root_.String → Bool) : TScope U → Prop
  | mk {τ : TScope U} (sc : _root_.String → TScope U) : (∀ y, tflag τ y = true → Mb y = true) →
      (∀ o ∈ connectives, τ.lookup o = none) →
      (∀ x ps d, (x, ps, d) ∈ defs → T x = true → tflag τ x = true →
        τ.lookup x = some (M.entry ρ0 (sc x) ps d fun ρ τ => M.tden ρ τ d)) →
      (∀ x ps d, (x, ps, d) ∈ defs → T x = true → tflag τ x = true →
        ∀ y, T y = true → y ∉ ps → Mentions y d → tflag (sc x) y = true) →
      (∀ x ps d, (x, ps, d) ∈ defs → T x = true → tflag τ x = true → WScope M ρ0 defs T Mb (sc x)) →
      WScope M ρ0 defs T Mb τ

/-- The temporal scope of `ρ`'s names, each bound to a value, above `τ`. -/
def envScope {U : Type u} (ρ : Env) (τ : TScope U) : TScope U := ρ.map (fun p => (p.1, none)) ++ τ

theorem envScope_lookup {U : Type u} {τ : TScope U} {y : _root_.String} :
    ∀ {ρ : Env}, ρ.lookup y = none → (envScope ρ τ).lookup y = τ.lookup y
  | [], _ => rfl
  | (k, d) :: ρ, h => by
    have hk : y ≠ k := fun e => by subst e; simp [List.lookup] at h
    simp only [List.lookup, beq_false_of_ne hk] at h
    simp only [envScope, List.map_cons, List.cons_append, List.lookup, beq_false_of_ne hk]
    exact envScope_lookup h

theorem envScope_tflag {U : Type u} {τ : TScope U} {y : _root_.String} :
    ∀ {ρ : Env}, tflag (envScope ρ τ) y = true → ρ.lookup y = none ∧ tflag τ y = true
  | [], h => ⟨rfl, h⟩
  | (k, d) :: ρ, h => by
    by_cases e : y = k
    · subst e; simp [envScope, tflag] at h
    · rw [envScope, List.map_cons, List.cons_append, tflag_cons_ne e] at h
      simp only [List.lookup, beq_false_of_ne e]
      exact envScope_tflag h

/-! ## `CASE` and the quantifiers, as `toLtl` reads them -/

/-- Of guards and arms: the one guard that holds, and its arm. -/
def caseOne : List (Prop × Prop) → Prop
  | [] => False
  | (g, a) :: gs => (g ∧ (∀ p ∈ gs, ¬ p.1) ∧ a) ∨ (¬ g ∧ caseOne gs)

theorem caseOne_iff : ∀ gs : List (Prop × Prop), caseOne gs ↔
    ∃ i : Fin gs.length, gs[i].1 ∧ (∀ j : Fin gs.length, j ≠ i → ¬ gs[j].1) ∧ gs[i].2
  | [] => ⟨fun h => h.elim, fun ⟨i, _⟩ => i.elim0⟩
  | (g, a) :: gs => by
    rw [caseOne, caseOne_iff gs]
    constructor
    · rintro (⟨hg, hn, ha⟩ | ⟨hg, i, hi, hj, ha⟩)
      · refine ⟨⟨0, by simp⟩, hg, fun ⟨j, hjl⟩ hj0 hjg => ?_, ha⟩
        cases j with
        | zero => exact hj0 rfl
        | succ k => exact hn _ (List.getElem_mem (by simpa using hjl)) (by simpa using hjg)
      · refine ⟨⟨i.1 + 1, by simp⟩, by simpa using hi, fun ⟨j, hjl⟩ hji hjg => ?_, by simpa using ha⟩
        cases j with
        | zero => exact hg (by simpa using hjg)
        | succ k =>
          exact hj ⟨k, by simpa using hjl⟩ (fun e => hji (by rw [Fin.ext_iff] at e ⊢; simp at e ⊢; omega))
            (by simpa using hjg)
    · rintro ⟨⟨i, hil⟩, hi, hj, ha⟩
      cases i with
      | zero =>
        refine .inl ⟨by simpa using hi, fun p hp hp1 => ?_, by simpa using ha⟩
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
        exact hj ⟨k + 1, by simp; omega⟩ (by simp [Fin.ext_iff]) (by simpa using hp1)
      | succ k =>
        refine .inr ⟨fun hg => hj ⟨0, by simp⟩ (by simp [Fin.ext_iff]) (by simpa using hg),
          ⟨k, by simpa using hil⟩, by simpa using hi, fun j hjk hjg => ?_, by simpa using ha⟩
        exact hj ⟨j.1 + 1, by simp⟩ (by simp only [ne_eq, Fin.ext_iff]; intro e; exact hjk (Fin.ext (by simpa using e)))
          (by simpa using hjg)

theorem caseSat_iff (gs : List (Prop × Prop)) (o : Option Prop) :
    Model.caseSat gs o ↔ caseOne gs ∨ ((∀ g ∈ gs, ¬ g.1) ∧ ∃ p, o = some p ∧ p) := by
  rw [Model.caseSat, caseOne_iff]

/-- Guards decided by `gb`: where one holds, its arm; where none, no arm. -/
theorem caseOne_pick {α} {G A : α → Prop} {gb : α → Bool} : ∀ {l : List α}, (∀ q ∈ l, G q ↔ gb q = true) →
    (∀ {x}, l.filter gb = [x] → (caseOne (l.map fun q => (G q, A q)) ↔ A x) ∧
      ¬ ∀ g ∈ l.map (fun q => (G q, A q)), ¬ g.1) ∧
    (l.filter gb = [] → ¬ caseOne (l.map fun q => (G q, A q)) ∧ ∀ g ∈ l.map (fun q => (G q, A q)), ¬ g.1)
  | [], _ => ⟨fun h => by simp at h, fun _ => ⟨fun h => h, by simp⟩⟩
  | q :: l, hG => by
    have ih := caseOne_pick (G := G) (A := A) (gb := gb) (l := l) fun q' h => hG q' (.tail _ h)
    have hq := hG q (.head _)
    rw [List.map_cons]
    generalize l.map (fun q => (G q, A q)) = L at ih
    cases hgq : gb q
    · have nG : ¬ G q := by rw [hq, hgq]; simp
      have e1 : caseOne ((G q, A q) :: L) ↔ caseOne L := by
        simp only [caseOne]; exact ⟨fun h => h.elim (fun h => absurd h.1 nG) (·.2), fun h => .inr ⟨nG, h⟩⟩
      have e2 : (∀ g ∈ (G q, A q) :: L, ¬ g.1) ↔ ∀ g ∈ L, ¬ g.1 :=
        ⟨fun h g hg => h g (.tail _ hg), fun h g hg => by
          rcases List.mem_cons.1 hg with rfl | hg
          · exact nG
          · exact h g hg⟩
      rw [List.filter_cons_of_neg (by simp [hgq]), e1, e2]; exact ih
    · have yG : G q := by rw [hq, hgq]
      rw [List.filter_cons_of_pos hgq]
      refine ⟨fun hx => ?_, fun h0 => by simp at h0⟩
      simp only [List.cons.injEq] at hx
      obtain ⟨rfl, hl⟩ := hx
      obtain ⟨k1, k2⟩ := ih.2 hl
      refine ⟨?_, fun h => h _ (.head _) yG⟩
      simp only [caseOne]
      exact ⟨fun h => h.elim (·.2.2) fun h => absurd yG h.1, fun h => .inl ⟨yG, k2, h⟩⟩

theorem caseArm_guards {c : Ctx} {ρ : Env} {arms : List (Expr × Expr)} {other : Option Expr} {a : Expr}
    (h : caseArm c ρ arms other = some a) : ∀ q ∈ arms, (constBool c ρ q.1).isSome := by
  unfold caseArm at h
  dsimp only at h
  split at h
  · simp at h
  · next hn =>
    intro q hq
    simp only [List.any_eq_true, List.mem_map, not_exists, not_and] at hn
    cases e : constBool c ρ q.1
    · exact (hn _ ⟨q, hq, rfl⟩ (by simp [e])).elim
    · rfl

theorem caseArm_mem {c : Ctx} {ρ : Env} {arms : List (Expr × Expr)} {other : Option Expr} {a : Expr}
    (h : caseArm c ρ arms other = some a) : (∃ q ∈ arms, q.2 = a) ∨ other = some a := by
  unfold caseArm at h
  dsimp only at h
  split at h
  · simp at h
  · split at h
    · next p _ heq =>
      cases h
      have hm := (List.mem_filter.1 (heq ▸ List.mem_singleton_self _)).1
      obtain ⟨q, hq, e⟩ := List.mem_map.1 hm
      exact .inl ⟨q, hq, (Prod.ext_iff.1 e).2⟩
    · cases h; exact .inr rfl
    · simp at h

/-- The arm `caseArm` takes is what `CASE` means, its guards decided as
`constBool` decides them. -/
theorem caseArm_sat {c : Ctx} {ρ : Env} {arms : List (Expr × Expr)} {other : Option Expr} {a : Expr}
    (h : caseArm c ρ arms other = some a) {G A : Expr → Prop}
    (hG : ∀ q ∈ arms, G q.1 ↔ constBool c ρ q.1 = some true) :
    Model.caseSat (arms.map fun q => (G q.1, A q.2)) (other.map A) ↔ A a := by
  have key := caseOne_pick (G := fun q : Expr × Expr => G q.1) (A := fun q => A q.2)
    (gb := fun q => constBool c ρ q.1 == some true) (l := arms) fun q hq => by rw [hG q hq]; simp
  have hf : (arms.map fun (p, a) => (constBool c ρ p, a)).filter (·.1 == some true) =
      (arms.filter fun q => constBool c ρ q.1 == some true).map fun (p, a) => (constBool c ρ p, a) := by
    rw [List.filter_map]; rfl
  rw [caseSat_iff]
  unfold caseArm at h
  dsimp only at h
  split at h
  · simp at h
  · split at h
    · next p a' heq =>
      cases h
      rw [hf] at heq
      cases hfl : arms.filter fun q => constBool c ρ q.1 == some true with
      | nil => rw [hfl] at heq; cases heq
      | cons q t =>
        rw [hfl, List.map_cons, List.cons.injEq] at heq
        obtain ⟨hq, ht⟩ := heq
        rw [List.map_eq_nil_iff] at ht; subst ht
        obtain ⟨k1, k2⟩ := key.1 hfl
        have : q.2 = a := by rw [Prod.ext_iff] at hq; exact hq.2
        rw [k1, this]; exact ⟨fun h' => h'.elim id fun h'' => absurd h''.1 k2, .inl⟩
    · next o heq =>
      cases h
      rw [hf, List.map_eq_nil_iff] at heq
      obtain ⟨k1, k2⟩ := key.2 heq
      refine ⟨fun h' => ?_, fun h' => .inr ⟨k2, _, rfl, h'⟩⟩
      rcases h' with h' | ⟨-, p, hp, hpp⟩
      · exact absurd h' k1
      · simp only [Option.map_some, Option.some.injEq] at hp; rw [hp]; exact hpp
    · simp at h

/-- A `Pairs` relation holds of what it holds of, within the list. -/
theorem pairs_mono {β γ : Type} {R R' : β → γ → Prop} : ∀ {l : List β} {r : List γ}, Pairs R l r →
    (∀ x ∈ l, ∀ y, R x y → R' x y) → Pairs R' l r
  | _, _, .nil, _ => .nil
  | _, _, .cons hxy hp, h => .cons (h _ (.head _) _ hxy) (pairs_mono hp fun x hx => h x (.tail _ hx))

theorem pairs_foldl_conj {β α : Type} {σ : Type _} {I : α → σ → σ → Bool → Prop} {b : _root_.Nat → σ}
    {A : β → Prop} : ∀ {l : List β} {r : List (Ltl α)}, Pairs (fun x f => f.Sat I b ↔ A x) l r →
    ∀ acc : Ltl α, (r.foldl Ltl.conj acc).Sat I b ↔ acc.Sat I b ∧ ∀ x ∈ l, A x
  | _, _, .nil, acc => by simp
  | _, _, .cons hxy hp, acc => by
    rw [List.foldl_cons, pairs_foldl_conj hp, Ltl.conj_sat, hxy]; simp [and_assoc]

theorem pairs_foldl_disj {β α : Type} {σ : Type _} {I : α → σ → σ → Bool → Prop} {b : _root_.Nat → σ}
    {A : β → Prop} : ∀ {l : List β} {r : List (Ltl α)}, Pairs (fun x f => f.Sat I b ↔ A x) l r →
    ∀ acc : Ltl α, (r.foldl Ltl.disj acc).Sat I b ↔ acc.Sat I b ∨ ∃ x ∈ l, A x
  | _, _, .nil, acc => by simp
  | _, _, .cons hxy hp, acc => by
    rw [List.foldl_cons, pairs_foldl_disj hp, Ltl.disj_sat, hxy]; simp [or_assoc]

/-- `caseOne`, or `o` where no guard holds. -/
def caseOneO : List (Prop × Prop) → Prop → Prop
  | [], o => o
  | (g, a) :: gs, o => (g ∧ (∀ p ∈ gs, ¬ p.1) ∧ a) ∨ (¬ g ∧ caseOneO gs o)

theorem caseOneO_iff : ∀ (gs : List (Prop × Prop)) (o : Prop),
    caseOneO gs o ↔ caseOne gs ∨ ((∀ g ∈ gs, ¬ g.1) ∧ o)
  | [], o => by simp [caseOneO, caseOne]
  | (g, a) :: gs, o => by
    rw [caseOneO, caseOneO_iff gs o, caseOne]
    simp only [List.mem_cons, forall_eq_or_imp]
    by_cases hg : g <;> simp [hg]

theorem pand_sat {α σ} {I : α → σ → σ → Bool → Prop} {b : _root_.Nat → σ} (pos : Bool) (f g : Ltl α) :
    (Ltl.pand pos f g).Sat I b ↔ if pos then (f.Sat I b ∧ g.Sat I b) else (f.Sat I b ∨ g.Sat I b) := by
  cases pos <;> simp [Ltl.pand, Ltl.conj_sat, Ltl.disj_sat]

theorem por_sat {α σ} {I : α → σ → σ → Bool → Prop} {b : _root_.Nat → σ} (pos : Bool) (f g : Ltl α) :
    (Ltl.por pos f g).Sat I b ↔ if pos then (f.Sat I b ∨ g.Sat I b) else (f.Sat I b ∧ g.Sat I b) := by
  cases pos <;> simp [Ltl.por, Ltl.conj_sat, Ltl.disj_sat]

/-- No guard of the arms holds, as `noneHolds` says it of the guards `leaf` reads. -/
theorem noneHolds_sat {σ} {I : Expr × Env → σ → σ → Bool → Prop}
    {b : _root_.Nat → σ} {c : Ctx} {ρ : Env} {G : Expr → Prop} (pos : Bool) :
    ∀ arms : List (Expr × Expr), (∀ q ∈ arms, (leaf c ρ (!pos) q.1).Sat I b ↔ (G q.1 ↔ (!pos) = true)) →
      ((noneHolds c ρ pos arms).Sat I b ↔ ((∀ q ∈ arms, ¬ G q.1) ↔ pos = true))
  | [], _ => by cases pos <;> simp [noneHolds, Ltl.Sat]
  | q :: arms, hg => by
    have ih := noneHolds_sat (I := I) (b := b) (c := c) (ρ := ρ) (G := G) pos arms fun q hq => hg q (.tail _ hq)
    have hq := hg q (.head _)
    unfold noneHolds at ih ⊢
    rw [List.foldr_cons, pand_sat, ih, hq]
    simp only [List.mem_cons, forall_eq_or_imp]
    cases pos <;> by_cases h1 : G q.1 <;> by_cases h2 : ∀ x ∈ arms, ¬ G x.1 <;> simp [h1, h2]

/-- A `CASE` of guards some of which are not constants: what `caseFormula` writes holds
just where the guards and arms are those of `caseOneO`. -/
theorem caseFormula_sat {σ} {I : Expr × Env → σ → σ → Bool → Prop} {b : _root_.Nat → σ} {c : Ctx} {ρ : Env}
    {G A : Expr → Prop} {O : Prop} (pos : Bool) {o : Formula} (ho : o.Sat I b ↔ (O ↔ pos = true))
    {arms : List (Expr × Expr)} {fs : List Formula} (hp : Pairs (fun q f => f.Sat I b ↔ (A q.2 ↔ pos = true)) arms fs)
    (hg : ∀ (p : Bool), ∀ q ∈ arms, (leaf c ρ p q.1).Sat I b ↔ (G q.1 ↔ p = true)) :
    (caseFormula c ρ pos arms fs o).Sat I b ↔ (caseOneO (arms.map fun q => (G q.1, A q.2)) O ↔ pos = true) := by
  revert hg
  induction hp with
  | nil => intro _; simpa [caseFormula, caseOneO] using ho
  | @cons q f arms fs hf hp ih =>
    intro hg
    obtain ⟨g, a⟩ := q
    have ih := ih fun p q hq => hg p q (.tail _ hq)
    have hn := noneHolds_sat (G := G) (c := c) (ρ := ρ) (I := I) (b := b) pos arms fun q hq => hg _ q (.tail _ hq)
    have hg1 : (leaf c ρ pos g).Sat I b ↔ (G g ↔ pos = true) := hg pos (g, a) (.head _)
    have hg2 : (leaf c ρ (!pos) g).Sat I b ↔ (G g ↔ (!pos) = true) := hg (!pos) (g, a) (.head _)
    have hf' : f.Sat I b ↔ (A a ↔ pos = true) := hf
    rw [caseFormula, por_sat, pand_sat, pand_sat, pand_sat, hg1, hg2, hn, hf', ih]
    have hN : (∀ p ∈ arms.map (fun q => (G q.1, A q.2)), ¬ p.1) ↔ ∀ x ∈ arms, ¬ G x.1 :=
      ⟨fun h x hx => h _ (List.mem_map_of_mem hx), fun h p hp => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp; exact h q hq⟩
    simp only [List.map_cons, caseOneO, hN]
    generalize (∀ x ∈ arms, ¬ G x.1) = N
    generalize caseOneO (arms.map fun q => (G q.1, A q.2)) O = C
    cases pos <;> by_cases h1 : G g <;> by_cases h2 : A a <;> by_cases h3 : N <;> by_cases h4 : C <;> simp_all

section Bridge
variable {U : Type u} {M : Model U} (hM : M.Axioms) {ι : _root_.String → U} (hι : M.Fresh ι)
  {θ : Kinds} {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
  {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) (hw : ∀ p ∈ Γ, M.Wf ι p.2)
  {w : World} (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x) (hwv : w.vars = vars)
  {n : _root_.Nat}

local notation "ρ0" => M.scopeRec (M.constScope ι Γ ++ M.preludeScope) defs
/-- An atom of `toLtl`'s is the atom `tden` reads, in the scope of its
values. -/
theorem atom_atomIn {ρ : Env} {e : Expr} (hm : marksOk? ρ e = true) (b : Behavior U) :
    M.atom (M.constScope ι (vals ρ) ++ ρ0) e b ↔
      M.holds (atomIn M ι (M.constScope ι Γ) defs ρ e ⟨b 0, b 1, false⟩) := by
  rcases Classical.em (∃ y, e = .op "ENABLED" [y]) with ⟨y, rfl⟩ | hne
  · simp only [Model.atom, atomIn, marksOk?] at hm ⊢
    cases hmk : enabledMarks y with
    | none => rfl
    | some p =>
      obtain ⟨xs, t⟩ := p
      simp only [hmk, List.all_eq_true, Option.isNone_iff_eq_none] at hm ⊢
      rw [holds_ofProp]
      refine exists_congr fun nx => Iff.of_eq (congrArg M.holds (congrArg (M.den _ t) ?_))
      congr 1
      funext x
      cases hz : xs.lookup x with
      | none => rfl
      | some z =>
        have hzρ : ρ.lookup z = none := hm (x, z) (mem_of_lookup hz)
        show M.den _ (.name z) _ = M.den ([] ++ _) (.name z) _
        refine congrFun (den_agree _ fun y hy => ?_) _
        cases hy
        exact lookup_append_none (constScope_vals_none hzρ)
  · rw [atom_plain M (fun y h => absurd ⟨y, h⟩ hne), atomIn_of_none (fun y h => absurd ⟨y, h⟩ hne)]; rfl

include hM hι mo hw hwd hwv in
/-- A part `toLtl` folds to a constant is that constant. -/
theorem const_atom {ρ : Env} {e : Expr} {g : Bool} (hρ : valsOk? Rs ρ = true)
    (hc : core? θ (opsOf defs S) Rs e = true) (hen : enabledFree e = true)
    (hg : constBool (tie Oracle.exec w n) ρ e = some g) (b : Behavior U) :
    M.atom (M.constScope ι (vals ρ) ++ ρ0) e b ↔ g = true := by
  have hne : ∀ y, e = .op "ENABLED" [y] → enabledMarks y = none := fun y h => by
    subst h; simp [enabledFree] at hen
  rw [atom_plain M hne]
  unfold constBool at hg
  split at hg
  · have ev : ((tie Oracle.exec w n).ev .empty ρ e >>= asBool) = .ok g := by
      revert hg
      cases (tie Oracle.exec w n).ev .empty ρ e >>= asBool <;> simp [Except.toOption]
    have hs : StRep M ι .empty ⟨b 0, b 1, false⟩ := by
      unfold St.empty StRep
      exact ⟨fun h => absurd h (by simp), fun _ _ h => (by simp at h), fun _ _ h => (by cases h)⟩
    exact fragment_holds_in hM hι mo hw hwd hwv hs
      ⟨valsOk?_sound hρ, ValsOk.wf hM hι (valsOk?_sound hρ) (valsOk?_apart hρ)⟩ (core?_sound hc) ev
  · cases hg

include hM hι mo hw hwd hwv in
/-- A part not temporal, as `toLtl` writes it, holds where its atom does. -/
theorem leaf_tden {ρ : Env} {pos : Bool} {e : Expr} (hρ : valsOk? Rs ρ = true)
    (hl : leafOk? (tie Oracle.exec w n) θ (opsOf defs S) Rs ρ e = true) (b : Behavior U) :
    (leaf (tie Oracle.exec w n) ρ pos e).Sat (AtomSat M ι (M.constScope ι Γ) defs) b ↔
      (M.atom (M.constScope ι (vals ρ) ++ ρ0) e b ↔ pos = true) := by
  unfold leaf; unfold leafOk? at hl
  cases hg : constBool (tie Oracle.exec w n) ρ e with
  | some g =>
    rw [hg] at hl; simp only [Bool.and_eq_true] at hl
    rw [const_atom hM hι mo hw hwd hwv hρ hl.1 hl.2 hg]
    cases g <;> cases pos <;> simp [Ltl.Sat]
  | none =>
    rw [hg] at hl
    simp only [Ltl.Sat, AtomSat]
    rw [atom_atomIn hl]

/-- An argument is an operator or the expression itself. -/
theorem arg_cases (c : Ctx) (ρ : Env) (a : Expr) :
    c.arg ρ a = .expr a ρ ∨ ∃ ps e ρ', c.arg ρ a = .op ps e ρ' := by
  unfold Ctx.arg
  split
  · exact .inr ⟨_, _, _, rfl⟩
  · split
    · exact .inr ⟨_, _, _, rfl⟩
    · exact .inl rfl
  · exact .inl rfl

/-- What `foldDef` makes of an argument's value is its value, evaluated with no state. -/
theorem arg_fold {c : Ctx} {ρ : Env} {a : Expr} {v : Val} (h : foldDef c (c.arg ρ a) = .val v) :
    c.ev .empty ρ a = .ok v := by
  rcases arg_cases c ρ a with e | ⟨ps, d, ρ', e⟩ <;> rw [e] at h
  · simp only [foldDef] at h
    by_cases hl : c.constLevel 100 ρ a = true
    · simp only [hl, ↓reduceIte] at h
      cases hv : c.ev .empty ρ a with
      | ok v' => rw [hv] at h; cases h; rfl
      | error => rw [hv] at h; cases h
    · simp only [hl, Bool.false_eq_true, ↓reduceIte] at h; cases h
  · cases h

/-- What `foldDef` makes of a definition without parameters. -/
theorem foldDef_expr {c : Ctx} {ρ : Env} {d : Expr} {v : Val} (h : foldDef c (.expr d ρ) = .val v) :
    c.ev .empty ρ d = .ok v := by
  simp only [foldDef] at h
  by_cases hl : c.constLevel 100 ρ d = true
  · simp only [hl, ↓reduceIte] at h
    cases hv : c.ev .empty ρ d with
    | ok v' => rw [hv] at h; cases h; rfl
    | error => rw [hv] at h; cases h
  · simp only [hl, Bool.false_eq_true, ↓reduceIte] at h; cases h

theorem valsOk?_cons {R : List _root_.String} {p : _root_.String × Def} {ρ : Env} :
    valsOk? R (p :: ρ) = (valsOk? R [p] && valsOk? R ρ) := by
  simp [valsOk?]

include hM hι mo hw hwd hwv in
/-- An argument `toLtl` folds to a value means that value at every moment. -/
theorem fold_den {ρ : Env} {a : Expr} {v : Val} (hρ : valsOk? Rs ρ = true)
    (hev : (tie Oracle.exec w n).ev .empty ρ a = .ok v)
    (hf : foldOk? (tie Oracle.exec w n) θ (opsOf defs S) Rs ρ a (.val v) = true) :
    M.den (M.constScope ι (vals ρ) ++ ρ0) a = fun _ => M.ofVal ι v := by
  have hin : ValsIn M ι Rs ρ := ⟨valsOk?_sound hρ, ValsOk.wf hM hι (valsOk?_sound hρ) (valsOk?_apart hρ)⟩
  unfold foldOk? at hf
  simp only [Bool.and_eq_true] at hf
  obtain ⟨hc, hf⟩ := hf
  split at hf
  · next v' ev' =>
    split at hf
    · next heq =>
      have r0 : Rep M ι v (M.den (M.constScope ι (vals ρ) ++ ρ0) a ⟨fun _ => M.default, fun _ => M.default, false⟩) :=
        fragment_rep_in hM hι mo hw hwd hwv (by
          unfold St.empty StRep
          exact ⟨fun h => absurd h (by simp), fun _ _ h => (by simp at h), fun _ _ h => (by cases h)⟩)
          hin (core?_sound hc) hev
      funext m
      have r1 : Rep M ι v' (M.den (M.constScope ι (vals ρ) ++ ρ0) a m) :=
        fragment_rep_in hM hι mo hw hwd hwv (σ := .mk [] none true) (by
          unfold StRep
          exact ⟨fun _ => rfl, fun _ _ h => (by simp at h), fun h => (by cases h)⟩)
          hin (core?_sound hc) ev'
      rw [r1.2.2]
      exact ((eq_sound hM hι w n r0.1 r1.1 r0.2.1 r1.2.1 heq).1 rfl).symm
    · cases hf
  · cases hf

/-- The world's lookup of a name with no parameters: its definition's. -/
theorem world_expr {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {x : _root_.String} {d : Expr} {ρ' : Env} (h : (constEnv Γ ++ defsEnv defs).lookup x = some (.expr d ρ')) :
    (x, [], d) ∈ defs := by
  have hm := mem_of_lookup h
  rcases List.mem_append.1 hm with hm | hm
  · obtain ⟨p, _, hp⟩ := List.mem_map.1 hm; cases hp
  · obtain ⟨⟨x', ps, e⟩, hq, hp⟩ := List.mem_map.1 hm
    cases ps with
    | nil => simp only [List.isEmpty_nil, ↓reduceIte, Prod.mk.injEq, Def.expr.injEq] at hp
             obtain ⟨rfl, rfl, -⟩ := hp; exact hq
    | cons => simp at hp

/-- The world's lookup of an operator: its definition's. -/
theorem world_op {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {x : _root_.String} {ps : List _root_.String} {d : Expr} {ρ' : Env}
    (h : (constEnv Γ ++ defsEnv defs).lookup x = some (.op ps d ρ')) : (x, ps, d) ∈ defs ∧ ps ≠ [] := by
  have hm := mem_of_lookup h
  rcases List.mem_append.1 hm with hm | hm
  · obtain ⟨p, _, hp⟩ := List.mem_map.1 hm; cases hp
  · obtain ⟨⟨x', ps', e⟩, hq, hp⟩ := List.mem_map.1 hm
    cases ps' with
    | nil => simp at hp
    | cons p ps' =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, Def.op.injEq] at hp
      obtain ⟨rfl, rfl, rfl, -⟩ := hp; exact ⟨hq, List.cons_ne_nil _ _⟩

theorem vals_lookup {r : Scope U} {g : _root_.String} :
    ∀ {ρ : Env} {d : Def}, valsOk? Rs ρ = true → ρ.lookup g = some d →
      ∃ f, (M.constScope ι (vals ρ) ++ r).lookup g = some (.exp f)
  | [], _, _, h => by cases h
  | (k, d') :: ρ, d, hρ, h => by
    unfold valsOk? at hρ
    rw [List.all_cons, Bool.and_eq_true] at hρ
    by_cases e : g = k
    · subst e
      cases d' with
      | val v => exact ⟨fun _ => M.ofVal ι v, by simp [vals, constScope]⟩
      | _ => simp at hρ
    · simp only [List.lookup, beq_false_of_ne e] at h
      have ih := vals_lookup (r := r) (ρ := ρ) hρ.2 h
      cases d' <;> simpa [vals, constScope, List.lookup, beq_false_of_ne e] using ih

omit M in
theorem targ_none {M : Model U} {ρd : Scope U} {τ : TScope U} {a : Expr} {te : TProp U}
    {tb : Scope U → TScope U → TProp U} (hq : tem τ a = false) (hl : ∀ ps body, a ≠ .lambda ps body)
    (hn : ∀ g, a = .name g → ∃ f, ρd.lookup g = some (.exp f)) : M.targ ρd τ a te tb = none := by
  unfold Model.targ
  cases a with
  | lambda ps body => exact absurd rfl (hl ps body)
  | name g =>
    obtain ⟨f, hf⟩ := hn g rfl
    simp only [hf, hq]; rfl
  | _ => simp only [hq]; rfl

omit M in
theorem bindTemporal_none :
    ∀ (ps : List _root_.String) (ts : List (TArg U)), ps.length = ts.length → (∀ t ∈ ts, t = none) →
      bindTemporal ps ts = ps.map ((·, none))
  | [], _, _, _ => rfl
  | _ :: _, [], h, _ => by cases h
  | p :: ps, t :: ts, h, ht => by
    rw [Model.bindTemporal, ht t (.head _), bindTemporal_none ps ts (by simpa using h) fun t' h' => ht t' (.tail _ h')]
    rfl

theorem zip_none {α β} {ps : List _root_.String} {ds : List α} (h : ps.length = ds.length) :
    (ps.zip ds).map (fun p => (p.1, (none : Option β))) = ps.map ((·, none)) := by
  induction ps generalizing ds with
  | nil => rfl
  | cons p ps ih => cases ds with
    | nil => cases h
    | cons d ds => simp only [List.zip_cons_cons, List.map_cons, ih (by simpa using h)]

theorem denArgs_exps {ρ : Env} (hρ : valsOk? Rs ρ = true) :
    ∀ {args : List Expr}, args.all (argOk? ρ) = true →
      M.denArgs (M.constScope ι (vals ρ) ++ ρ0) args = args.map fun a => .exp (M.den (M.constScope ι (vals ρ) ++ ρ0) a)
  | [], _ => rfl
  | a :: args, ha => by
    rw [List.all_cons, Bool.and_eq_true] at ha
    rw [List.map_cons, ← denArgs_exps hρ ha.2]
    cases a with
    | lambda => simp [argOk?] at ha
    | name g =>
      simp only [argOk?, Option.isSome_iff_exists] at ha
      obtain ⟨d, hd⟩ := ha.1
      obtain ⟨f, hf⟩ := vals_lookup (M := M) (ι := ι) (r := ρ0) hρ hd
      rw [Model.denArgs]; simp only [hf]
    | _ => rfl

omit M in
theorem bindParams_exps {M : Model U} : ∀ (ps : List _root_.String) (es : List (Exp U)), ps.length = es.length →
    M.bindParams ps (es.map .exp) = ps.zip (es.map .exp)
  | ps, es, h => by
    unfold Model.bindParams
    rw [List.length_map, h, Nat.sub_self, List.replicate_zero, List.append_nil, List.map_map]
    rfl

include hM hι mo hw hwd hwv in
/-- Arguments `toLtl` folds to values are bound to them. -/
theorem args_den {ρ : Env} (hρ : valsOk? Rs ρ = true) {ps : List _root_.String} {args : List Expr}
    (hl : ps.length = args.length) (ha : args.all (argOk? ρ) = true)
    (hf : (args.zip (args.map (foldDef (tie Oracle.exec w n) ∘ (tie Oracle.exec w n).arg ρ))).all
      (fun (a, d) => foldOk? (tie Oracle.exec w n) θ (opsOf defs S) Rs ρ a d) = true) :
    M.bindParams ps (M.denArgs (M.constScope ι (vals ρ) ++ ρ0) args) =
      M.constScope ι (vals (ps.zip (args.map (foldDef (tie Oracle.exec w n) ∘ (tie Oracle.exec w n).arg ρ)))) := by
  rw [denArgs_exps hρ ha, show ∀ l : List Expr, l.map (fun a => Arg.exp (M.den (M.constScope ι (vals ρ) ++ ρ0) a)) =
    (l.map (M.den (M.constScope ι (vals ρ) ++ ρ0))).map .exp from fun l => by rw [List.map_map]; rfl,
    bindParams_exps _ _ (by simpa using hl)]
  clear ha
  induction ps generalizing args with
  | nil => rfl
  | cons p ps ih =>
    cases args with
    | nil => cases hl
    | cons a args =>
      rw [List.map_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hf
      obtain ⟨v, hv⟩ : ∃ v, (foldDef (tie Oracle.exec w n) ∘ (tie Oracle.exec w n).arg ρ) a = .val v := by
        revert hf; cases (foldDef (tie Oracle.exec w n) ∘ (tie Oracle.exec w n).arg ρ) a <;> simp [foldOk?]
      have hden := fold_den hM hι mo hw hwd hwv hρ (arg_fold hv) (hv ▸ hf.1)
      rw [List.map_cons, List.map_cons, List.map_cons, List.zip_cons_cons, List.zip_cons_cons, hv, vals,
        ih (by simpa using hl) hf.2, hden]
      rfl

theorem quietList_mem {Mb : _root_.String → Bool} : ∀ {l : List Expr}, quietList Mb l = true → ∀ a ∈ l, quiet? Mb a = true
  | [], _, _, h => by cases h
  | e :: es, h, a, ha => by
    rw [quietList, Bool.and_eq_true] at h
    rcases List.mem_cons.1 ha with rfl | ha
    · exact h.1
    · exact quietList_mem h.2 a ha

theorem zip_lookup_none {α} {y : _root_.String} : ∀ {ps : List _root_.String} {ds : List α}, ps.length = ds.length →
    (ps.zip ds).lookup y = none → y ∉ ps
  | [], _, _, _ => List.not_mem_nil
  | _ :: _, [], h, _ => by cases h
  | p :: ps, d :: ds, hl, h => by
    by_cases e : y = p
    · subst e; simp at h
    · simp only [List.zip_cons_cons, List.lookup, beq_false_of_ne e] at h
      simp only [List.mem_cons, e, false_or]
      exact zip_lookup_none (by simpa using hl) h

include hM hι mo hw hwd hwv in
/-- The formula `toLtl` writes of `e` (of `~e`, if not `pos`), its atoms
read in the model as `atomIn` reads them, holds of a behavior just where
`tden` says `e` holds (does not), where `bridgeOk?` covers it: `ρ`'s
values bound, in a temporal scope of the module's definitions. -/
theorem toLtl_tden {T Mb : _root_.String → Bool} (ρ : Env) (pos : Bool) (e : Expr) (depth : _root_.Nat)
    {f : Formula} {τw : TScope U}
    (h : toLtl (tie Oracle.exec w n) ρ pos e depth = .ok f)
    (hb : bridgeOk? (tie Oracle.exec w n) θ (opsOf defs S) Rs T Mb ρ pos e depth = true)
    (hρ : valsOk? Rs ρ = true) (hk : WScope M ρ0 defs T Mb τw)
    (hT : ∀ y, T y = true → ρ.lookup y = none → Mentions y e → tflag τw y = true) (b : Behavior U) :
    f.Sat (AtomSat M ι (M.constScope ι Γ) defs) b ↔
      (M.tden (M.constScope ι (vals ρ) ++ ρ0) (envScope ρ τw) e b ↔ pos = true) := by
  have hMb : ∀ y, tflag (envScope ρ τw) y = true → Mb y = true := fun y hy => by
    obtain ⟨_, hMb, -⟩ := hk; exact hMb y (envScope_tflag hy).2
  unfold toLtl at h
  unfold bridgeOk? at hb
  cases ht : temporal (tie Oracle.exec w n) ρ 64 e
  · simp only [ht, Bool.not_false, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Bool.and_eq_true] at h hb
    subst h
    rw [tden_quiet M (quiet_sound hMb hb.1)]
    exact leaf_tden hM hι mo hw hwd hwv hρ hb.2 b
  simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h hb
  by_cases hd : depth > 1000
  · simp [hd] at hb
  simp only [hd, dite_false, Bool.and_eq_true] at h hb
  obtain ⟨⟨hW, hop⟩, hb⟩ := hb
  have htem : tem (envScope ρ τw) e = true := temW_sound (fun y hy hm => by
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hy
      rw [tflag, envScope_lookup hy.2]; exact hT y hy.1 hy.2 hm) hW
  -- a connective is no name of the scope
  have hcon : ∀ o args, e = .op o args → o ∈ connectives → (envScope ρ τw).lookup o = none := by
    rintro o args rfl ho
    simp only [Option.isNone_iff_eq_none] at hop
    rw [envScope_lookup hop]; obtain ⟨_, -, hc, -⟩ := hk; exact hc o ho
  have sub : ∀ {o args a}, e = .op o args → a ∈ args →
      ∀ y, T y = true → ρ.lookup y = none → Mentions y a → tflag τw y = true :=
    fun he ha y hy hl hm => hT y hy hl (he ▸ .arg ha hm)
  split at h
  · -- ~a
    next a =>
    rw [toLtl_tden ρ (!pos) a depth h hb hρ hk (sub rfl (.head _)),
      tden_prim M htem (hcon _ _ rfl (by simp [connectives]))]
    cases pos <;> simp [Model.tprim]
  · -- a /\ g
    next a g =>
    obtain ⟨F, hF, h⟩ := bind_ok h
    obtain ⟨G, hG, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    try simp only [Bool.and_eq_true] at hb
    have iF := toLtl_tden ρ pos a depth hF hb.1 hρ hk (sub rfl (.head _)) b
    have iG := toLtl_tden ρ pos g depth hG hb.2 hρ hk (sub rfl (.tail _ (.head _))) b
    rw [tden_prim M htem (hcon _ _ rfl (by simp [connectives]))]
    simp only [Model.tprim, List.map_cons, List.map_nil]
    cases pos
    · simp only [Bool.false_eq_true, ↓reduceIte, Ltl.disj_sat, iF, iG]
      by_cases hA : M.tden (M.constScope ι (vals ρ) ++ ρ0) (envScope ρ τw) a b <;> simp [hA]
    · simp only [↓reduceIte, Ltl.conj_sat, iF, iG]; simp
  · -- a \/ g
    next a g =>
    obtain ⟨F, hF, h⟩ := bind_ok h
    obtain ⟨G, hG, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    try simp only [Bool.and_eq_true] at hb
    have iF := toLtl_tden ρ pos a depth hF hb.1 hρ hk (sub rfl (.head _)) b
    have iG := toLtl_tden ρ pos g depth hG hb.2 hρ hk (sub rfl (.tail _ (.head _))) b
    rw [tden_prim M htem (hcon _ _ rfl (by simp [connectives]))]
    simp only [Model.tprim, List.map_cons, List.map_nil]
    cases pos
    · simp only [Bool.false_eq_true, ↓reduceIte, Ltl.conj_sat, iF, iG]; simp
    · simp only [↓reduceIte, Ltl.disj_sat, iF, iG]; simp
  · -- a => g
    next a g =>
    obtain ⟨F, hF, h⟩ := bind_ok h
    obtain ⟨G, hG, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    try simp only [Bool.and_eq_true] at hb
    have iF := toLtl_tden ρ (!pos) a depth hF hb.1 hρ hk (sub rfl (.head _)) b
    have iG := toLtl_tden ρ pos g depth hG hb.2 hρ hk (sub rfl (.tail _ (.head _))) b
    rw [tden_prim M htem (hcon _ _ rfl (by simp [connectives]))]
    simp only [Model.tprim, List.map_cons, List.map_nil]
    cases pos
    · simp only [Bool.false_eq_true, ↓reduceIte, Ltl.conj_sat, iF, iG]; simp
    · simp only [↓reduceIte, Ltl.disj_sat, iF, iG]
      by_cases hA : M.tden (M.constScope ι (vals ρ) ++ ρ0) (envScope ρ τw) a b <;> simp [hA]
  · -- a <=> g
    next a g =>
    obtain ⟨F1, hF1, h⟩ := bind_ok h
    obtain ⟨G1, hG1, h⟩ := bind_ok h
    obtain ⟨F2, hF2, h⟩ := bind_ok h
    obtain ⟨G2, hG2, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    try simp only [Bool.and_eq_true] at hb
    have i1 := toLtl_tden ρ (!pos) a depth hF1 hb.1.1.1 hρ hk (sub rfl (.head _)) b
    have i2 := toLtl_tden ρ pos g depth hG1 hb.1.1.2 hρ hk (sub rfl (.tail _ (.head _))) b
    have i3 := toLtl_tden ρ (!pos) g depth hF2 hb.1.2 hρ hk (sub rfl (.tail _ (.head _))) b
    have i4 := toLtl_tden ρ pos a depth hG2 hb.2 hρ hk (sub rfl (.head _)) b
    rw [tden_prim M htem (hcon _ _ rfl (by simp [connectives]))]
    simp only [Model.tprim, List.map_cons, List.map_nil]
    cases pos
    · simp only [Bool.false_eq_true, ↓reduceIte, Ltl.conj_sat, Ltl.disj_sat, i1, i2, i3, i4]
      by_cases hA : M.tden (M.constScope ι (vals ρ) ++ ρ0) (envScope ρ τw) a b <;>
        by_cases hB : M.tden (M.constScope ι (vals ρ) ++ ρ0) (envScope ρ τw) g b <;> simp [hA, hB]
    · simp only [↓reduceIte, Ltl.conj_sat, Ltl.disj_sat, i1, i2, i3, i4]
      by_cases hA : M.tden (M.constScope ι (vals ρ) ++ ρ0) (envScope ρ τw) a b <;>
        by_cases hB : M.tden (M.constScope ι (vals ρ) ++ ρ0) (envScope ρ τw) g b <;> simp [hA, hB]
  · -- []a
    next a =>
    obtain ⟨F, hF, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    have i := fun j => toLtl_tden ρ pos a depth hF hb hρ hk (sub rfl (.head _)) (fun k => b (j + k))
    rw [tden_prim M htem (hcon _ _ rfl (by simp [connectives]))]
    simp only [Model.tprim, List.map_cons, List.map_nil]
    cases pos
    · simp only [Bool.false_eq_true, ↓reduceIte, Ltl.Sat, i]; simp
    · simp only [↓reduceIte, Ltl.Sat, i]; simp
  · -- <>a
    next a =>
    obtain ⟨F, hF, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    have i := fun j => toLtl_tden ρ pos a depth hF hb hρ hk (sub rfl (.head _)) (fun k => b (j + k))
    rw [tden_prim M htem (hcon _ _ rfl (by simp [connectives]))]
    simp only [Model.tprim, List.map_cons, List.map_nil]
    cases pos
    · simp only [Bool.false_eq_true, ↓reduceIte, Ltl.Sat, i]; simp
    · simp only [↓reduceIte, Ltl.Sat, i]; simp
  · -- a ~> g
    next a g =>
    obtain ⟨F, hF, h⟩ := bind_ok h
    obtain ⟨G, hG, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    try simp only [Bool.and_eq_true] at hb
    have iF := fun j => toLtl_tden ρ (!pos) a depth hF hb.1 hρ hk (sub rfl (.head _)) (fun k => b (j + k))
    have iG := fun j l => toLtl_tden ρ pos g depth hG hb.2 hρ hk (sub rfl (.tail _ (.head _)))
      (fun k => b (j + (l + k)))
    rw [tden_prim M htem (hcon _ _ rfl (by simp [connectives]))]
    simp only [Model.tprim, List.map_cons, List.map_nil]
    cases pos
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Ltl.Sat, Ltl.conj_sat, iF, iG]; simp
    · simp only [↓reduceIte, Bool.not_true, Ltl.Sat, Ltl.disj_sat, iF, iG]
      simp [Classical.or_iff_not_imp_left]
  · -- WF_v(a)
    next v a =>
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    try simp only [Bool.and_eq_true] at hb
    have ix : ∀ (X : Expr) p {i j}, leafOk? (tie Oracle.exec w n) θ (opsOf defs S) Rs ρ X = true →
        ((leaf (tie Oracle.exec w n) ρ p X).Sat (AtomSat M ι (M.constScope ι Γ) defs) (fun k => b (i + (j + k))) ↔
          (M.atom (M.constScope ι (vals ρ) ++ ρ0) X (fun k => b (i + (j + k))) ↔ p = true)) :=
      fun X p i j hx => leaf_tden hM hι mo hw hwd hwv hρ hx _
    have wf := wf_logic (fun m => M.atom (M.constScope ι (vals ρ) ++ ρ0) (.op "ENABLED" [.op "<<A>>_" [a, v]]) fun k => b (m + k))
      (fun m => M.atom (M.constScope ι (vals ρ) ++ ρ0) (.op "<<A>>_" [a.unmark, v]) fun k => b (m + k))
    have ha : ∀ X {i j}, M.atom (M.constScope ι (vals ρ) ++ ρ0) X (fun k => b (i + (j + k))) ↔
        M.atom (M.constScope ι (vals ρ) ++ ρ0) X (fun k => b (i + j + k)) := by
      intro X i j; simp only [Nat.add_assoc]
    rw [tden_prim M htem (hcon _ _ rfl (by simp [connectives]))]
    simp only [Model.tprim]
    cases pos
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Ltl.Sat, Ltl.conj_sat, ix _ _ hb.1, ix _ _ hb.2]
      simp only [ha]
      rw [← wf]; simp
    · simp only [↓reduceIte, Bool.not_true, Ltl.Sat, Ltl.disj_sat, ix _ _ hb.1, ix _ _ hb.2]
      simp only [ha]
      rw [← wf]; simp
  · -- SF_v(a)
    next v a =>
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    try simp only [Bool.and_eq_true] at hb
    have ix : ∀ (X : Expr) p {i j}, leafOk? (tie Oracle.exec w n) θ (opsOf defs S) Rs ρ X = true →
        ((leaf (tie Oracle.exec w n) ρ p X).Sat (AtomSat M ι (M.constScope ι Γ) defs) (fun k => b (i + (j + k))) ↔
          (M.atom (M.constScope ι (vals ρ) ++ ρ0) X (fun k => b (i + (j + k))) ↔ p = true)) :=
      fun X p i j hx => leaf_tden hM hι mo hw hwd hwv hρ hx _
    have sf := sf_logic (fun m => M.atom (M.constScope ι (vals ρ) ++ ρ0) (.op "ENABLED" [.op "<<A>>_" [a, v]]) fun k => b (m + k))
      (fun m => M.atom (M.constScope ι (vals ρ) ++ ρ0) (.op "<<A>>_" [a.unmark, v]) fun k => b (m + k))
    have ha : ∀ X {i j}, M.atom (M.constScope ι (vals ρ) ++ ρ0) X (fun k => b (i + (j + k))) ↔
        M.atom (M.constScope ι (vals ρ) ++ ρ0) X (fun k => b (i + j + k)) := by
      intro X i j; simp only [Nat.add_assoc]
    rw [tden_prim M htem (hcon _ _ rfl (by simp [connectives]))]
    simp only [Model.tprim]
    cases pos
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Ltl.Sat, Ltl.conj_sat, ix _ _ hb.1, ix _ _ hb.2]
      simp only [ha]
      simp only [iff_false]; rw [← sf]; simp only [not_or, Classical.not_forall, not_exists, Classical.not_not]
      simp
    · simp only [↓reduceIte, Bool.not_true, Ltl.Sat, Ltl.disj_sat, ix _ _ hb.1, ix _ _ hb.2]
      simp only [ha]
      rw [← sf]; simp
  · -- IF p THEN a ELSE g
    next p a g =>
    try simp only [Bool.and_eq_true] at hb
    obtain ⟨hp, hb⟩ := hb
    rw [tden_prim M htem (hcon _ _ rfl (by simp [connectives]))]
    simp only [Model.tprim, List.map_cons, List.map_nil]
    split at h
    · next q hq =>
      rw [hq] at hb
      have hpa : ∀ b, M.atom (M.constScope ι (vals ρ) ++ ρ0) p b ↔ q = true := by
        unfold leafOk? at hp; rw [hq] at hp; simp only [Bool.and_eq_true] at hp
        exact const_atom hM hι mo hw hwd hwv hρ hp.1 hp.2 hq
      rw [toLtl_tden ρ pos _ depth h hb hρ hk (by
        cases q
        · exact sub rfl (.tail _ (.tail _ (.head _)))
        · exact sub rfl (.tail _ (.head _))) b]
      cases q <;> simp [hpa]
    · next hq =>
      rw [hq] at hb
      simp only [Bool.and_eq_true] at hb
      obtain ⟨A, hA, h⟩ := bind_ok h
      obtain ⟨G, hG, h⟩ := bind_ok h
      simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      have iA := toLtl_tden ρ pos a depth hA hb.1 hρ hk (sub rfl (.tail _ (.head _))) b
      have iG := toLtl_tden ρ pos g depth hG hb.2 hρ hk (sub rfl (.tail _ (.tail _ (.head _)))) b
      have iP := fun p' => leaf_tden hM hι mo hw hwd hwv (pos := p') hρ hp b
      cases pos
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Ltl.conj_sat, Ltl.disj_sat, iA, iG, iP]
        by_cases hq : M.atom (M.constScope ι (vals ρ) ++ ρ0) p b <;> simp [hq]
      · simp only [↓reduceIte, Bool.not_true, Ltl.conj_sat, Ltl.disj_sat, iA, iG, iP]
        by_cases hq : M.atom (M.constScope ι (vals ρ) ++ ρ0) p b <;> simp [hq]
  · -- CASE, its guards constants
    next arms other =>
    simp only [Bool.and_eq_true, List.all_eq_true] at hb
    obtain ⟨hg, hb⟩ := hb
    split at h
    · next a ha =>
      split at hb
      · next a' ha' =>
        obtain rfl : a' = a := Option.some.inj (ha'.symm.trans ha)
        have hG : ∀ q ∈ arms, M.atom (M.constScope ι (vals ρ) ++ ρ0) q.1 b ↔
            constBool (tie Oracle.exec w n) ρ q.1 = some true := fun q hq => by
          obtain ⟨g, hgq⟩ := Option.isSome_iff_exists.1 (caseArm_guards ha q hq)
          have hl := hg q hq
          unfold leafOk? at hl; rw [hgq] at hl; simp only [Bool.and_eq_true] at hl
          rw [const_atom hM hι mo hw hwd hwv hρ hl.1 hl.2 hgq, hgq]; simp
        rw [Model.tden]
        simp only [htem, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hc := caseArm_sat ha (G := fun p => M.atom (M.constScope ι (vals ρ) ++ ρ0) p b)
          (A := fun e => M.tden (M.constScope ι (vals ρ) ++ ρ0) (envScope ρ τw) e b) hG
        rw [tdenArms_eq, tdenOther_eq, hc]
        have := caseArm_lt ha
        refine toLtl_tden ρ pos a' depth h hb hρ hk (fun y hy hl hm => hT y hy hl ?_) b
        rcases caseArm_mem ha with ⟨q, hq, rfl⟩ | rfl
        · exact .arm hq hm
        · exact .other hm
      · next hn' => rw [ha] at hn'; cases hn'
    · next hn =>
      split at hb
      · next a' ha' => rw [hn] at ha'; cases ha'
      next hn' =>
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb
      obtain ⟨⟨hnc, harms⟩, hother⟩ := hb
      simp only [hnc, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨fs, hfs, h⟩ := bind_ok h
      have hmem : ∀ y, T y = true → ρ.lookup y = none → ∀ q ∈ arms, Mentions y q.2 → tflag τw y = true :=
        fun y hy hl q hq hm => hT y hy hl (.arm hq hm)
      have hp : Pairs (fun (q : Expr × Expr) (g : Formula) => g.Sat (AtomSat M ι (M.constScope ι Γ) defs) b ↔
          (M.tden (M.constScope ι (vals ρ) ++ ρ0) (envScope ρ τw) q.2 b ↔ pos = true)) arms fs :=
        pairs_mono (pairs_of_mapM (fun _ _ h => h) hfs) fun q hq g hg =>
          toLtl_tden ρ pos q.2 depth hg (List.all_eq_true.1 harms ⟨q, hq⟩ (List.mem_attach _ _)) hρ hk
            (fun y hy hl hm => hmem y hy hl q hq hm) b
      have hG : ∀ (p : Bool), ∀ q ∈ arms, (leaf (tie Oracle.exec w n) ρ p q.1).Sat (AtomSat M ι (M.constScope ι Γ) defs) b ↔
          (M.atom (M.constScope ι (vals ρ) ++ ρ0) q.1 b ↔ p = true) :=
        fun p q hq => leaf_tden hM hι mo hw hwd hwv hρ (hg q hq) b
      rw [Model.tden]
      simp only [htem, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [tdenArms_eq, tdenOther_eq, caseSat_iff]
      cases other with
      | none =>
        simp only [pure, Except.pure, bind, Except.bind, Except.ok.injEq] at h; subst h
        rw [caseFormula_sat (G := fun p => M.atom (M.constScope ι (vals ρ) ++ ρ0) p b)
          (A := fun e => M.tden (M.constScope ι (vals ρ) ++ ρ0) (envScope ρ τw) e b) (O := False) pos
          (by cases pos <;> simp [Ltl.Sat]) hp hG, caseOneO_iff]
        simp
      | some e =>
        obtain ⟨o, ho, h⟩ := bind_ok h
        simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
        have hO := toLtl_tden ρ pos e depth ho hother hρ hk
          (fun y hy hl hm => hT y hy hl (.other hm)) b
        rw [caseFormula_sat (G := fun p => M.atom (M.constScope ι (vals ρ) ++ ρ0) p b)
          (A := fun e => M.tden (M.constScope ι (vals ρ) ++ ρ0) (envScope ρ τw) e b)
          (O := M.tden (M.constScope ι (vals ρ) ++ ρ0) (envScope ρ τw) e b) pos hO hp hG, caseOneO_iff]
        simp only [Option.map_some, Option.some.injEq, exists_eq_left']
  · -- LET of a constant
    next x ps d body =>
    simp only [Bool.and_eq_true] at hb
    obtain ⟨⟨hps, hq⟩, hb⟩ := hb
    cases ps with
    | cons => simp at hps
    | nil =>
    split at hb
    · next v hv =>
      simp only [Bool.and_eq_true] at hb
      obtain ⟨⟨hf, hvx⟩, hb⟩ := hb
      simp only [List.isEmpty_nil, ↓reduceIte, hv] at h
      have hden := fold_den hM hι mo hw hwd hwv hρ (foldDef_expr hv) hf
      have hq' : tem (envScope ρ τw) d = false := quiet_sound hMb hq
      rw [Model.tden]
      simp only [htem, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil, Model.entry, hq', hden]
      exact toLtl_tden ((x, .val v) :: ρ) pos body depth h hb (by rw [valsOk?_cons, hvx, hρ]; rfl) hk
        (fun y hy hl hm => by
          have hne : y ≠ x := by rintro rfl; simp [List.lookup] at hl
          have hl' : ρ.lookup y = none := by simpa [List.lookup, beq_false_of_ne hne] using hl
          exact hT y hy hl' (.letBody hne hm)) b
    · simp at hb
  · -- \A over a set
    next x s body =>
    simp only [Bool.and_eq_true] at hb
    obtain ⟨hany, hb⟩ := hb
    obtain ⟨V, hV, h⟩ := bind_ok h
    obtain ⟨vs, hvs, h⟩ := bind_ok h
    obtain ⟨parts, hparts, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    obtain rfl : V = .set vs := by
      cases V <;> simp_all [asSet, unknown, throw, throwThe, MonadExceptOf.throw, pure, Except.pure]
    rw [hV] at hb
    simp only [Bool.and_eq_true, List.all_eq_true] at hb
    obtain ⟨hf, hall⟩ := hb
    have hden := fold_den hM hι mo hw hwd hwv hρ hV hf
    have hp : Pairs (fun v (g : Formula) => g.Sat (AtomSat M ι (M.constScope ι Γ) defs) b ↔
        (M.tden ((x, .exp fun _ => M.ofVal ι v) :: (M.constScope ι (vals ρ) ++ ρ0)) ((x, none) :: envScope ρ τw)
          body b ↔ pos = true)) vs parts :=
      pairs_mono (pairs_of_mapM (fun _ _ h => h) hparts) fun v hv g hg => by
        have hbv := hall v hv
        exact toLtl_tden ((x, .val v) :: ρ) pos body depth hg hbv.2 (by rw [valsOk?_cons, hbv.1, hρ]; rfl) hk
          (fun y hy hl hm => by
            have hne : y ≠ x := by rintro rfl; simp [List.lookup] at hl
            have hl' : ρ.lookup y = none := by simpa [List.lookup, beq_false_of_ne hne] using hl
            exact hT y hy hl' (.bindBody hne hm)) b
    have hs : s ≠ .name "$any" := by rintro rfl; simp [bounded] at hany
    rw [Model.tden]
    simp only [htem, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Model.inBound, hs, false_or, hden, ofVal_set,
      holds_mem_enum hM, List.mem_map]
    cases pos
    · simp only [show (true == false) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      rw [pairs_foldl_disj hp]
      simp [Ltl.Sat]
    · simp only [show (true == true) = true from rfl, ↓reduceIte]
      rw [pairs_foldl_conj hp]
      simp [Ltl.Sat]
  · -- \E over a set
    next x s body =>
    simp only [Bool.and_eq_true] at hb
    obtain ⟨hany, hb⟩ := hb
    obtain ⟨V, hV, h⟩ := bind_ok h
    obtain ⟨vs, hvs, h⟩ := bind_ok h
    obtain ⟨parts, hparts, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    obtain rfl : V = .set vs := by
      cases V <;> simp_all [asSet, unknown, throw, throwThe, MonadExceptOf.throw, pure, Except.pure]
    rw [hV] at hb
    simp only [Bool.and_eq_true, List.all_eq_true] at hb
    obtain ⟨hf, hall⟩ := hb
    have hden := fold_den hM hι mo hw hwd hwv hρ hV hf
    have hp : Pairs (fun v (g : Formula) => g.Sat (AtomSat M ι (M.constScope ι Γ) defs) b ↔
        (M.tden ((x, .exp fun _ => M.ofVal ι v) :: (M.constScope ι (vals ρ) ++ ρ0)) ((x, none) :: envScope ρ τw)
          body b ↔ pos = true)) vs parts :=
      pairs_mono (pairs_of_mapM (fun _ _ h => h) hparts) fun v hv g hg => by
        have hbv := hall v hv
        exact toLtl_tden ((x, .val v) :: ρ) pos body depth hg hbv.2 (by rw [valsOk?_cons, hbv.1, hρ]; rfl) hk
          (fun y hy hl hm => by
            have hne : y ≠ x := by rintro rfl; simp [List.lookup] at hl
            have hl' : ρ.lookup y = none := by simpa [List.lookup, beq_false_of_ne hne] using hl
            exact hT y hy hl' (.bindBody hne hm)) b
    have hs : s ≠ .name "$any" := by rintro rfl; simp [bounded] at hany
    rw [Model.tden]
    simp only [htem, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Model.inBound, hs, false_or, hden, ofVal_set,
      holds_mem_enum hM, List.mem_map]
    cases pos
    · simp only [show (false == false) = true from rfl, ↓reduceIte]
      rw [pairs_foldl_conj hp]
      simp [Ltl.Sat]
    · simp only [show (false == true) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      rw [pairs_foldl_disj hp]
      simp [Ltl.Sat]
      exact ⟨fun ⟨v, hv, h⟩ => ⟨_, ⟨v, hv, rfl⟩, h⟩, fun ⟨_, ⟨v, hv, rfl⟩, h⟩ => ⟨v, hv, h⟩⟩
  · -- a definition's name
    next x =>
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hb
    obtain ⟨⟨hTx, hx⟩, hb⟩ := hb
    split at h
    · next d ρ' hl =>
      rw [hl] at hb
      cases ρ' with
      | cons => simp at hb
      | nil =>
        simp only at hb
        have hm : (x, [], d) ∈ defs := by
          simp only [Ctx.lookup, hx, tie_w] at hl; rw [hwd] at hl; exact world_expr hl
        obtain ⟨sc, -, -, hent, hmen, hsc⟩ := hk
        have hfl : tflag τw x = true := hT x hTx hx .name
        have he := hent x [] d hm hTx hfl
        have ht' : tem (sc x) d = true := by
          unfold tflag at hfl; rw [he] at hfl; revert hfl; simp only [Model.entry]; split <;> simp_all
        have hn : M.tden (M.constScope ι (vals ρ) ++ ρ0) (envScope ρ τw) (.name x) b ↔ M.tden ρ0 (sc x) d b := by
          rw [Model.tden, envScope_lookup hx, he]; simp only [Model.entry, ht', ↓reduceIte]
        rw [hn]
        exact toLtl_tden [] pos d (depth + 1) h hb rfl (hsc x [] d hm hTx hfl)
          (fun y hy _ hm' => hmen x [] d hm hTx hfl y hy (by simp) hm') b
    · next d ρ' hl => rw [hl] at hb; simp at hb
    · simp [unknown, throw, throwThe, MonadExceptOf.throw] at h
  · -- an operator's definition applied
    next o args h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
    split at hb
    all_goals try (exfalso; first
      | (obtain ⟨rfl, rfl⟩ := Expr.op.inj ‹Expr.op o args = Expr.op _ _›
         first
         | exact h1 _ rfl rfl
         | exact h2 _ _ rfl rfl
         | exact h3 _ _ rfl rfl
         | exact h4 _ _ rfl rfl
         | exact h5 _ _ rfl rfl
         | exact h6 _ rfl rfl
         | exact h7 _ rfl rfl
         | exact h8 _ _ rfl rfl
         | exact h9 _ _ rfl rfl
         | exact h10 _ _ rfl rfl
         | exact h11 _ _ _ rfl rfl)
      | exact Expr.noConfusion ‹Expr.op o args = _›)
    · next f' args' _ _ _ _ _ _ _ _ _ _ _ heq =>
      obtain ⟨rfl, rfl⟩ := Expr.op.inj heq
      simp only [Bool.and_eq_true] at hb
      obtain ⟨hTf, hb⟩ := hb
      simp only [Option.isNone_iff_eq_none] at hop
      split at h
      · next ps body ρ' hl =>
        rw [hl] at hb
        cases ρ' with
        | cons => simp at hb
        | nil =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hb
          obtain ⟨⟨⟨⟨⟨ha, hq⟩, hf⟩, hlen⟩, hv⟩, hb⟩ := hb
          split at h
          · next hne => simp [hlen] at hne
          rw [List.append_nil] at h
          obtain ⟨hm, hps⟩ : (o, ps, body) ∈ defs ∧ ps ≠ [] := by
            simp only [Ctx.lookup, hop, tie_w] at hl; rw [hwd] at hl; exact world_op hl
          obtain ⟨sc, -, -, hent, hmen, hsc⟩ := hk
          have hfl : tflag τw o = true := hT o hTf hop .op
          have he := hent o ps body hm hTf hfl
          let ts := args.map fun e => M.targ (M.constScope ι (vals ρ) ++ ρ0) (envScope ρ τw) e
            (M.tden (M.constScope ι (vals ρ) ++ ρ0) (envScope ρ τw) e) (fun ρ τ => M.tdenLam ρ τ e)
          obtain ⟨k, t, het, hta⟩ := M.entry_apply (ρ := ρ0) (τ := sc o) (d := body) hps
            (M.denArgs (M.constScope ι (vals ρ) ++ ρ0) args) ts b
          have hlk : (envScope ρ τw).lookup o = some (some (k, t)) := by rw [envScope_lookup hop, he, het]
          have hts : bindTemporal ps ts = ps.map ((·, none)) := by
            refine bindTemporal_none ps ts (by simp [ts, hlen]) fun t ht => ?_
            obtain ⟨a, ha', rfl⟩ := List.mem_map.1 ht
            have hoka := List.all_eq_true.1 ha a ha'
            refine targ_none (quiet_sound hMb (quietList_mem hq a ha')) (fun ps body e => by
              subst e; simp [argOk?] at hoka) (fun g e => ?_)
            subst e
            simp only [argOk?, Option.isSome_iff_exists] at hoka
            obtain ⟨d, hd⟩ := hoka
            exact vals_lookup (M := M) (ι := ι) (r := ρ0) hρ hd
          rw [tden_entry M htem hlk b, hta, args_den hM hι mo hw hwd hwv hρ hlen ha hf, hts]
          have hen : envScope (ps.zip (args.map (foldDef (tie Oracle.exec w n) ∘ (tie Oracle.exec w n).arg ρ)))
              (sc o) = ps.map ((·, none)) ++ sc o := by
            unfold envScope; rw [zip_none (by simp [hlen])]
          rw [← hen]
          exact toLtl_tden _ pos body (depth + 1) h hb hv (hsc o ps body hm hTf hfl)
            (fun y hy hl' hm' => hmen o ps body hm hTf hfl y hy (zip_lookup_none (by simp [hlen]) hl') hm') b
      · simp [unknown, throw, throwThe, MonadExceptOf.throw] at h
    · simp at hb
  · simp [unknown, throw, throwThe, MonadExceptOf.throw] at h
termination_by (1001 - depth, sizeOf e)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (subst_vars; first | (apply Prod.Lex.right; assumption) | (apply Prod.Lex.right; split <;> simp <;> omega) |
        (apply Prod.Lex.right; simp; omega) |
        (apply Prod.Lex.right; have := List.sizeOf_lt_of_mem hq; have := pair_snd_lt q; simp at *; omega))

end Bridge

/-! ## The temporal scope of a module's definitions -/

section World
variable {U : Type u} (M : Model U) (ρ0 : Scope U)

/-- A temporal scope `tscopeOf` makes of the definitions `pre`, run by
run: a definition of a run that applies none of the run's its entry in
the scope of those before it; a run that may apply itself, of `P` all,
any entries of its names. -/
inductive TBuilt (P : _root_.String × List _root_.String × Expr → Prop) :
    List (_root_.String × List _root_.String × Expr) → TScope U → Prop
  | nil : TBuilt P [] []
  | flat {pre τ} (q : _root_.String × List _root_.String × Expr) : TBuilt P pre τ →
      TBuilt P (pre ++ [q]) ((q.1, M.entry ρ0 τ q.2.1 q.2.2 fun ρ τ => M.tden ρ τ q.2.2) :: τ)
  | knot {pre τ} (g : List (_root_.String × List _root_.String × Expr)) (blk : TScope U) : TBuilt P pre τ →
      (∀ q ∈ g, P q) → blk.map (·.1) = (g.map (·.1)).reverse → TBuilt P (pre ++ g) (blk ++ τ)

theorem trunMean_names (τ τr : TScope U) (g : List (_root_.String × List _root_.String × Expr)) :
    (M.trunMean ρ0 τ g τr).map (·.1) = (g.map (·.1)).reverse := by
  suffices h : ∀ acc : TScope U, (g.foldl (fun acc (q : _root_.String × List _root_.String × Expr) =>
      (q.1, M.entry ρ0 (τr ++ acc ++ τ) q.2.1 q.2.2 fun ρ τ => M.tden ρ τ q.2.2) :: acc) acc).map (·.1) =
      (g.map (·.1)).reverse ++ acc.map (·.1) by unfold trunMean; simpa using h []
  induction g with
  | nil => intro acc; rfl
  | cons q g ih => intro acc; rw [List.foldl_cons, ih]; simp

omit M ρ0 in
theorem treadOff_names (H : _root_.Nat × List (Arg U) × List (TArg U) × Behavior U → Prop) :
    ∀ (i : _root_.Nat) (ks : List (_root_.String × Bool)), (Model.treadOff H i ks).map (·.1) = ks.map (·.1)
  | _, [] => rfl
  | i, (x, k) :: ks => by rw [Model.treadOff, List.map_cons, treadOff_names H (i + 1) ks]; rfl

omit M ρ0 in
theorem tkinds_names (mean : TScope U → TScope U) (hm : ∀ τr, (mean τr).map (·.1) = (mean []).map (·.1)) :
    (Model.tkinds mean).map (·.1) = (mean []).map (·.1) := by
  unfold Model.tkinds
  generalize List.range ((mean []).length + 1) = l
  suffices ∀ ks : List (_root_.String × Bool), ks.map (·.1) = (mean []).map (·.1) →
      (l.foldl (fun ks _ => (mean (Model.treadOff (fun _ => False) 0 ks)).map fun (x, t) =>
        (x, match t with
          | some (true, _) => true
          | _ => false)) ks).map (·.1) = (mean []).map (·.1) from this _ (by simp)
  induction l with
  | nil => intro ks h; exact h
  | cons _ l ih => intro ks _; rw [List.foldl_cons]; exact ih _ (by rw [List.map_map, ← hm _]; rfl)

/-- The entries of a run that applies none of its own definitions: each
in the scope of those before it. -/
theorem tbuilt_flat {P} {τ : TScope U} :
    ∀ (g : List (_root_.String × List _root_.String × Expr)) (pre : List (_root_.String × List _root_.String × Expr))
      (acc : TScope U), TBuilt M ρ0 P pre (acc ++ τ) →
      TBuilt M ρ0 P (pre ++ g) (g.foldl (fun acc (q : _root_.String × List _root_.String × Expr) =>
        (q.1, M.entry ρ0 ([] ++ acc ++ τ) q.2.1 q.2.2 fun ρ τ => M.tden ρ τ q.2.2) :: acc) acc ++ τ)
  | [], pre, acc, h => by simpa using h
  | q :: g, pre, acc, h => by
    rw [List.foldl_cons, show pre ++ q :: g = (pre ++ [q]) ++ g by simp]
    exact tbuilt_flat g _ _ (.flat q h)

/-- `tscopeOf` makes a `TBuilt` scope, its runs that may apply
themselves of `P`. -/
theorem tscopeOf_built {P} (defs : List (_root_.String × List _root_.String × Expr))
    (hP : ∀ g ∈ runsBy (fun q : _root_.String × List _root_.String × Expr => [q.1]) Uses defs,
      (∃ q ∈ g, ∃ y ∈ g.map (·.1), Uses y q) → ∀ q ∈ g, P q) :
    TBuilt M ρ0 P defs (M.tscopeOf ρ0 defs) := by
  unfold tscopeOf
  conv => lhs; rw [← runsBy_flatten (fun q : _root_.String × List _root_.String × Expr => [q.1]) Uses defs]
  generalize runsBy (fun q : _root_.String × List _root_.String × Expr => [q.1]) Uses defs = rs at hP
  suffices ∀ (rs : List (List (_root_.String × List _root_.String × Expr))) pre τ, TBuilt M ρ0 P pre τ →
      (∀ g ∈ rs, (∃ q ∈ g, ∃ y ∈ g.map (·.1), Uses y q) → ∀ q ∈ g, P q) →
      TBuilt M ρ0 P (pre ++ rs.flatten) (rs.foldl (fun τ g =>
        @ite _ (∃ q ∈ g, ∃ y ∈ g.map (·.1), Uses y q) (Classical.propDecidable _)
          (tknot (M.trunMean ρ0 τ g)) (M.trunMean ρ0 τ g []) ++ τ) τ) from this rs [] [] .nil hP
  intro rs
  induction rs with
  | nil => intro pre τ h _; simpa using h
  | cons g rs ih =>
    intro pre τ h hP
    rw [List.foldl_cons, List.flatten_cons, ← List.append_assoc]
    refine ih _ _ ?_ fun g' hg' => hP g' (.tail _ hg')
    by_cases hc : ∃ q ∈ g, ∃ y ∈ g.map (·.1), Uses y q
    · rw [ite_pos hc]
      refine .knot g _ h (hP g (.head _) hc) ?_
      unfold tknot
      rw [treadOff_names, tkinds_names _ fun τr => by rw [trunMean_names, trunMean_names], trunMean_names]
    · rw [ite_neg hc]
      exact tbuilt_flat M ρ0 g pre [] (by simpa using h)

theorem tbuilt_names {P} {pre} {τ : TScope U} (h : TBuilt M ρ0 P pre τ) : τ.map (·.1) = (pre.map (·.1)).reverse := by
  induction h with
  | nil => rfl
  | flat q _ ih => simp [ih]
  | knot g blk _ _ hb ih => simp [hb, ih]

end World

/-! ## What the checker finds of the module's definitions -/

section WorldCheck
variable (P : _root_.String → Bool)

/-- Of a definition, in the order of the module's, `st` those before it
found temporal and those found quiet: it too, if `temW?` or `quiet?`
finds it so; an operator of `P` (one that may apply itself) neither. -/
def worldStep (D : List _root_.String) (st : List _root_.String × List _root_.String)
    (q : _root_.String × List _root_.String × Expr) : List _root_.String × List _root_.String :=
  if !q.2.1.isEmpty && P q.1 then st else
  (if temW? (fun y => st.1.contains y && !q.2.1.contains y) q.2.2 then q.1 :: st.1 else st.1,
   if quiet? (fun y => D.contains y && !st.2.contains y) q.2.2 then q.1 :: st.2 else st.2)

/-- The definitions found temporal, and those found quiet. -/
def worldKinds (defs : List (_root_.String × List _root_.String × Expr)) : List _root_.String × List _root_.String :=
  defs.foldl (worldStep P (defs.map (·.1))) ([], [])

/-- Each definition found temporal uses only those of `Ts` before it. -/
def orderOk? (Ts : List _root_.String) : List _root_.String → List (_root_.String × List _root_.String × Expr) → Bool
  | _, [] => true
  | seen, (y, ps, d) :: rest =>
    (!Ts.contains y || Ts.all fun z => !mentions? z d || ps.contains z || seen.contains z) && orderOk? Ts (y :: seen) rest

/-- Whether the checker's kinds of the module's definitions are what
`tscopeOf` gives them: no definition is a connective, and each found
temporal uses only those found temporal before it. -/
def worldOk? (defs : List (_root_.String × List _root_.String × Expr)) : Bool :=
  connectives.all (fun o => !(defs.map (·.1)).contains o) && orderOk? (worldKinds P defs).1 [] defs

theorem worldStep_sub {D st q} : (∀ z ∈ (worldStep P D st q).1, z = q.1 ∨ z ∈ st.1) ∧
    ∀ z ∈ (worldStep P D st q).2, z = q.1 ∨ z ∈ st.2 := by
  unfold worldStep
  split
  · exact ⟨fun z h => .inr h, fun z h => .inr h⟩
  · constructor <;> intro z h <;> (dsimp only at h; split at h <;> simp_all)

theorem worldKinds_keep {D} {y : _root_.String} : ∀ (l : List (_root_.String × List _root_.String × Expr)) st,
    y ∉ l.map (·.1) → (y ∈ (l.foldl (worldStep P D) st).1 ↔ y ∈ st.1) ∧ (y ∈ (l.foldl (worldStep P D) st).2 ↔ y ∈ st.2)
  | [], _, _ => ⟨Iff.rfl, Iff.rfl⟩
  | q :: l, st, hy => by
    rw [List.foldl_cons]
    have hq : y ≠ q.1 := fun e => hy (e ▸ .head _)
    obtain ⟨h1, h2⟩ := worldKinds_keep l (worldStep P D st q) fun h => hy (.tail _ h)
    rw [h1, h2]
    obtain ⟨s1, s2⟩ := worldStep_sub P (D := D) (st := st) (q := q)
    refine ⟨⟨fun h => (s1 y h).resolve_left hq, fun h => ?_⟩, ⟨fun h => (s2 y h).resolve_left hq, fun h => ?_⟩⟩ <;>
      (unfold worldStep; split; · exact h
       dsimp only; split <;> simp [h])

theorem orderOk?_at {Ts : List _root_.String} : ∀ {seen : List _root_.String} {l1 l2 : List (_root_.String × List _root_.String × Expr)}
    {q : _root_.String × List _root_.String × Expr}, orderOk? Ts seen (l1 ++ q :: l2) = true → q.1 ∈ Ts →
      ∀ z ∈ Ts, Mentions z q.2.2 → z ∈ q.2.1 ∨ z ∈ seen ∨ z ∈ l1.map (·.1)
  | seen, [], l2, (y, ps, d), h, hq, z, hz, hm => by
    simp only [List.nil_append, orderOk?, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      List.all_eq_true] at h
    rcases h.1 with h1 | h1
    · simp_all
    · rcases h1 z hz with (h2 | h2) | h2
      · rw [Model.mentions?_complete hm] at h2; cases h2
      · simp_all
      · simp_all
  | seen, p :: l1, l2, q, h, hq, z, hz, hm => by
    rw [List.cons_append, orderOk?] at h
    simp only [Bool.and_eq_true] at h
    rcases orderOk?_at h.2 hq z hz hm with h1 | h1 | h1
    · exact .inl h1
    · rcases List.mem_cons.1 h1 with rfl | h1
      · exact .inr (.inr (.head _))
      · exact .inr (.inl h1)
    · exact .inr (.inr (.tail _ h1))

theorem worldStep_skip {D} : ∀ (g : List (_root_.String × List _root_.String × Expr)) st,
    (∀ q ∈ g, q.2.1 ≠ [] ∧ P q.1 = true) → g.foldl (worldStep P D) st = st
  | [], _, _ => rfl
  | q :: g, st, h => by
    rw [List.foldl_cons]
    have hq : (!q.2.1.isEmpty && P q.1) = true := by
      obtain ⟨h1, h2⟩ := h q (.head _); simp [h2, h1]
    rw [show worldStep P D st q = st by simp only [worldStep, hq, ↓reduceIte]]
    exact worldStep_skip g st fun q' h' => h q' (.tail _ h')

/-- The kinds the checker finds of a name of the definitions before `rest`
are those it found when it had read them. -/
theorem worldKinds_pre {defs pre rest : List (_root_.String × List _root_.String × Expr)} (e : pre ++ rest = defs)
    {z : _root_.String} (hz : z ∉ rest.map (·.1)) :
    (z ∈ (worldKinds P defs).1 ↔ z ∈ (pre.foldl (worldStep P (defs.map (·.1))) ([], [])).1) ∧
    (z ∈ (worldKinds P defs).2 ↔ z ∈ (pre.foldl (worldStep P (defs.map (·.1))) ([], [])).2) := by
  subst e; unfold worldKinds; rw [List.foldl_append]; exact worldKinds_keep P rest _ hz

end WorldCheck

theorem lookup_none_of {α} {l : List (_root_.String × α)} {y : _root_.String} (h : y ∉ l.map (·.1)) : l.lookup y = none := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have : y ≠ p.1 := fun e => h (e ▸ .head _)
    simp only [List.lookup, beq_false_of_ne this]
    exact ih fun h' => h (.tail _ h')

theorem tflag_append {U : Type u} {l τ : TScope U} {y : _root_.String} (h : y ∉ l.map (·.1)) :
    tflag (l ++ τ) y = tflag τ y := by
  unfold tflag; rw [lookup_append_none (lookup_none_of h)]

/-- An entry's flag: whether its body is temporal, its parameters given
no temporal formula. -/
theorem entry_flag {U : Type u} (M : Model U) {ρ : Scope U} {τ τ' : TScope U} {x : _root_.String}
    {ps : List _root_.String} {d : Expr} {r : Scope U → TScope U → TProp U} :
    tflag ((x, M.entry ρ τ ps d r) :: τ') x = tem (ps.map ((·, none)) ++ τ) d := by
  cases ps with
  | nil => simp only [tflag, List.lookup, beq_self_eq_true, Model.entry, List.map_nil, List.nil_append]; split <;> simp_all
  | cons p ps => simp only [tflag, List.lookup, beq_self_eq_true, Model.entry]; split <;> simp_all

theorem mem_name_nodup {α β} {l : List (α × β)} [DecidableEq α] (hn : (l.map (·.1)).Nodup) {p q : α × β}
    (hp : p ∈ l) (hq : q ∈ l) (h : p.1 = q.1) : p = q := by
  induction l with
  | nil => cases hp
  | cons r l ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 hp with e1 | hp' <;> rcases List.mem_cons.1 hq with e2 | hq'
    · rw [e1, e2]
    · subst e1; exact absurd (by rw [h]; exact List.mem_map.2 ⟨q, hq', rfl⟩) hn.1
    · subst e2; exact absurd (by rw [← h]; exact List.mem_map.2 ⟨p, hp', rfl⟩) hn.1
    · exact ih hn.2 hp' hq'

section WorldScope
variable {U : Type u} (M : Model U) (ρ0 : Scope U) {P : _root_.String → Bool}
  {defs : List (_root_.String × List _root_.String × Expr)}

include M ρ0 in
/-- What the checker finds of the definitions before `rest`, and the scope
`tscopeOf` makes of them: a `WScope` of the kinds it finds. -/
theorem tbuilt_wscope (hn : (defs.map (·.1)).Nodup) (hwo : worldOk? P defs = true) {pre : List (_root_.String × List _root_.String × Expr)}
    {τ : TScope U} (h : TBuilt M ρ0 (fun q => q.2.1 ≠ [] ∧ P q.1 = true) pre τ) :
    ∀ rest, pre ++ rest = defs →
    (∀ z ∈ (pre.foldl (worldStep P (defs.map (·.1))) ([], [])).1, z ∈ pre.map (·.1) ∧ tflag τ z = true) ∧
    (∀ z ∈ (pre.foldl (worldStep P (defs.map (·.1))) ([], [])).2, z ∈ pre.map (·.1)) ∧
    WScope M ρ0 defs (fun y => (worldKinds P defs).1.contains y)
      (fun y => (defs.map (·.1)).contains y && !(worldKinds P defs).2.contains y) τ := by
  have hcn : ∀ o ∈ connectives, o ∉ defs.map (·.1) := fun o ho => by
    unfold worldOk? at hwo; simp only [Bool.and_eq_true, List.all_eq_true] at hwo
    simpa using hwo.1 o ho
  have hord := by unfold worldOk? at hwo; simp only [Bool.and_eq_true] at hwo; exact hwo.2
  induction h with
  | nil =>
    intro rest _
    refine ⟨fun z h => by simp at h, fun z h => by simp at h, .mk (fun _ => []) ?_ ?_ ?_ ?_ ?_⟩ <;> simp [tflag]
  | @flat pre τ q hpre ih =>
    intro rest e
    obtain ⟨h1, h2, hW⟩ := ih (q :: rest) (by rw [← e]; simp)
    have hW0 := hW
    obtain ⟨sc, hq, hc, he, hm, hs⟩ := hW
    have hnd : (pre.map (·.1) ++ q.1 :: rest.map (·.1)).Nodup := by rw [← e] at hn; simpa using hn
    have hqpre : q.1 ∉ pre.map (·.1) := fun h => (List.nodup_append.1 hnd).2.2 _ h _ (.head _) rfl
    have hqrest : q.1 ∉ rest.map (·.1) := ((List.nodup_append.1 hnd).2.1 |> List.nodup_cons.1).1
    have hpr : ∀ z ∈ pre.map (·.1), z ∉ rest.map (·.1) := fun z hz hr =>
      (List.nodup_append.1 hnd).2.2 _ hz _ (.tail _ hr) rfl
    have hqd : q ∈ defs := by rw [← e]; simp
    generalize hst : pre.foldl (worldStep P (defs.map (·.1))) ([], []) = st at h1 h2
    have hst' : (pre ++ [q]).foldl (worldStep P (defs.map (·.1))) ([], []) = worldStep P (defs.map (·.1)) st q := by
      rw [List.foldl_append, hst]; rfl
    have hfin : ∀ z, z ∉ rest.map (·.1) →
        (z ∈ (worldKinds P defs).1 ↔ z ∈ (worldStep P (defs.map (·.1)) st q).1) ∧
        (z ∈ (worldKinds P defs).2 ↔ z ∈ (worldStep P (defs.map (·.1)) st q).2) := by
      intro z hz; unfold worldKinds
      rw [show defs.foldl (worldStep P (defs.map (·.1))) ([], []) =
          rest.foldl (worldStep P (defs.map (·.1))) ((pre ++ [q]).foldl (worldStep P (defs.map (·.1))) ([], [])) by
        rw [← List.foldl_append]; congr 1; rw [← e], hst']
      exact worldKinds_keep P rest _ hz
    have hτn := tbuilt_names M ρ0 hpre
    -- what the step finds of `q`
    have htq : q.1 ∈ (worldStep P (defs.map (·.1)) st q).1 → tem (q.2.1.map ((·, none)) ++ τ) q.2.2 = true := by
      intro hq1
      unfold worldStep at hq1
      split at hq1
      · exact absurd (h1 q.1 hq1).1 hqpre
      · dsimp only at hq1
        split at hq1
        · next hw =>
          refine temW_sound (fun y hy hm' => ?_) hw
          simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hy
          rw [tflag_params (by simpa using hy.2)]; exact (h1 y hy.1).2
        · exact absurd (h1 q.1 hq1).1 hqpre
    have hqq : q.1 ∈ (worldStep P (defs.map (·.1)) st q).2 → tem (q.2.1.map ((·, none)) ++ τ) q.2.2 = false := by
      intro hq1
      unfold worldStep at hq1
      split at hq1
      · exact absurd (h2 q.1 hq1) hqpre
      · dsimp only at hq1
        split at hq1
        · next hw =>
          refine quiet_sound (fun y hy => ?_) hw
          have hy' := tflag_params_none hy
          have hyp : y ∈ pre.map (·.1) := by
            have : (τ.lookup y).isSome := by unfold tflag at hy'; split at hy' <;> simp_all
            obtain ⟨_, hl⟩ := Option.isSome_iff_exists.1 this
            have : y ∈ τ.map (·.1) := List.mem_map.2 ⟨(y, _), mem_of_lookup hl, rfl⟩
            rw [hτn] at this; simpa using this
          have := hq y hy'
          simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem] at this ⊢
          refine ⟨this.1, ?_⟩
          have hk := (hfin y (hpr y hyp)).2
          have hkeep := (worldKinds_keep P (D := defs.map (·.1)) (y := y) [q] st (by
            simp only [List.map_cons, List.map_nil, List.mem_singleton]; intro h; exact hqpre (by rw [← h]; exact hyp))).2
          rw [List.foldl_cons, List.foldl_nil] at hkeep
          simpa [← hkeep, ← hk] using this.2
        · exact absurd (h2 q.1 hq1) hqpre
    have hpk : ∀ y ∈ pre.map (·.1), (y ∈ (worldKinds P defs).1 ↔ y ∈ st.1) ∧ (y ∈ (worldKinds P defs).2 ↔ y ∈ st.2) :=
      fun y hy => by
        rw [← hst]
        refine worldKinds_pre P (pre := pre) (rest := q :: rest) (by rw [← e]; simp) ?_
        simp only [List.map_cons, List.mem_cons, not_or]
        exact ⟨fun h => hqpre (by rw [← h]; exact hy), hpr y hy⟩
    refine ⟨fun z hz => ?_, fun z hz => ?_, .mk (fun x => if x = q.1 then τ else sc x) ?_ ?_ ?_ ?_ ?_⟩
    · rw [hst'] at hz
      rcases (worldStep_sub P).1 z hz with rfl | hz'
      · exact ⟨by simp, by rw [entry_flag M]; exact htq hz⟩
      · obtain ⟨hz1, hz2⟩ := h1 z hz'
        have hne : z ≠ q.1 := fun e => hqpre (e ▸ hz1)
        exact ⟨by simp [hz1], by rw [tflag_cons_ne hne]; exact hz2⟩
    · rw [hst'] at hz
      rcases (worldStep_sub P).2 z hz with rfl | hz'
      · simp
      · simp [h2 z hz']
    · intro y hy
      by_cases hyq : y = q.1
      · subst hyq
        rw [entry_flag M] at hy
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem]
        refine ⟨List.mem_map.2 ⟨q, hqd, rfl⟩, ?_⟩
        cases hk : decide (q.1 ∈ (worldKinds P defs).2)
        · simpa using hk
        · have := hqq ((hfin q.1 hqrest).2.1 (by simpa using hk)); rw [this] at hy; cases hy
      · rw [tflag_cons_ne hyq] at hy; exact hq y hy
    · intro o ho
      have hne : o ≠ q.1 := by rintro rfl; exact hcn _ ho (List.mem_map.2 ⟨q, hqd, rfl⟩)
      simp only [List.lookup, beq_false_of_ne hne]; exact hc o ho
    · intro x ps d hx hT hf
      by_cases hxq : x = q.1
      · obtain rfl : (x, ps, d) = q := mem_name_nodup hn hx hqd hxq
        simp only [List.lookup, beq_self_eq_true, ↓reduceIte]
      · rw [tflag_cons_ne hxq] at hf
        simp only [List.lookup, beq_false_of_ne hxq, hxq, ↓reduceIte]
        exact he x ps d hx hT hf
    · intro x ps d hx hT hf y hy hyp hm'
      by_cases hxq : x = q.1
      · simp only [hxq, ↓reduceIte]
        obtain rfl : (x, ps, d) = q := mem_name_nodup hn hx hqd hxq
        have hord' : orderOk? (worldKinds P defs).1 [] (pre ++ (x, ps, d) :: rest) = true := by
          rw [show pre ++ (x, ps, d) :: rest = defs by rw [← e]; simp]; exact hord
        rcases orderOk?_at hord' (by simpa using hT) y (by simpa using hy) hm' with h | h | h
        · exact absurd h hyp
        · cases h
        · exact (h1 y ((hpk y h).1.1 (by simpa using hy))).2
      · simp only [hxq, ↓reduceIte]
        rw [tflag_cons_ne hxq] at hf
        exact hm x ps d hx hT hf y hy hyp hm'
    · intro x ps d hx hT hf
      by_cases hxq : x = q.1
      · simp only [hxq, ↓reduceIte]; exact hW0
      · simp only [hxq, ↓reduceIte]; rw [tflag_cons_ne hxq] at hf; exact hs x ps d hx hT hf
  | @knot pre τ g blk hpre hg hb ih =>
    intro rest e
    obtain ⟨h1, h2, hW⟩ := ih (g ++ rest) (by rw [← e]; simp)
    obtain ⟨sc, hq, hc, he, hm, hs⟩ := hW
    have hnd : (pre.map (·.1) ++ g.map (·.1) ++ rest.map (·.1)).Nodup := by rw [← e] at hn; simpa using hn
    have hgr : ∀ y ∈ g.map (·.1), y ∉ rest.map (·.1) := fun y hy hr =>
      (List.nodup_append.1 hnd).2.2 y (List.mem_append_right _ hy) y hr rfl
    have hpg : ∀ y ∈ g.map (·.1), y ∉ pre.map (·.1) := fun y hy hr =>
      (List.nodup_append.1 (List.nodup_append.1 hnd).1).2.2 y hr y hy rfl
    have hblk : ∀ y, y ∈ blk.map (·.1) ↔ y ∈ g.map (·.1) := by intro y; rw [hb]; simp
    have hskip : (pre ++ g).foldl (worldStep P (defs.map (·.1))) ([], []) =
        pre.foldl (worldStep P (defs.map (·.1))) ([], []) := by
      rw [List.foldl_append]; exact worldStep_skip P g _ hg
    have hgk : ∀ y ∈ g.map (·.1), y ∉ (worldKinds P defs).1 ∧ y ∉ (worldKinds P defs).2 := by
      intro y hy
      have hk := worldKinds_pre P (defs := defs) (pre := pre ++ g) (rest := rest) e (hgr y hy)
      rw [hskip] at hk
      exact ⟨fun h => hpg y hy (h1 y (hk.1.1 h)).1, fun h => hpg y hy (h2 y (hk.2.1 h))⟩
    have hTb : ∀ x, (worldKinds P defs).1.contains x = true → x ∉ blk.map (·.1) := fun x hx hb' =>
      (hgk x ((hblk x).1 hb')).1 (by simpa using hx)
    have hdefs : ∀ y ∈ g.map (·.1), y ∈ defs.map (·.1) := fun y hy => by rw [← e]; simp [hy]
    refine ⟨fun z hz => ?_, fun z hz => ?_, .mk sc (fun y hy => ?_) (fun o ho => ?_) (fun x ps d hx hT hf => ?_)
      (fun x ps d hx hT hf => hm x ps d hx hT (by rwa [tflag_append (hTb x hT)] at hf))
      (fun x ps d hx hT hf => hs x ps d hx hT (by rwa [tflag_append (hTb x hT)] at hf))⟩
    · rw [hskip] at hz
      obtain ⟨hz1, hz2⟩ := h1 z hz
      refine ⟨by simp [hz1], ?_⟩
      rw [tflag_append fun h => hpg z ((hblk z).1 h) hz1]; exact hz2
    · rw [hskip] at hz; simp [h2 z hz]
    · by_cases hyb : y ∈ blk.map (·.1)
      · have hyg := (hblk y).1 hyb
        simp [hdefs y hyg, (hgk y hyg).2]
      · rw [tflag_append hyb] at hy; exact hq y hy
    · rw [lookup_append_none (lookup_none_of fun h => hcn o ho (hdefs o ((hblk o).1 h)))]; exact hc o ho
    · rw [tflag_append (hTb x hT)] at hf
      rw [lookup_append_none (lookup_none_of (hTb x hT))]; exact he x ps d hx hT hf

/-- The temporal scope of a module's definitions is a `WScope` of the
kinds the checker finds of them, where `worldOk?` holds. -/
theorem tscopeOf_wscope {θ : Kinds} {Γ : List (_root_.String × Val)} {vars S Rs : List _root_.String}
    (mo : ModOk θ Γ defs vars S Rs) (hwo : worldOk? θ.recs defs = true) :
    WScope M ρ0 defs (fun y => (worldKinds θ.recs defs).1.contains y)
      (fun y => (defs.map (·.1)).contains y && !(worldKinds θ.recs defs).2.contains y) (M.tscopeOf ρ0 defs) ∧
    ∀ y, (worldKinds θ.recs defs).1.contains y = true → tflag (M.tscopeOf ρ0 defs) y = true := by
  have hr : runsBy (fun q : _root_.String × List _root_.String × Expr => [q.1]) Uses defs =
      runsBy (fun q : _root_.String × List _root_.String × Expr => [q.1]) (fun y q => Mentions y q.2.2) defs :=
    runsBy_congr _ fun u hu y hy =>
      ⟨fun h => h.1, fun h => ⟨h, fun hp => mo.hpa u hu y hp (by simpa using hy)⟩⟩
  have hP : ∀ g ∈ runsBy (fun q : _root_.String × List _root_.String × Expr => [q.1]) Uses defs,
      (∃ q ∈ g, ∃ y ∈ g.map (·.1), Uses y q) → ∀ q ∈ g, q.2.1 ≠ [] ∧ θ.recs q.1 = true := by
    intro g hg hc q hq
    rw [hr] at hg
    obtain ⟨q', hq', y, hy, hu⟩ := hc
    have := mo.hm g hg ⟨q', hq', y, by simpa using hy, hu.1⟩ q hq
    exact ⟨this.1, this.2.1⟩
  obtain ⟨h1, -, hW⟩ := tbuilt_wscope M ρ0 mo.hn hwo (tscopeOf_built M ρ0 defs hP) [] (by simp)
  exact ⟨hW, fun y hy => (h1 y (by simpa [worldKinds] using hy)).2⟩

end WorldScope

section Tsem
variable {U : Type u} {M : Model U} (hM : M.Axioms) {ι : _root_.String → U} (hι : M.Fresh ι)
  {θ : Kinds} {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
  {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) (hw : ∀ p ∈ Γ, M.Wf ι p.2)
  {w : World} (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x) (hwv : w.vars = vars)
  {n : _root_.Nat}

/-- Whether the bridge covers a module's formula `e`, read as `toLtl`
reads it of `pos`: the kinds of the definitions, and the formula. -/
def tsemOk? (c : Ctx) (θ : Kinds) (O Rs : List _root_.String) (defs : List (_root_.String × List _root_.String × Expr))
    (pos : Bool) (e : Expr) : Bool :=
  worldOk? θ.recs defs && bridgeOk? c θ O Rs (fun y => (worldKinds θ.recs defs).1.contains y)
    (fun y => (defs.map (·.1)).contains y && !(worldKinds θ.recs defs).2.contains y) [] pos e

include hM hι mo hw hwd hwv in
/-- The formula `toLtl` writes of a module's formula `e` (of `~e`, if not
`pos`), its atoms read as `atomIn` reads them, holds of a behavior just
where `tsem` says `e` holds (does not), where `tsemOk?` covers it.

Where `tsemOk?` does not, the bridge says nothing; it does not cover,
in a temporal formula, a `CASE` of several guards that are constants and
TRUE, or of none and no `OTHER`, a `LET`
with parameters or of a value that changes from moment to moment, a
quantifier over a set ref does not have whole and the same at every
moment, a formula `toLtl` nests deeper than 1000, one `temporal` cannot
read in its fuel (64), a temporal operator of `RECURSIVE` with
parameters, or an operator's argument that is temporal, an operator, or
a value that changes from moment to moment. -/
theorem toLtl_tsem {pos : Bool} {e : Expr} {f : Formula} (h : toLtl (tie Oracle.exec w n) [] pos e = .ok f)
    (hb : tsemOk? (tie Oracle.exec w n) θ (opsOf defs S) Rs defs pos e = true) (b : Behavior U) :
    f.Sat (AtomSat M ι (M.constScope ι Γ) defs) b ↔ (M.tsem (M.constScope ι Γ) defs e b ↔ pos = true) := by
  simp only [tsemOk?, Bool.and_eq_true] at hb
  obtain ⟨hW, hT⟩ := tscopeOf_wscope M (M.scopeRec (M.constScope ι Γ ++ M.preludeScope) defs) mo hb.1
  have := toLtl_tden hM hι mo hw hwd hwv [] pos e 0 h hb.2 (by simp [valsOk?]) hW (fun y hy _ _ => hT y hy) b
  simpa [envScope, vals, Model.constScope, Model.tsem] using this

end Tsem



/-! ## What `ref model` reports, over `tsem` -/

/-- A formula holds where each of its conjuncts does. -/
theorem sat_of_conjuncts {σ} {I : Expr × Env → σ → σ → Bool → Prop} {b : _root_.Nat → σ} :
    ∀ (f : Formula), (∀ g ∈ f.conjuncts, g.Sat I b) → f.Sat I b
  | .and f g, h => ⟨sat_of_conjuncts f fun x hx => h x (by simp [Ltl.conjuncts, hx]),
      sat_of_conjuncts g fun x hx => h x (by simp [Ltl.conjuncts, hx])⟩
  | .tt, _ => trivial
  | .atom .., h | .ff, h | .or .., h | .always _, h | .eventually _, h => h _ (by simp [Ltl.conjuncts])

/-- Of a `SPECIFICATION`, the model's initial atoms, actions and fairness
are the conjuncts of the formula `toLtl` writes of it. -/
theorem mkModel_spec {m cfg univ md s} (h : mkModel m cfg univ = .ok md) (hs : cfg.spec = some s) :
    ∃ F, toLtl md.c [] true (.name s) = .ok F ∧ md.init = F.conjuncts.filterMap Ltl.initPart ∧
      md.box = F.conjuncts.filterMap Ltl.boxPart ∧
      md.fairness = F.conjuncts.filter fun p => (Ltl.initPart p).isNone && (Ltl.boxPart p).isNone := by
  unfold mkModel at h
  simp only [bind, Except.bind, hs, pure, Except.pure] at h
  repeat (split at h <;> try contradiction)
  all_goals (try revert h; split <;> intro h <;> try contradiction)
  all_goals
    cases h
    exact ⟨_, ‹toLtl _ _ _ _ _ = _›, rfl, rfl, rfl⟩

/-- The model's initial atoms and actions have no `ENABLED` at their top,
so an atom of a formula reads them as the model's states do. -/
def initPlain? (md : Ref.Model) : Bool :=
  md.init.all (fun f => match f with
    | .atom (e, _) _ => enabledFree e
    | _ => true) && md.box.all fun a => enabledFree a.1

/-- Where `ref model` reports a property holds, of such a configuration,
and the checkers find the module, what `ref model` checks of it and the
atoms of the formula it searched for of `PropAtom`, and `tsemOk?` covers
the property: each behavior of the specification in a model of TLAPS's
axioms, where the constants are as ref has them and the fairness holds
(its atoms meaning what `atomIn` has them mean), satisfies the property
as `tsem` reads it. -/
theorem model_property_holds_tsem {θ : Kinds} {m : Module} {cfg : Config} (h3 : cfg.rows = [])
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true)
    {r} (h : md.check = .ok r) {x} (hx : (x, .ok true) ∈ r.properties) :
    ∃ e f, (x, e) ∈ md.properties ∧ toLtl md.c [] false e = .ok f ∧
      ((md.fairness.foldl .and f).All (fun a => valsOk? Rs a.2 = true ∧
          propAtomOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs m.vars
            (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) a.2 a.1 = true) →
      tsemOk? md.c θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) false e = true →
      ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      ∀ b : _root_.Nat → _root_.String → V, modelInit M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars md (b 0) →
      (∀ i, modelStep M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars md (b i) (b (i + 1))) →
      (∀ g ∈ md.fairness, g.Sat (AtomSat M ι (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order)) b) →
      M.tsem (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) e b) := by
  obtain ⟨e, f, hxe, hf, hn⟩ := model_property_holds_model h3 hsub hw hmd hord hok hspec h hx
  obtain ⟨w', n, hc, hv, -, hwd⟩ := model_world h3 hsub hw hmd hord
  refine ⟨e, f, hxe, hf, fun ha hb V M hM ι hι b hb0 hbs hfair => Classical.byContradiction fun ht =>
    hn ha V M hM ι hι b hb0 hbs ((foldl_and_sat _ _).2 ⟨?_, hfair⟩)⟩
  rw [hc] at hf hb
  exact (toLtl_tsem hM hι (modOk?_sound hok) ((modOk?_sound hok).wf hM hι) hwd hv hf hb b).2 (by simpa using ht)

/-- Where `ref model` reports a property holds, of a configuration with a
`SPECIFICATION` and as `model_property_holds_tsem` asks, and `tsemOk?`
covers the specification too: each behavior of the specification in a
model of TLAPS's axioms, where the constants are as ref has them and the
specification holds as `tsem` reads it, satisfies the property as `tsem`
reads it. -/
theorem model_property_holds_spec {θ : Kinds} {m : Module} {cfg : Config} (h3 : cfg.rows = [])
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true)
    {r} (h : md.check = .ok r) {x} (hx : (x, .ok true) ∈ r.properties) {s : _root_.String} (hs : cfg.spec = some s) :
    ∃ e f, (x, e) ∈ md.properties ∧ toLtl md.c [] false e = .ok f ∧
      ((md.fairness.foldl .and f).All (fun a => valsOk? Rs a.2 = true ∧
          propAtomOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs m.vars
            (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) a.2 a.1 = true) →
      tsemOk? md.c θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) false e = true →
      tsemOk? md.c θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) true (.name s) = true →
      ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      ∀ b : _root_.Nat → _root_.String → V, modelInit M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars md (b 0) →
      (∀ i, modelStep M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars md (b i) (b (i + 1))) →
      M.tsem (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) (.name s) b →
      M.tsem (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) e b) := by
  obtain ⟨e, f, hxe, hf, hn⟩ := model_property_holds_tsem h3 hsub hw hmd hord hok hspec h hx
  obtain ⟨w', n, hc, hv, -, hwd⟩ := model_world h3 hsub hw hmd hord
  obtain ⟨-, F, hF, hmem⟩ := mkModel_fairness hmd hs
  refine ⟨e, f, hxe, hf, fun ha hb hS V M hM ι hι b hb0 hbs hsb => hn ha hb V M hM ι hι b hb0 hbs fun g hg => ?_⟩
  rw [hc] at hF hS
  have hFs := (toLtl_tsem hM hι (modOk?_sound hok) ((modOk?_sound hok).wf hM hι) hwd hv hF hS b).2 (by simpa using hsb)
  exact conjuncts_sat F hFs g (hmem g hg)

/-- Where `ref model` reports a property violated, of such a
configuration with no constraints, and the checkers find the module,
what `ref model` checks of it and the atoms of the formula it searched
for of `PropAtom`, and `tsemOk?` covers the property: it has a lasso of
states that, in every model of TLAPS's axioms where the constants are as
ref has them, draws a behavior of the specification where the fairness
holds (its atoms meaning what `atomIn` has them mean) and the property,
as `tsem` reads it, does not. -/
theorem model_property_violated_tsem {θ : Kinds} {m : Module} {cfg : Config} (h3 : cfg.rows = [])
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true)
    {r} (h : md.check = .ok r) {x} (hcon : md.constraints = []) (hacon : md.actionConstraints = [])
    (hx : (x, .ok false) ∈ r.properties) :
    ∃ e f, (x, e) ∈ md.properties ∧ toLtl md.c [] false e = .ok f ∧
      ∃ (trace : List State) (j : _root_.Nat) (hj : j < trace.length),
      ((md.fairness.foldl .and f).All (fun a => valsOk? Rs a.2 = true ∧
          propAtomOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs m.vars
            (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) a.2 a.1 = true) →
      tsemOk? md.c θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) false e = true →
      ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      let b := fun i x => (((lasso trace j hj i).lookup x).map (M.ofVal ι)).getD M.default
      modelInit M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars md (b 0) ∧
      (∀ i, modelStep M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars md (b i) (b (i + 1))) ∧
      (∀ g ∈ md.fairness, g.Sat (AtomSat M ι (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order)) b) ∧
      ¬ M.tsem (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) e b) := by
  obtain ⟨e, f, hxe, hf, trace, j, hj, hn⟩ :=
    model_property_violated_model h3 hsub hw hmd hcon hacon hord hok hspec h hx
  obtain ⟨w', n, hc, hv, -, hwd⟩ := model_world h3 hsub hw hmd hord
  refine ⟨e, f, hxe, hf, trace, j, hj, fun ha hb V M hM ι hι => ?_⟩
  obtain ⟨h0, hs, hsat⟩ := hn ha V M hM ι hι
  rw [foldl_and_sat] at hsat
  refine ⟨h0, hs, hsat.2, fun ht => ?_⟩
  rw [hc] at hf hb
  have := (toLtl_tsem hM hι (modOk?_sound hok) ((modOk?_sound hok).wf hM hι) hwd hv hf hb _).1 hsat.1
  simp only [Bool.false_eq_true, iff_false] at this
  exact this ht

/-- `model_property_violated_tsem` of a `SPECIFICATION` `tsemOk?` covers
too, its initial atoms and actions not `ENABLED` at their top
(`initPlain?`): the lasso draws a behavior of the specification as
`tsem` reads it, of which the property, as `tsem` reads it, does not
hold. -/
theorem model_property_violated_spec {θ : Kinds} {m : Module} {cfg : Config} (h3 : cfg.rows = [])
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true)
    {r} (h : md.check = .ok r) {x} (hcon : md.constraints = []) (hacon : md.actionConstraints = [])
    (hx : (x, .ok false) ∈ r.properties) {s : _root_.String} (hs : cfg.spec = some s) :
    ∃ e f, (x, e) ∈ md.properties ∧ toLtl md.c [] false e = .ok f ∧
      ∃ (trace : List State) (j : _root_.Nat) (hj : j < trace.length),
      ((md.fairness.foldl .and f).All (fun a => valsOk? Rs a.2 = true ∧
          propAtomOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs m.vars
            (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) a.2 a.1 = true) →
      tsemOk? md.c θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) false e = true →
      tsemOk? md.c θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) true (.name s) = true → initPlain? md = true →
      ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      let b := fun i x => (((lasso trace j hj i).lookup x).map (M.ofVal ι)).getD M.default
      modelInit M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars md (b 0) ∧
      (∀ i, modelStep M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars md (b i) (b (i + 1))) ∧
      M.tsem (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) (.name s) b ∧
      ¬ M.tsem (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) e b) := by
  obtain ⟨w', n, hc, hv, -, hwd⟩ := model_world h3 hsub hw hmd hord
  obtain ⟨w₁, w'', -, hc'', hd'', hv'', -, hst, hen⟩ := mkModel_ctx hmd
  obtain rfl : w' = w'' := by simpa [tie_w] using congrArg Ctx.w (hc.symm.trans hc'')
  obtain ⟨-, hi, hb, -, -⟩ := specOk?_sound hspec
  obtain ⟨e, f, hxe, hf, trace, j, hj, hn⟩ := property_violated_model_init (modOk?_sound hok) hc hwd hv hcon hacon
    hst hen hd''.symm hv''.symm hi hb h hx
  obtain ⟨F, hF, hinit, hbox, hfair⟩ := mkModel_spec hmd hs
  refine ⟨e, f, hxe, hf, trace, j, hj, fun ha he hS hpl V M hM ι hι => ?_⟩
  obtain ⟨h0, h0', hsteps, hsat⟩ := hn (ha.imp fun _ ⟨h1, h2⟩ =>
    ⟨valsOk?_sound h1, valsOk?_apart h1, propAtomOk?_sound h2⟩) V M hM ι hι ((modOk?_sound hok).wf hM hι)
  rw [foldl_and_sat] at hsat
  rw [hc] at hf he hF hS
  have bridge := fun {pos e f} (h : toLtl (tie Oracle.exec w' n) [] pos e = .ok f) hb b =>
    toLtl_tsem (pos := pos) (e := e) hM hι (modOk?_sound hok) ((modOk?_sound hok).wf hM hι) hwd hv h hb b
  simp only [initPlain?, Bool.and_eq_true, List.all_eq_true] at hpl
  -- an atom of the initial predicate or an action reads as `sem` does
  have plain : ∀ {e' : Expr}, enabledFree e' = true → ∀ μ,
      atomIn M ι (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) [] e' μ = M.sem (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) e' μ := fun h' μ => by
    rw [atomIn_of_none fun y hy => by subst hy; simp [enabledFree] at h', semIn_nil]
  have hprop := (bridge hf he _).1 hsat.1
  simp only [Bool.false_eq_true, iff_false] at hprop
  refine ⟨h0, hsteps, ((bridge hF hS _).1 (sat_of_conjuncts F fun g hg => ?_)).mpr rfl, hprop⟩
  cases hip : Ltl.initPart g with
  | some a =>
    have hm : a ∈ md.init := by rw [hinit]; exact List.mem_filterMap.2 ⟨g, hg, hip⟩
    obtain ⟨e', pos, rfl, -⟩ := hi a hm
    have hpe := hpl.1 _ hm
    simp only at hpe
    have h1 := h0' e' pos hm
    rw [← plain hpe] at h1
    cases g with
    | atom a' p' =>
      simp only [Ltl.initPart, Option.some.injEq] at hip
      cases hip
      exact h1
    | ff =>
      simp only [Ltl.initPart, Option.some.injEq, Ltl.atom.injEq, Prod.mk.injEq] at hip
      obtain ⟨⟨rfl, -⟩, rfl⟩ := hip
      have := h1.2 rfl
      rw [plain hpe] at this
      simp [Model.sem, Model.den] at this
      exact absurd this M.falseE
    | _ => simp [Ltl.initPart] at hip
  | none =>
    cases hbp : Ltl.boxPart g with
    | some a =>
      have hm : a ∈ md.box := by rw [hbox]; exact List.mem_filterMap.2 ⟨g, hg, hbp⟩
      obtain ⟨ha2, -⟩ := hb a hm
      obtain ⟨e', ρ'⟩ := a
      simp only at ha2; subst ha2
      cases g with
      | always g' =>
        cases g' with
        | atom a' p' =>
          cases p' <;> simp only [Ltl.boxPart, Option.some.injEq, reduceCtorEq] at hbp
          subst hbp
          intro i
          have := (hsteps i).2.1 e' hm
          rw [← plain (hpl.2 _ hm)] at this
          simpa [Ltl.Sat, AtomSat] using this
        | _ => simp [Ltl.boxPart] at hbp
      | _ => simp [Ltl.boxPart] at hbp
    | none =>
      exact hsat.2 g (by rw [hfair]; exact List.mem_filter.2 ⟨hg, by simp [hip, hbp]⟩)

end Model

end Manyanlib.Ref.Spec
