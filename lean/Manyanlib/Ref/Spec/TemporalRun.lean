import Manyanlib.Ref.Spec.Decide
import Manyanlib.Ref.Spec.Temporal
import Manyanlib.Ref.Spec.Laws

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

-- Expressions `same` finds written alike are equal.
mutual
theorem Expr.same_eq : ∀ a b : Expr, a.same b = true → a = b := by
  intro a b h
  cases a <;> cases b <;> (try (simp [Expr.same] at h; done))
  · simp_all [Expr.same]
  · simp_all [Expr.same]
  · simp_all [Expr.same]
  · simp_all [Expr.same]
  · next o as p bs =>
    simp only [Expr.same, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, Expr.sameList_eq _ _ h.2]
  · next b x s e c y t f =>
    simp only [Expr.same, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨hb, hx⟩, hs⟩, he⟩ := h
    have hb' : b = c := by cases b <;> cases c <;> first | rfl | exact absurd hb (by decide)
    rw [hb', hx, Expr.same_eq _ _ hs, Expr.same_eq _ _ he]
  · next ps e qs f =>
    simp only [Expr.same, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, Expr.same_eq _ _ h.2]
  · next as bs => rw [Expr.sameFields_eq _ _ h]
  · next as bs => rw [Expr.sameFields_eq _ _ h]
  · next e as f bs =>
    simp only [Expr.same, Bool.and_eq_true] at h
    rw [Expr.same_eq _ _ h.1, Expr.sameUpdates_eq _ _ h.2]
  · next x ps d e y qs g f =>
    simp only [Expr.same, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨hx, hp⟩, hd⟩, he⟩ := h
    rw [hx, hp, Expr.same_eq _ _ hd, Expr.same_eq _ _ he]
  · next as o bs o' =>
    cases o <;> cases o'
    · rw [Expr.sameArms_eq _ _ h]
    all_goals first | (simp [Expr.same] at h; done) | skip
    next e f =>
      simp only [Expr.same, Bool.and_eq_true] at h
      rw [Expr.sameArms_eq _ _ h.1, Expr.same_eq _ _ h.2]
theorem Expr.sameList_eq : ∀ a b : List Expr, Expr.sameList a b = true → a = b
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [Expr.sameList, Bool.and_eq_true] at h
    rw [Expr.same_eq _ _ h.1, Expr.sameList_eq _ _ h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [Expr.sameList] at h
theorem Expr.sameFields_eq : ∀ a b : List (_root_.String × Expr), Expr.sameFields a b = true → a = b
  | [], [], _ => rfl
  | (x, a) :: as, (y, b) :: bs, h => by
    simp only [Expr.sameFields, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1, Expr.same_eq _ _ h.1.2, Expr.sameFields_eq _ _ h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [Expr.sameFields] at h
theorem Expr.sameUpdates_eq : ∀ a b : List (List Expr × Expr), Expr.sameUpdates a b = true → a = b
  | [], [], _ => rfl
  | (p, a) :: as, (q, b) :: bs, h => by
    simp only [Expr.sameUpdates, Bool.and_eq_true] at h
    rw [Expr.sameList_eq _ _ h.1.1, Expr.same_eq _ _ h.1.2, Expr.sameUpdates_eq _ _ h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [Expr.sameUpdates] at h
theorem Expr.sameArms_eq : ∀ a b : List (Expr × Expr), Expr.sameArms a b = true → a = b
  | [], [], _ => rfl
  | (p, a) :: as, (q, b) :: bs, h => by
    simp only [Expr.sameArms, Bool.and_eq_true] at h
    rw [Expr.same_eq _ _ h.1.1, Expr.same_eq _ _ h.1.2, Expr.sameArms_eq _ _ h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [Expr.sameArms] at h
end

namespace Model

section
variable {U : Type u} (M : Model U)

/-! ## `tden` of a part that is not temporal, and of a list -/

theorem tdenList_eq {ρ : Scope U} {τ : TScope U} :
    ∀ (l : List Expr) (k : List (TProp U) → Prop), M.tdenList ρ τ l k ↔ k (l.map (M.tden ρ τ))
  | [], k => by unfold tdenList; rfl
  | e :: es, k => by unfold tdenList; rw [tdenList_eq es]; rfl

theorem tdenArgs_eq {ρ : Scope U} {τ : TScope U} :
    ∀ (l : List Expr) (k : List (TArg U) → Prop), M.tdenArgs ρ τ l k ↔
      k (l.map fun e => M.targ ρ τ e (M.tden ρ τ e) (fun ρ τ => M.tdenLam ρ τ e))
  | [], k => by unfold tdenArgs; rfl
  | e :: es, k => by unfold tdenArgs; rw [tdenArgs_eq es]; rfl

/-- A connective, temporal: what `tprim` says of its arguments' meanings. -/
theorem tden_prim {ρ : Scope U} {τ : TScope U} {o : _root_.String} {args : List Expr}
    (ht : tem τ (.op o args) = true) (hl : τ.lookup o = none) (hn : o ≠ "\\EE" ∧ o ≠ "\\AA") (b : Behavior U) :
    M.tden ρ τ (.op o args) b ↔ M.tprim ρ o args (args.map (M.tden ρ τ)) b := by
  rw [M.tden_op hn]; simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hl]
  exact M.tdenList_eq args _

/-- An operator of the scope, the formula temporal: its entry's meaning,
of the arguments. -/
theorem tden_entry {ρ : Scope U} {τ : TScope U} {o : _root_.String} {args : List Expr} {k : Bool} {t : TFn U}
    (ht : tem τ (.op o args) = true) (hl : τ.lookup o = some (some (k, t))) (hn : o ≠ "\\EE" ∧ o ≠ "\\AA") (b : Behavior U) :
    M.tden ρ τ (.op o args) b ↔
      t (M.denArgs ρ args) (args.map fun e => M.targ ρ τ e (M.tden ρ τ e) (fun ρ τ => M.tdenLam ρ τ e)) b := by
  rw [M.tden_op hn]; simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hl]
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
values in the module's scope: none of them bound in `ρ`. An atom that is
not such an `ENABLED` has none inside it that `tden` reads through its twin
(`marksIn`): the bridge reads it as `den` does (#289). -/
def marksOk? (ρ : Env) (e : Expr) : Bool :=
  match e with
  | .op "ENABLED" [y] => match enabledMarks y with
    | some (xs, _) => xs.all fun p => (ρ.lookup p.2).isNone
    | none => true
  | _ => !marksIn e

/-- No `ENABLED` at the top. -/
def enabledFree : Expr → Bool
  | .op "ENABLED" _ => false
  | _ => true

/-- No `ENABLED` at the top, and none an instance marks among the parts a
connective joins (`marksIn`). -/
def plainAtom (e : Expr) : Bool := enabledFree e && !marksIn e

/-- A part not temporal is of the fragment where `toLtl` folds it to a
constant, else an atom. -/
def leafOk? (ρ : Env) (e : Expr) : Bool :=
  match constBool c ρ e with
  | some _ => core? θ O Rs e && plainAtom e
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
the same at every moment; a `CASE` whose guards are constants, or some are not, each an atom of the fragment, and each
arm is covered, a `LET` of a constant without parameters, and `\A`, `\E` over a set ref has whole,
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
        arms.all (fun q => (leaf c ρ true q.1).atoms.all fun a => valsOk? Rs a.2 && atomOk? θ O Rs a.1) &&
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

/-- The connectives `toLtl` reads, and `-+->` (`tden` reads it, `F -+-> G` of `Spec/OpenRun.lean`), which no
definition may be. -/
def connectives : List _root_.String := ["~", "/\\", "\\/", "=>", "<=>", "[]", "<>", "~>", "WF_", "SF_", "IF", "-+->"]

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

section
variable {U : Type _} {M : Model U}

theorem caseArm_guards {c : Ctx} {ρ : Env} {arms : List (Expr × Expr)} {other : Option Expr} {a : Expr}
    (h : caseArm c ρ arms other = some a) : ∀ q ∈ arms, (constBool c ρ q.1).isSome := by
  unfold caseArm at h
  split at h
  · simp at h
  · next hn =>
    intro q hq
    simp only [List.any_eq_true, not_exists, not_and] at hn
    cases e : constBool c ρ q.1
    · exact (hn _ hq (by simp [e])).elim
    · rfl

theorem caseArm_mem {c : Ctx} {ρ : Env} {arms : List (Expr × Expr)} {other : Option Expr} {a : Expr}
    (h : caseArm c ρ arms other = some a) : (∃ q ∈ arms, q.2 = a) ∨ other = some a := by
  unfold caseArm at h
  split at h
  · simp at h
  · split at h
    · next q t heq =>
      split at h
      · cases h
        exact .inl ⟨q, (List.mem_filter.1 (heq ▸ List.mem_cons_self ..)).1, rfl⟩
      · simp at h
    · cases h; exact .inr rfl
    · simp at h

/-- The arm `caseArm` takes is what `CASE` means, its guards decided as
`constBool` decides them. -/
theorem caseArm_sat (hM : M.Axioms) {c : Ctx} {ρ : Env} {arms : List (Expr × Expr)} {other : Option Expr} {a : Expr}
    (h : caseArm c ρ arms other = some a) {G A : Expr → Prop}
    (hG : ∀ q ∈ arms, G q.1 ↔ constBool c ρ q.1 = some true) :
    M.caseSat (arms.map fun q => (G q.1, A q.2)) (other.map A) ↔ A a := by
  unfold caseArm at h
  split at h
  · simp at h
  · split at h
    · next q t heq =>
      split at h
      · next hall =>
        cases h
        have hmem : ∀ q', q' ∈ arms → constBool c ρ q'.1 = some true → q' = q ∨ q' ∈ t := fun q' hq' hb => by
          have : q' ∈ arms.filter fun q => constBool c ρ q.1 == some true := List.mem_filter.2 ⟨hq', by simp [hb]⟩
          rw [heq] at this; exact List.mem_cons.1 this
        have hq := (List.mem_filter.1 (heq ▸ List.mem_cons_self ..)).1
        have hqb : constBool c ρ q.1 = some true := by
          have := (List.mem_filter.1 (heq ▸ List.mem_cons_self ..)).2; simpa using this
        refine caseSat_agree hM ⟨_, List.mem_map.2 ⟨q, hq, rfl⟩, (hG q hq).2 hqb⟩ fun g hg hg1 => ?_
        obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hg
        have hb := (hG q' hq').1 hg1
        rcases hmem q' hq' hb with rfl | ht
        · exact Iff.rfl
        · have := Expr.same_eq _ _ (List.all_eq_true.1 hall q' ht)
          rw [this]
      · simp at h
    · next heq =>
      cases h
      have hn : ∀ g ∈ arms.map (fun q => (G q.1, A q.2)), ¬ g.1 := fun g hg hg1 => by
        obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hg
        have : q' ∈ arms.filter fun q => constBool c ρ q.1 == some true :=
          List.mem_filter.2 ⟨hq', by simp [(hG q' hq').1 hg1]⟩
        rw [heq] at this; cases this
      simpa using caseSat_other hM hn
    · simp at h

end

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

/-- Guards that leave no value open (`SettledE`) have each later true guard's arm the first's. -/
theorem settledE_caseSettled {G A : Expr → Prop} : ∀ {arms : List (Expr × Expr)} {o : Bool}, SettledE G arms o →
    CaseSettled (arms.map fun q => (G q.1, A q.2)) o
  | [], _, h => h
  | (g, a) :: arms, o, .inl ⟨hg, hl⟩ => .inl ⟨hg, fun p hp hp1 => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      by_cases hs : q.2.same a = true
      · rw [Expr.same_eq _ _ hs]
      · exact absurd hp1 (hl q hq hs)⟩
  | (g, a) :: arms, o, .inr ⟨hg, hr⟩ => .inr ⟨hg, settledE_caseSettled hr⟩

theorem Ltl.All_of_atoms {α} {P : α → Prop} : ∀ {f : Ltl α}, (∀ a ∈ f.atoms, P a) → f.All P
  | .atom _ _, h => h _ (by simp [Ltl.atoms])
  | .tt, _ | .ff, _ => trivial
  | .and f g, h | .or f g, h => ⟨Ltl.All_of_atoms fun a ha => h a (by simp [Ltl.atoms, ha]),
      Ltl.All_of_atoms fun a ha => h a (by simp [Ltl.atoms, ha])⟩
  | .always f, h | .eventually f, h => Ltl.All_of_atoms (f := f) h

section Bridge
variable {U : Type u} {M : Model U} (hM : M.Axioms) {ι : _root_.String → U} (hι : M.Fresh ι)
  {θ : Kinds} {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
  {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) (hw : ∀ p ∈ Γ, M.Wf ι p.2)
  {w : World} (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x) (hwv : w.vars = vars)
  (hE : EnabledOk M ι θ w.defs w)
  {n : _root_.Nat}

local notation "ρ0" => M.scopeRec (M.constScope ι Γ ++ M.preludeScope) defs
/-- An atom of `toLtl`'s is the atom `tden` reads, in the scope of its
values. -/
theorem atom_atomIn {ρ : Env} {e : Expr} (hm : marksOk? ρ e = true) (b : Behavior U) :
    M.atom (M.constScope ι (vals ρ) ++ ρ0) e b ↔
      M.holds (atomIn M ι (M.constScope ι Γ) defs ρ e ⟨b 0, b 1, false⟩) := by
  rcases Classical.em (∃ y, e = .op "ENABLED" [y]) with ⟨y, rfl⟩ | hne
  · simp only [Model.atom, Model.atomAt, atomIn, marksOk?] at hm ⊢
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
  · have hmk : marksIn e = false := by
      unfold marksOk? at hm
      split at hm
      · exact absurd ⟨_, rfl⟩ hne
      · simpa using hm
    rw [atom_plain M hmk, atomIn_of_none (fun y h => absurd ⟨y, h⟩ hne)]; rfl

include hM hι mo hw hwd hwv hE in
/-- A part `toLtl` folds to a constant is that constant. -/
theorem const_atom {ρ : Env} {e : Expr} {g : Bool} (hρ : valsOk? Rs ρ = true)
    (hc : core? θ (opsOf defs S) Rs e = true) (hen : plainAtom e = true)
    (hg : constBool (tie Oracle.exec w n) ρ e = some g) (b : Behavior U) :
    M.atom (M.constScope ι (vals ρ) ++ ρ0) e b ↔ g = true := by
  simp only [plainAtom, Bool.and_eq_true, Bool.not_eq_true'] at hen
  rw [atom_plain M hen.2]
  unfold constBool at hg
  split at hg
  · have ev : ((tie Oracle.exec w n).ev .empty ρ e >>= asBool) = .ok g := by
      revert hg
      cases (tie Oracle.exec w n).ev .empty ρ e >>= asBool <;> simp [Except.toOption]
    have hs : StRep M ι .empty ⟨b 0, b 1, false⟩ := by
      unfold St.empty StRep
      exact ⟨fun h => absurd h (by simp), fun _ _ h => (by simp at h), fun _ _ h => (by cases h)⟩
    exact fragment_holds_in hM hι mo hw hwd hwv hE hs
      ⟨valsOk?_sound hρ, ValsOk.wf hM hι (valsOk?_sound hρ) (valsOk?_apart hρ)⟩ (core?_sound hc) ev
  · cases hg

include hM hι mo hw hwd hwv hE in
/-- A part not temporal, as `toLtl` writes it, holds where its atom does. -/
theorem leaf_tden {ρ : Env} {pos : Bool} {e : Expr} (hρ : valsOk? Rs ρ = true)
    (hl : leafOk? (tie Oracle.exec w n) θ (opsOf defs S) Rs ρ e = true) (b : Behavior U) :
    (leaf (tie Oracle.exec w n) ρ pos e).Sat (AtomSat M ι (M.constScope ι Γ) defs) b ↔
      (M.atom (M.constScope ι (vals ρ) ++ ρ0) e b ↔ pos = true) := by
  unfold leaf; unfold leafOk? at hl
  cases hg : constBool (tie Oracle.exec w n) ρ e with
  | some g =>
    rw [hg] at hl; simp only [Bool.and_eq_true] at hl
    rw [const_atom hM hι mo hw hwd hwv hE hρ hl.1 hl.2 hg]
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

theorem valsOk?_noClosure {R : List _root_.String} {ρ : Env} (h : valsOk? R ρ = true) :
    ρ.any (·.2.isClosure) = false := by
  rw [Bool.eq_false_iff]; intro hc
  obtain ⟨p, hp, hq⟩ := List.any_eq_true.1 hc
  have := List.all_eq_true.1 h p hp
  obtain ⟨k, d⟩ := p
  cases d <;> simp_all [Def.isClosure]

include hM hι mo hw hwd hwv hE in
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
        fragment_rep_in hM hι mo hw hwd hwv hE (by
          unfold St.empty StRep
          exact ⟨fun h => absurd h (by simp), fun _ _ h => (by simp at h), fun _ _ h => (by cases h)⟩)
          hin (core?_sound hc) hev
      funext m
      have r1 : Rep M ι v' (M.den (M.constScope ι (vals ρ) ++ ρ0) a m) :=
        fragment_rep_in hM hι mo hw hwd hwv hE (σ := .mk [] none true) (by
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

include hM hι mo hw hwd hwv hE in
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
      have hden := fold_den hM hι mo hw hwd hwv hE hρ (arg_fold hv) (hv ▸ hf.1)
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

include hM hι mo hw hwd hwv hE in
/-- The formula `toLtl` writes of `e` (of `~e`, if not `pos`), its atoms
read in the model as `atomIn` reads them, holds of a behavior just where
`tden` says `e` holds (does not), where `bridgeOk?` covers it: `ρ`'s
values bound, in a temporal scope of the module's definitions. -/
theorem toLtl_tden {T Mb : _root_.String → Bool} (ρ : Env) (pos : Bool) (e : Expr) (depth : _root_.Nat)
    {f : Formula} {τw : TScope U} {Z : Calm}
    (h : toLtl (tie Oracle.exec w n) ρ pos e depth Z = .ok f)
    (hb : bridgeOk? (tie Oracle.exec w n) θ (opsOf defs S) Rs T Mb ρ pos e depth = true)
    (hρ : valsOk? Rs ρ = true) (hk : WScope M ρ0 defs T Mb τw)
    (hT : ∀ y, T y = true → ρ.lookup y = none → Mentions y e → tflag τw y = true) (b : Behavior U)
    (hS : CalmIn M ι Γ defs (tie Oracle.exec w n) (AtomOkP θ (opsOf defs S) Rs vars defs) Z b := by assumption) :
    f.Sat (AtomSat M ι (M.constScope ι Γ) defs) b ↔
      (M.tden (M.constScope ι (vals ρ) ++ ρ0) (envScope ρ τw) e b ↔ pos = true) := by
  have hMb : ∀ y, tflag (envScope ρ τw) y = true → Mb y = true := fun y hy => by
    obtain ⟨_, hMb, -⟩ := hk; exact hMb y (envScope_tflag hy).2
  unfold toLtl at h
  unfold bridgeOk? at hb
  cases ht : temporal (tie Oracle.exec w n) ρ 64 e
  · simp only [ht, Bool.not_false, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Bool.and_eq_true] at h hb
    subst h
    rw [leafAtom_vals (valsOk?_noClosure hρ), tden_quiet M (quiet_sound hMb hb.1)]
    exact leaf_tden hM hι mo hw hwd hwv hE hρ hb.2 b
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
    rw [toLtl_tden ρ (!pos) a depth h hb hρ hk (sub rfl (.head _)) b,
      tden_prim M htem (hcon _ _ rfl (by simp [connectives])) (by decide)]
    cases pos <;> simp [Model.tprim]
  · -- a /\ g
    next a g =>
    obtain ⟨F, hF, h⟩ := bind_ok h
    obtain ⟨G, hG, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    try simp only [Bool.and_eq_true] at hb
    have iF := toLtl_tden ρ pos a depth hF hb.1 hρ hk (sub rfl (.head _)) b
    have iG := toLtl_tden ρ pos g depth hG hb.2 hρ hk (sub rfl (.tail _ (.head _))) b
    rw [tden_prim M htem (hcon _ _ rfl (by simp [connectives])) (by decide)]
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
    rw [tden_prim M htem (hcon _ _ rfl (by simp [connectives])) (by decide)]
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
    rw [tden_prim M htem (hcon _ _ rfl (by simp [connectives])) (by decide)]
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
    rw [tden_prim M htem (hcon _ _ rfl (by simp [connectives])) (by decide)]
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
    have i := fun j => toLtl_tden ρ pos a depth hF hb hρ hk (sub rfl (.head _)) (fun k => b (j + k)) (hS.shift j)
    rw [tden_prim M htem (hcon _ _ rfl (by simp [connectives])) (by decide)]
    simp only [Model.tprim, List.map_cons, List.map_nil]
    cases pos
    · simp only [Bool.false_eq_true, ↓reduceIte, Ltl.Sat, i]; simp
    · simp only [↓reduceIte, Ltl.Sat, i]; simp
  · -- <>a
    next a =>
    obtain ⟨F, hF, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    have i := fun j => toLtl_tden ρ pos a depth hF hb hρ hk (sub rfl (.head _)) (fun k => b (j + k)) (hS.shift j)
    rw [tden_prim M htem (hcon _ _ rfl (by simp [connectives])) (by decide)]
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
    have iF := fun j => toLtl_tden ρ (!pos) a depth hF hb.1 hρ hk (sub rfl (.head _)) (fun k => b (j + k)) (hS.shift j)
    have iG := fun j l => toLtl_tden ρ pos g depth hG hb.2 hρ hk (sub rfl (.tail _ (.head _)))
      (fun k => b (j + (l + k))) ((hS.shift j).shift l)
    rw [tden_prim M htem (hcon _ _ rfl (by simp [connectives])) (by decide)]
    simp only [Model.tprim, List.map_cons, List.map_nil]
    cases pos
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Ltl.Sat, Ltl.conj_sat, iF, iG]; simp
    · simp only [↓reduceIte, Bool.not_true, Ltl.Sat, Ltl.disj_sat, iF, iG]
      simp [Classical.or_iff_not_imp_left]
  · -- WF_v(a)
    next v a =>
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    simp only [leafAtom_vals (valsOk?_noClosure hρ)]
    try simp only [Bool.and_eq_true] at hb
    have ix : ∀ (X : Expr) p {i j}, leafOk? (tie Oracle.exec w n) θ (opsOf defs S) Rs ρ X = true →
        ((leaf (tie Oracle.exec w n) ρ p X).Sat (AtomSat M ι (M.constScope ι Γ) defs) (fun k => b (i + (j + k))) ↔
          (M.atom (M.constScope ι (vals ρ) ++ ρ0) X (fun k => b (i + (j + k))) ↔ p = true)) :=
      fun X p i j hx => leaf_tden hM hι mo hw hwd hwv hE hρ hx _
    have wf := wf_logic (fun m => M.atom (M.constScope ι (vals ρ) ++ ρ0) (.op "ENABLED" [.op "<<A>>_" [a, v]]) fun k => b (m + k))
      (fun m => M.atom (M.constScope ι (vals ρ) ++ ρ0) (.op "<<A>>_" [a.unmark, v]) fun k => b (m + k))
    have ha : ∀ X {i j}, M.atom (M.constScope ι (vals ρ) ++ ρ0) X (fun k => b (i + (j + k))) ↔
        M.atom (M.constScope ι (vals ρ) ++ ρ0) X (fun k => b (i + j + k)) := by
      intro X i j; simp only [Nat.add_assoc]
    rw [tden_prim M htem (hcon _ _ rfl (by simp [connectives])) (by decide)]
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
    simp only [leafAtom_vals (valsOk?_noClosure hρ)]
    try simp only [Bool.and_eq_true] at hb
    have ix : ∀ (X : Expr) p {i j}, leafOk? (tie Oracle.exec w n) θ (opsOf defs S) Rs ρ X = true →
        ((leaf (tie Oracle.exec w n) ρ p X).Sat (AtomSat M ι (M.constScope ι Γ) defs) (fun k => b (i + (j + k))) ↔
          (M.atom (M.constScope ι (vals ρ) ++ ρ0) X (fun k => b (i + (j + k))) ↔ p = true)) :=
      fun X p i j hx => leaf_tden hM hι mo hw hwd hwv hE hρ hx _
    have sf := sf_logic (fun m => M.atom (M.constScope ι (vals ρ) ++ ρ0) (.op "ENABLED" [.op "<<A>>_" [a, v]]) fun k => b (m + k))
      (fun m => M.atom (M.constScope ι (vals ρ) ++ ρ0) (.op "<<A>>_" [a.unmark, v]) fun k => b (m + k))
    have ha : ∀ X {i j}, M.atom (M.constScope ι (vals ρ) ++ ρ0) X (fun k => b (i + (j + k))) ↔
        M.atom (M.constScope ι (vals ρ) ++ ρ0) X (fun k => b (i + j + k)) := by
      intro X i j; simp only [Nat.add_assoc]
    rw [tden_prim M htem (hcon _ _ rfl (by simp [connectives])) (by decide)]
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
    rw [tden_prim M htem (hcon _ _ rfl (by simp [connectives])) (by decide)]
    simp only [Model.tprim, List.map_cons, List.map_nil]
    split at h
    · next q hq =>
      rw [hq] at hb
      have hpa : ∀ b, M.atom (M.constScope ι (vals ρ) ++ ρ0) p b ↔ q = true := by
        unfold leafOk? at hp; rw [hq] at hp; simp only [Bool.and_eq_true] at hp
        exact const_atom hM hι mo hw hwd hwv hE hρ hp.1 hp.2 hq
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
      simp only [leafAtom_vals (valsOk?_noClosure hρ)]
      have iA := toLtl_tden ρ pos a depth hA hb.1 hρ hk (sub rfl (.tail _ (.head _))) b
      have iG := toLtl_tden ρ pos g depth hG hb.2 hρ hk (sub rfl (.tail _ (.tail _ (.head _)))) b
      have iP := fun p' => leaf_tden hM hι mo hw hwd hwv hE (pos := p') hρ hp b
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
          rw [const_atom hM hι mo hw hwd hwv hE hρ hl.1 hl.2 hgq, hgq]; simp
        rw [Model.tden]
        simp only [htem, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hc := caseArm_sat hM ha (G := fun p => M.atom (M.constScope ι (vals ρ) ++ ρ0) p b)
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
      obtain ⟨⟨⟨hnc, hP⟩, harms⟩, hother⟩ := hb
      simp only [hnc, Bool.false_eq_true, ↓reduceIte, caseEnv_vals (valsOk?_noClosure hρ)] at h
      obtain ⟨z, hz, h⟩ := bind_ok h
      cases z
      · simp [unknown, throw, throwThe, MonadExceptOf.throw] at h
      simp only [↓reduceIte] at h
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
        fun p q hq => leaf_tden hM hι mo hw hwd hwv hE hρ (hg q hq) b
      -- the guards leave no value open at `b`
      have hQ : ∀ q ∈ arms, (leaf (tie Oracle.exec w n) ρ true q.1).All (AtomOkP θ (opsOf defs S) Rs vars defs) := fun q hq =>
        Ltl.All_of_atoms fun a ha => by
          have := List.all_eq_true.1 (List.all_eq_true.1 hP q hq) a ha
          simp only [Bool.and_eq_true] at this
          exact ⟨valsOk?_sound this.1, valsOk?_apart this.1, .atom (atomOk?_sound this.2)⟩
      have hset : SettledE (fun p => M.atom (M.constScope ι (vals ρ) ++ ρ0) p b) arms other.isSome := by
        have := hS ρ arms other.isSome hz hQ 0
        simp only [Nat.zero_add] at this
        exact (((settledF_sat (I := AtomSat M ι (M.constScope ι Γ) defs) (b := b) (c := tie Oracle.exec w n) (ρ := ρ)
          (G := fun p => M.atom (M.constScope ι (vals ρ) ++ ρ0) p b) true other.isSome hG).1 this).2 rfl)
      have hcs := caseSat_first hM (gs := arms.map fun q => (M.atom (M.constScope ι (vals ρ) ++ ρ0) q.1 b, M.tden (M.constScope ι (vals ρ) ++ ρ0) (envScope ρ τw) q.2 b)) (o := other.map fun e => M.tden (M.constScope ι (vals ρ) ++ ρ0) (envScope ρ τw) e b)
        (by simpa using settledE_caseSettled (A := fun e => M.tden (M.constScope ι (vals ρ) ++ ρ0) (envScope ρ τw) e b) hset)
      rw [Model.tden]
      simp only [htem, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [tdenArms_eq, tdenOther_eq, hcs]
      cases other with
      | none =>
        simp only [pure, Except.pure, bind, Except.bind, Except.ok.injEq] at h; subst h
        rw [caseFormula_sat (G := fun p => M.atom (M.constScope ι (vals ρ) ++ ρ0) p b)
          (A := fun e => M.tden (M.constScope ι (vals ρ) ++ ρ0) (envScope ρ τw) e b) (O := False) pos
          (by cases pos <;> simp [Ltl.Sat]) hp hG]
        simp
      | some e =>
        obtain ⟨o, ho, h⟩ := bind_ok h
        simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
        have hO := toLtl_tden ρ pos e depth ho hother hρ hk
          (fun y hy hl hm => hT y hy hl (.other hm)) b
        rw [caseFormula_sat (G := fun p => M.atom (M.constScope ι (vals ρ) ++ ρ0) p b)
          (A := fun e => M.tden (M.constScope ι (vals ρ) ++ ρ0) (envScope ρ τw) e b)
          (O := M.tden (M.constScope ι (vals ρ) ++ ρ0) (envScope ρ τw) e b) pos hO hp hG]
        simp only [Option.map_some, Option.getD_some]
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
      have hden := fold_den hM hι mo hw hwd hwv hE hρ (foldDef_expr hv) hf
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
    have hden := fold_den hM hι mo hw hwd hwv hE hρ hV hf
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
    have hden := fold_den hM hι mo hw hwd hwv hE hρ hV hf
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
          rw [tden_entry M htem hlk ⟨fun e => (mo.hr _ hm).1 (by rw [e]; simp [reserved]), fun e => (mo.hr _ hm).1 (by rw [e]; simp [reserved])⟩ b, hta, args_den hM hι mo hw hwd hwv hE hρ hlen ha hf, hts]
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

/-! ## Temporal operators reached through an operator a module defines, and `LET` operators

`toLtl` (`Ref/Check.lean`) expands a defined operator's body with its parameters bound to its
arguments' expressions where those are not constants, and `LET` binds the same way: an
environment of closures. `ClEnv` says such an environment, and the scope and temporal scope
`tden` reads it in, bind each name alike: a closure's expression is read in the scope it was
made in. `toLtl_tden_cl` is `toLtl_tden` of such an environment, for the connectives, `[]`,
`<>`, `~>`, `WF`, `SF`, `IF`, names, operators the module defines and `LET`; an atom is the
part with the closures it names wrapped around it as `LET`s (`wrapEnv`, `leafAtom`). -/

theorem lookup_none_of' {α : Type _} {l : List (_root_.String × α)} {y : _root_.String} (h : y ∉ l.map (·.1)) :
    l.lookup y = none := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have hne : y ≠ p.1 := fun e => h (by simp [e])
    simp only [List.lookup, beq_false_of_ne hne]
    exact ih fun hm => h (List.mem_cons_of_mem _ hm)

/-- `y` names, in `ρ`, a closure whose expression is temporal wherever it is read. -/
def visTemE (ρ : Env) (y : _root_.String) : Bool :=
  match ρ.lookup y with
  | some (.expr d _) => temW? (fun _ => false) d
  | _ => false

section Cl
variable {U : Type u} (M : Model U) (ρ0 : Scope U) (defs : List (_root_.String × List _root_.String × Expr))
  (T Mb : _root_.String → Bool)

/-- An environment of closures, the scope and temporal scope `tden` reads it in: a name bound to
an expression `d` (made in `ρ'`) is `d`'s meaning in the scope `ρ'` has, and temporal where `d` is;
one bound to an operator, the operator it makes there. Below them, the module's scope `ρ0` and a
temporal scope of its definitions. -/
inductive ClEnv : Env → Scope U → TScope U → Prop
  | nil {τ : TScope U} : WScope M ρ0 defs T Mb τ → ClEnv [] ρ0 τ
  | expr {x : _root_.String} {d : Expr} {ρ' : Env} {σ' : Scope U} {τ' : TScope U} {ρ : Env} {σ : Scope U}
      {τ : TScope U} : ClEnv ρ' σ' τ' → ClEnv ρ σ τ → (tem τ' d = true → temW? (fun _ => false) d = true) →
      (∀ y, T y = true → ρ'.lookup y = none → Mentions y d → tflag τ' y = true) →
      ClEnv ((x, .expr d ρ') :: ρ) ((x, .exp (M.den σ' d)) :: σ)
        ((x, if tem τ' d then some (true, fun _ _ => M.tden σ' τ' d) else none) :: τ)
  | op {x : _root_.String} {ps : List _root_.String} {d : Expr} {ρ' : Env} {σ' : Scope U} {τ' : TScope U} {ρ : Env}
      {σ : Scope U} {τ : TScope U} : ps ≠ [] → ClEnv ρ' σ' τ' → ClEnv ρ σ τ →
      tem (ps.map ((·, (none : Option (TEntry U)))) ++ τ') d = false →
      ClEnv ((x, .op ps d ρ') :: ρ) ((x, .op fun as => M.den (M.bindParams ps as ++ σ') d) :: σ)
        ((x, M.entry σ' τ' ps d fun ρ τ => M.tden ρ τ d) :: τ)

variable {M ρ0 defs T Mb}

theorem ClEnv.nil_inv {σ : Scope U} {τ : TScope U} (h : ClEnv M ρ0 defs T Mb [] σ τ) :
    σ = ρ0 ∧ WScope M ρ0 defs T Mb τ := by
  cases h with
  | nil hw => exact ⟨rfl, hw⟩

/-- A name `ρ` does not bind is read as the base does. -/
theorem ClEnv.lookup_none {ρ : Env} {σ : Scope U} {τ : TScope U} (h : ClEnv M ρ0 defs T Mb ρ σ τ) {y : _root_.String}
    (hy : ρ.lookup y = none) :
    ∃ τb, WScope M ρ0 defs T Mb τb ∧ σ.lookup y = ρ0.lookup y ∧ τ.lookup y = τb.lookup y := by
  induction h with
  | nil hw => exact ⟨_, hw, rfl, rfl⟩
  | @expr x d ρ' σ' τ' ρ σ τ _ _ _ _ _ ih =>
    have hne : y ≠ x := fun e => by subst e; simp [List.lookup] at hy
    simp only [List.lookup, beq_false_of_ne hne] at hy ⊢
    exact ih hy
  | @op x ps d ρ' σ' τ' ρ σ τ _ _ _ _ _ ih =>
    have hne : y ≠ x := fun e => by subst e; simp [List.lookup] at hy
    simp only [List.lookup, beq_false_of_ne hne] at hy ⊢
    exact ih hy

/-- A name `ρ` binds to an expression. -/
theorem ClEnv.expr_lookup {ρ : Env} {σ : Scope U} {τ : TScope U} (h : ClEnv M ρ0 defs T Mb ρ σ τ) {y : _root_.String}
    {d : Expr} {ρ' : Env} (hy : ρ.lookup y = some (.expr d ρ')) :
    ∃ σ' τ', ClEnv M ρ0 defs T Mb ρ' σ' τ' ∧ σ.lookup y = some (.exp (M.den σ' d)) ∧
      τ.lookup y = some (if tem τ' d then some (true, fun _ _ => M.tden σ' τ' d) else none) ∧
      (tem τ' d = true → temW? (fun _ => false) d = true) ∧
      (∀ y, T y = true → ρ'.lookup y = none → Mentions y d → tflag τ' y = true) := by
  induction h with
  | nil hw => simp [List.lookup] at hy
  | @expr x d0 ρ0' σ' τ' ρ σ τ h1 h2 h3 h4 ih1 ih2 =>
    by_cases e : y = x
    · subst e
      simp only [List.lookup, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Def.expr.injEq] at hy
      obtain ⟨rfl, rfl⟩ := hy
      exact ⟨σ', τ', h1, by simp [List.lookup], by simp [List.lookup], h3, h4⟩
    · simp only [List.lookup, beq_false_of_ne e] at hy ⊢
      exact ih2 hy
  | @op x ps d0 ρ0' σ' τ' ρ σ τ _ h1 h2 _ ih1 ih2 =>
    by_cases e : y = x
    · subst e; simp [List.lookup] at hy
    · simp only [List.lookup, beq_false_of_ne e] at hy ⊢
      exact ih2 hy

/-- A name `ρ` binds to an operator. -/
theorem ClEnv.op_lookup {ρ : Env} {σ : Scope U} {τ : TScope U} (h : ClEnv M ρ0 defs T Mb ρ σ τ) {y : _root_.String}
    {ps : List _root_.String} {d : Expr} {ρ' : Env} (hy : ρ.lookup y = some (.op ps d ρ')) :
    ps ≠ [] ∧ ∃ σ' τ', ClEnv M ρ0 defs T Mb ρ' σ' τ' ∧
      σ.lookup y = some (.op fun as => M.den (M.bindParams ps as ++ σ') d) ∧
      τ.lookup y = some (M.entry σ' τ' ps d fun ρ τ => M.tden ρ τ d) ∧
      tem (ps.map ((·, (none : Option (TEntry U)))) ++ τ') d = false := by
  induction h with
  | nil hw => simp [List.lookup] at hy
  | @expr x d0 ρ0' σ' τ' ρ σ τ h1 h2 h3 h4 ih1 ih2 =>
    by_cases e : y = x
    · subst e; simp [List.lookup] at hy
    · simp only [List.lookup, beq_false_of_ne e] at hy ⊢
      exact ih2 hy
  | @op x ps0 d0 ρ0' σ' τ' ρ σ τ h0 h1 h2 h3 ih1 ih2 =>
    by_cases e : y = x
    · subst e
      simp only [List.lookup, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Def.op.injEq] at hy
      obtain ⟨rfl, rfl, rfl⟩ := hy
      exact ⟨h0, σ', τ', h1, by simp [List.lookup], by simp [List.lookup], h3⟩
    · simp only [List.lookup, beq_false_of_ne e] at hy ⊢
      exact ih2 hy

/-- A name the temporal scope calls temporal is the base's, or a closure `ρ` binds that is. -/
theorem ClEnv.tflag {ρ : Env} {σ : Scope U} {τ : TScope U} (h : ClEnv M ρ0 defs T Mb ρ σ τ) {y : _root_.String}
    (hy : tflag τ y = true) : (ρ.lookup y = none ∧ Mb y = true) ∨ visTemE ρ y = true := by
  induction h with
  | nil hw => obtain ⟨_, hMb, -⟩ := hw; exact .inl ⟨rfl, hMb y hy⟩
  | @expr x d ρ' σ' τ' ρ σ τ h1 h2 h3 h4 ih1 ih2 =>
    by_cases e : y = x
    · subst e
      right
      by_cases ht : tem τ' d = true
      · simp only [visTemE, List.lookup, beq_self_eq_true, ↓reduceIte]; exact h3 ht
      · simp [Spec.tflag, List.lookup, beq_self_eq_true, ht] at hy
    · rw [tflag_cons_ne e] at hy
      rcases ih2 hy with ⟨hl, hm⟩ | hv
      · exact .inl ⟨by simpa [List.lookup, beq_false_of_ne e] using hl, hm⟩
      · right; simpa [visTemE, List.lookup, beq_false_of_ne e] using hv
  | @op x ps d ρ' σ' τ' ρ σ τ h0 h1 h2 h3 ih1 ih2 =>
    by_cases e : y = x
    · subst e
      exfalso
      cases ps with
      | nil => exact h0 rfl
      | cons p ps' =>
        simp only [List.map_cons, List.cons_append] at h3
        simp [Spec.tflag, List.lookup, beq_self_eq_true, Model.entry, h3] at hy
    · rw [tflag_cons_ne e] at hy
      rcases ih2 hy with ⟨hl, hm⟩ | hv
      · exact .inl ⟨by simpa [List.lookup, beq_false_of_ne e] using hl, hm⟩
      · right; simpa [visTemE, List.lookup, beq_false_of_ne e] using hv

end Cl

/-! ## The `LET`s `leafAtomOf` wraps around an atom mean what the closures do -/

theorem optMapM_mem {α β : Type} {g : α → Option β} : ∀ {l : List α} {ws : List β}, l.mapM g = some ws →
    ∀ b ∈ ws, ∃ a ∈ l, g a = some b
  | [], ws, h, b, hb => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h; subst h; cases hb
  | a :: l, ws, h, b, hb => by
    simp only [List.mapM_cons, bind, Option.bind] at h
    cases hg : g a with
    | none => rw [hg] at h; cases h
    | some b0 =>
      rw [hg] at h
      cases hl : l.mapM g with
      | none => rw [hl] at h; cases h
      | some bs =>
        rw [hl] at h; simp only [pure, Option.some.injEq] at h; subst h
        rcases List.mem_cons.1 hb with rfl | hb
        · exact ⟨a, .head _, hg⟩
        · obtain ⟨a', ha', e⟩ := optMapM_mem hl b hb
          exact ⟨a', .tail _ ha', e⟩

theorem optMapM_map {α β γ : Type} {g : α → Option β} {k : β → γ} {i : α → γ} (hk : ∀ a b, g a = some b → k b = i a) :
    ∀ {l : List α} {ws : List β}, l.mapM g = some ws → ws.map k = l.map i
  | [], ws, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h; subst h; rfl
  | a :: l, ws, h => by
    simp only [List.mapM_cons, bind, Option.bind] at h
    cases hg : g a with
    | none => rw [hg] at h; cases h
    | some b0 =>
      rw [hg] at h
      cases hl : l.mapM g with
      | none => rw [hl] at h; cases h
      | some bs =>
        rw [hl] at h; simp only [pure, Option.some.injEq] at h; subst h
        simp only [List.map_cons, hk a b0 hg, optMapM_map hk hl]

theorem wrapDef_fst {w : Env → Expr → Option Expr} {ρ : Env} {n : _root_.String} {q : _root_.String × List _root_.String × Expr}
    (h : wrapDef w ρ n = some q) : q.1 = n := by
  unfold wrapDef at h
  split at h
  · next x d ρ' hl =>
    cases hw : w ρ' d with
    | none => simp [hw] at h
    | some w' => simp only [hw, Option.map_some, Option.some.injEq] at h; subst h; rfl
  · split at h
    · cases h
    · cases h; rfl
  · cases h

/-- What a `LET` of `n(ps) == w` binds. -/
noncomputable def letEntry {U : Type u} (M : Model U) (ρ0 : Scope U) (q : _root_.String × List _root_.String × Expr) :
    _root_.String × Meaning U :=
  (q.1, if q.2.1.isEmpty then .exp (M.den ρ0 q.2.2) else .op fun as => M.den (M.bindParams q.2.1 as ++ ρ0) q.2.2)

/-- What `safeOrder` checks: no expression names a `LET` before it. -/
theorem safeOrder_pairwise : ∀ {L : List (_root_.String × List _root_.String × Expr)}, safeOrder L = true →
    L.Pairwise (fun q q' => q.1 ∉ namesIn q'.2.2)
  | [], _ => .nil
  | q :: L, h => by
    simp only [safeOrder, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
    refine .cons (fun q' hq' hm => ?_) (safeOrder_pairwise (by simpa [safeOrder] using h.2))
    have := h.1 q' hq'
    rw [show (namesIn q'.2.2).contains q.1 = true by simpa using hm] at this
    cases this

/-- The `LET`s, none of an expression that names a `LET` before it, bind what `letEntry` says. -/
theorem den_wraps {U : Type u} (M : Model U) (ρ0 : Scope U) (e : Expr) :
    ∀ (L : List (_root_.String × List _root_.String × Expr)) (pre : Scope U),
      (∀ q ∈ L, ∀ y ∈ namesIn q.2.2, y ∉ pre.map (·.1)) →
      L.Pairwise (fun q q' => q.1 ∉ namesIn q'.2.2) →
      M.den (pre ++ ρ0) (L.foldr (fun (n, ps, w) acc => Expr.letIn n ps w acc) e) =
        M.den ((L.map (letEntry M ρ0)).reverse ++ pre ++ ρ0) e
  | [], pre, _, _ => by simp
  | q :: L, pre, h, hpw => by
    obtain ⟨n, ps, w⟩ := q
    have hq := h (n, ps, w) (.head _)
    have hag : ∀ as : List (Arg U), Model.Agree (M.bindParams ps as ++ (pre ++ ρ0)) (M.bindParams ps as ++ ρ0) w := fun as =>
      Model.Agree.append (fun y hy => by
        have := h (n, ps, w) (.head _) y (mentions_namesIn hy)
        rw [List.lookup_append, lookup_none_of' this]; rfl) _
    have e1 : M.den (pre ++ ρ0) w = M.den ρ0 w := Model.den_agree w fun y hy => by
      have := h (n, ps, w) (.head _) y (mentions_namesIn hy)
      rw [List.lookup_append, lookup_none_of' this]; rfl
    have key : M.den (pre ++ ρ0) (.letIn n ps w (L.foldr (fun (n, ps, w) acc => Expr.letIn n ps w acc) e)) =
        M.den (letEntry M ρ0 (n, ps, w) :: (pre ++ ρ0)) (L.foldr (fun (n, ps, w) acc => Expr.letIn n ps w acc) e) := by
      rw [Model.den]
      by_cases hp : ps.isEmpty = true
      · simp only [hp, ↓reduceIte, letEntry, e1]
      · simp only [hp, Bool.false_eq_true, ↓reduceIte, letEntry]
        have : (fun as => M.den (M.bindParams ps as ++ (pre ++ ρ0)) w) = fun as => M.den (M.bindParams ps as ++ ρ0) w :=
          funext fun as => Model.den_agree w (hag as)
        rw [this]
    simp only [List.foldr_cons]
    rw [key]
    have hpw' := List.pairwise_cons.1 hpw
    have ih := den_wraps M ρ0 e L (letEntry M ρ0 (n, ps, w) :: pre) (fun q' hq' y hy => by
      have := h q' (.tail _ hq') y hy
      have hn : y ≠ n := fun e' => hpw'.1 q' hq' (e' ▸ hy)
      simp only [List.map_cons, List.mem_cons, not_or]
      exact ⟨fun e' => hn (by simpa [letEntry] using e'), this⟩) hpw'.2
    rw [show (letEntry M ρ0 (n, ps, w) :: (pre ++ ρ0)) = (letEntry M ρ0 (n, ps, w) :: pre) ++ ρ0 from rfl, ih]
    simp [List.map_cons, List.reverse_cons, List.append_assoc]


theorem mem_dedupNames {y : _root_.String} : ∀ {l : List _root_.String}, y ∈ dedupNames l ↔ y ∈ l
  | [] => by simp [dedupNames]
  | x :: l => by
    have ih : y ∈ dedupNames l ↔ y ∈ l := mem_dedupNames
    simp only [dedupNames, List.foldr_cons] at ih ⊢
    by_cases hc : (List.foldr (fun n acc => if acc.contains n = true then acc else n :: acc) [] l).contains x = true
    · simp only [hc, ↓reduceIte]
      have hx : x ∈ List.foldr (fun n acc => if acc.contains n = true then acc else n :: acc) [] l := by simpa using hc
      rw [ih]
      constructor
      · exact fun h => List.mem_cons_of_mem _ h
      · intro h
        rcases List.mem_cons.1 h with rfl | h
        · exact ih.1 hx
        · exact h
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]

theorem nodup_dedupNames : ∀ {l : List _root_.String}, (dedupNames l).Nodup
  | [] => by simp [dedupNames]
  | x :: l => by
    have ih : (dedupNames l).Nodup := nodup_dedupNames
    simp only [dedupNames, List.foldr_cons] at ih ⊢
    by_cases hc : (List.foldr (fun n acc => if acc.contains n = true then acc else n :: acc) [] l).contains x = true
    · simp only [hc, ↓reduceIte]; exact ih
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      refine List.nodup_cons.2 ⟨fun h => hc (by simpa using h), ih⟩

/-- Names whose pairs agree on keys give each key's one value. -/
theorem lookup_of_mem_fun {α : Type _} : ∀ {l : List (_root_.String × α)},
    (∀ p ∈ l, ∀ p' ∈ l, p.1 = p'.1 → p = p') → ∀ {y : _root_.String} {a : α}, (y, a) ∈ l → l.lookup y = some a
  | [], _, _, _, h => by cases h
  | (k, b) :: l, hf, y, a, h => by
    by_cases e : y = k
    · subst e
      have : (y, a) = (y, b) := hf _ h _ (.head _) rfl
      obtain ⟨-, rfl⟩ := Prod.mk.inj this
      simp [List.lookup]
    · simp only [List.lookup, beq_false_of_ne e]
      refine lookup_of_mem_fun (fun p hp p' hp' => hf p (.tail _ hp) p' (.tail _ hp')) ?_
      rcases List.mem_cons.1 h with h | h
      · exact absurd (Prod.mk.inj h).1 e
      · exact h

theorem key_nodup {α β : Type _} : ∀ {l : List (α × β)}, (l.map (·.1)).Nodup →
    ∀ {p q : α × β}, p ∈ l → q ∈ l → p.1 = q.1 → p = q
  | [], _, _, _, hp, _, _ => by cases hp
  | r :: l, hn, p, q, hp, hq, he => by
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 hp with h1 | h1 <;> rcases List.mem_cons.1 hq with h2 | h2
    · rw [h1, h2]
    · exfalso; apply hn.1; rw [h1] at he; rw [he]; exact List.mem_map_of_mem (f := (·.1)) h2
    · exfalso; apply hn.1; rw [h2] at he; rw [← he]; exact List.mem_map_of_mem (f := (·.1)) h1
    · exact key_nodup hn.2 h1 h2 he

section Wrap
variable {U : Type u} {M : Model U} {ρ0 : Scope U} {defs : List (_root_.String × List _root_.String × Expr)}
  {T Mb : _root_.String → Bool}

/-- What the closures `wrapEnv` wraps around an expression bind is what `ρ` binds them to. -/
theorem wrapEnv_den : ∀ (f : _root_.Nat) {ρ : Env} {σ : Scope U} {τ : TScope U}, ClEnv M ρ0 defs T Mb ρ σ τ →
    ∀ {e E : Expr}, wrapEnv f ρ e = some E → M.den ρ0 E = M.den σ e
  | 0, _, _, _, _, _, _, h => by simp [wrapEnv] at h
  | f + 1, ρ, σ, τ, hc, e, E, h => by
    unfold wrapEnv at h
    split at h
    · cases h
    next hv =>
    obtain ⟨ws, hws, h⟩ := Option.bind_eq_some_iff.1 h
    have hsafe : wrapSafe (closureNames ρ e) ws = true := by
      cases hs : wrapSafe (closureNames ρ e) ws
      · simp [hs] at h
      · rfl
    simp only [hsafe, ↓reduceIte, Option.some.injEq] at h; subst h
    have hfst : ws.map (·.1) = closureNames ρ e := by
      simpa using optMapM_map (fun n q hq => wrapDef_fst hq) hws
    have hnd : (ws.map (·.1)).Nodup := by rw [hfst]; exact nodup_dedupNames
    -- each entry the `LET`s bind is what `ρ` binds its name to
    have hent : ∀ q ∈ ws, σ.lookup q.1 = some (letEntry M ρ0 q).2 := by
      intro q hq
      obtain ⟨n, hn, hd⟩ := optMapM_mem hws q hq
      have hq1 := wrapDef_fst hd
      unfold wrapDef at hd
      split at hd
      · next x d ρ' hl =>
        obtain ⟨σ', τ', hc', hs, -, -, -⟩ := hc.expr_lookup hl
        cases hw : wrapEnv f ρ' d with
        | none => simp [hw] at hd
        | some w =>
          simp only [hw, Option.map_some, Option.some.injEq] at hd; subst hd
          simp only [letEntry, List.isEmpty_nil, ↓reduceIte]
          rw [hs, wrapEnv_den f hc' hw]
      · next x ps d ρ' hl =>
        split at hd
        · cases hd
        · next hg =>
          simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false'] at hg
          obtain ⟨hps, hρ'⟩ := hg
          cases hd
          obtain ⟨-, σ', τ', hc', hs, -, -⟩ := hc.op_lookup hl
          have hρ'e : ρ' = [] := List.isEmpty_iff.1 (by simpa using hρ')
          subst hρ'e
          obtain ⟨rfl, -⟩ := hc'.nil_inv
          simp only [letEntry, hps, Bool.false_eq_true, ↓reduceIte]
          rw [hs]
      · cases hd
    have hlk : ∀ y ∈ closureNames ρ e, σ.lookup y = ((ws.map (letEntry M ρ0)).reverse ++ [] ++ ρ0).lookup y := by
      intro y hy
      rw [← hfst] at hy
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
      have hmem : (q.1, (letEntry M ρ0 q).2) ∈ (ws.map (letEntry M ρ0)).reverse :=
        List.mem_reverse.2 (List.mem_map.2 ⟨q, hq, rfl⟩)
      have hfun : ∀ p ∈ (ws.map (letEntry M ρ0)).reverse, ∀ p' ∈ (ws.map (letEntry M ρ0)).reverse, p.1 = p'.1 → p = p' := by
        intro p hp p' hp' he
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hp)
        obtain ⟨a', ha', rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hp')
        have : a = a' := key_nodup hnd ha ha' he
        rw [this]
      rw [hent q hq, List.append_nil, List.lookup_append, lookup_of_mem_fun hfun hmem]; rfl
    have hsafe' : ∀ q ∈ ws, ∀ y ∈ namesIn q.2.2, y ∉ ([] : Scope U).map (·.1) := fun q _ y _ => by simp
    have hd := den_wraps M ρ0 e ws [] hsafe' (safeOrder_pairwise hsafe)
    simp only [List.nil_append] at hd
    rw [hd]
    refine Model.den_agree e fun y hy => ?_
    by_cases hy' : y ∈ closureNames ρ e
    · exact (hlk y hy').symm
    · have hρy : ρ.lookup y = none := by
        cases hl : ρ.lookup y with
        | none => rfl
        | some d =>
          exfalso
          cases d with
          | val v =>
            apply hv
            unfold valNamed
            simp only [List.any_eq_true]
            exact ⟨y, mentions_namesIn hy, by simp [hl]⟩
          | expr d ρ' =>
            apply hy'
            unfold closureNames; rw [mem_dedupNames]
            exact List.mem_filter.2 ⟨mentions_namesIn hy, by simp [hl, Def.isClosure]⟩
          | op ps d ρ' =>
            apply hy'
            unfold closureNames; rw [mem_dedupNames]
            exact List.mem_filter.2 ⟨mentions_namesIn hy, by simp [hl, Def.isClosure]⟩
      obtain ⟨τb, -, hσ, -⟩ := hc.lookup_none hρy
      rw [hσ, List.append_assoc, List.nil_append, List.lookup_append, lookup_none_of']
      · rfl
      · intro hm
        apply hy'
        rw [← hfst]
        simp only [List.map_reverse, List.mem_reverse, List.map_map] at hm
        simpa [Function.comp_def, letEntry] using hm


theorem wrapEnv_nil (f : _root_.Nat) (e : Expr) : wrapEnv (f + 1) [] e = some e := by
  have h1 : valNamed [] e = false := by simp [valNamed, List.lookup]
  have hf : ∀ l : List _root_.String, l.filter (fun _ => false) = [] := fun l => by
    induction l <;> simp_all [List.filter]
  have h2 : closureNames [] e = [] := by simp [closureNames, List.lookup, dedupNames, hf]
  simp [wrapEnv, h1, h2, wrapSafe, safeOrder]

/-- What `wrapEnv` makes of an expression is it or a `LET`. -/
theorem wrapEnv_shape {f : _root_.Nat} {ρ : Env} {e E : Expr} (h : wrapEnv f ρ e = some E) :
    E = e ∨ ∃ n ps w b, E = .letIn n ps w b := by
  cases f with
  | zero => simp [wrapEnv] at h
  | succ f =>
    unfold wrapEnv at h
    split at h
    · cases h
    · obtain ⟨ws, -, h⟩ := Option.bind_eq_some_iff.1 h
      split at h
      · simp only [Option.some.injEq] at h; subst h
        cases ws with
        | nil => exact .inl rfl
        | cons q ws => obtain ⟨n, ps, w⟩ := q; exact .inr ⟨n, ps, w, _, rfl⟩
      · cases h

/-- No instance marks what `wrapEnv` makes of an expression no instance marks. -/
theorem enabledMarks_wrapEnv {f : _root_.Nat} {ρ : Env} {y y' : Expr} (h : wrapEnv f ρ y = some y')
    (hy : enabledMarks y = none) : enabledMarks y' = none := by
  rcases wrapEnv_shape h with rfl | ⟨n, ps, w, b, rfl⟩
  · exact hy
  · rfl

/-- An environment with no closure is empty. -/
theorem ClEnv.any_closure {ρ : Env} {σ : Scope U} {τ : TScope U} (h : ClEnv M ρ0 defs T Mb ρ σ τ)
    (hc : ρ.any (·.2.isClosure) = false) : ρ = [] := by
  cases h with
  | nil _ => rfl
  | expr _ _ _ _ => simp [Def.isClosure] at hc
  | op _ _ _ _ => simp [Def.isClosure] at hc

theorem leafAtomOf_enabled {ρ : Env} {σ : Scope U} {τ : TScope U} (hc : ClEnv M ρ0 defs T Mb ρ σ τ) {y y' : Expr}
    (h : wrapEnv 64 ρ y = some y') : leafAtomOf ρ (.op "ENABLED" [y]) = (.op "ENABLED" [y'], []) := by
  unfold leafAtomOf
  by_cases ha : ρ.any (·.2.isClosure) = true
  · simp [ha, h, enabledArg]
  · have ha' : ρ.any (·.2.isClosure) = false := by simpa using ha
    obtain rfl := hc.any_closure ha'
    rw [wrapEnv_nil] at h
    simp only [Option.some.injEq] at h; subst h
    simp [List.any, enabledArg]

theorem leafAtomOf_plain {ρ : Env} {σ : Scope U} {τ : TScope U} (hc : ClEnv M ρ0 defs T Mb ρ σ τ) {e e' : Expr}
    (hne : enabledArg e = none) (h : wrapEnv 64 ρ e = some e') : leafAtomOf ρ e = (e', []) := by
  unfold leafAtomOf
  by_cases ha : ρ.any (·.2.isClosure) = true
  · simp [ha, hne, h]
  · have ha' : ρ.any (·.2.isClosure) = false := by simpa using ha
    obtain rfl := hc.any_closure ha'
    rw [wrapEnv_nil] at h
    simp only [Option.some.injEq] at h; subst h
    simp [List.any]

end Wrap

/-- A part of a temporal formula the bridge reads as an atom: no instance marks an `ENABLED` in it,
and `wrapEnv` wraps the closures it names around it (of `ENABLED`, around an operator it applies). -/
def clLeaf (ρ : Env) (e : Expr) : Bool :=
  !marksIn e && match enabledArg e with
    | some y => (match y with | .op _ _ => true | _ => false) && (wrapEnv 64 ρ y).isSome && (ρ.lookup "ENABLED").isNone
    | none => (wrapEnv 64 ρ e).isSome

/-- An operator applied to the same arguments, read in scopes that look it up alike, means alike where the
arguments do and are neither names nor `LAMBDA`s. -/
theorem den_op_args {U : Type u} {M : Model U} {ρ ρ' : Scope U} {o : _root_.String} {y y' : Expr}
    (ho : ρ.lookup o = ρ'.lookup o) (hy : M.den ρ y = M.den ρ' y')
    (n1 : ∀ g, y ≠ .name g) (n2 : ∀ g, y' ≠ .name g) (l1 : ∀ ps b, y ≠ .lambda ps b) (l2 : ∀ ps b, y' ≠ .lambda ps b) :
    M.den ρ (.op o [y]) = M.den ρ' (.op o [y']) := by
  have e1 : M.denArgs ρ [y] = [.exp (M.den ρ y)] := by
    cases y with
    | name g => exact absurd rfl (n1 g)
    | lambda ps b => exact absurd rfl (l1 ps b)
    | _ => simp [Model.denArgs]
  have e2 : M.denArgs ρ' [y'] = [.exp (M.den ρ' y')] := by
    cases y' with
    | name g => exact absurd rfl (n2 g)
    | lambda ps b => exact absurd rfl (l2 ps b)
    | _ => simp [Model.denArgs]
  rw [Model.den, Model.den, ho, e1, e2, Model.denList_eq, Model.denList_eq]
  simp [hy]

theorem enabledArg_eq {e y : Expr} (h : enabledArg e = some y) : e = .op "ENABLED" [y] := by
  unfold enabledArg at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; rfl
  · cases h


section Check
variable (c : Ctx) (defs : List (_root_.String × List _root_.String × Expr)) (T Mb : _root_.String → Bool)
  (θ : Kinds) (O Rs : List _root_.String)

/-- Where `ρ` binds a name to a closure, the names `temW?` takes as temporal: those the module's
definitions give and `ρ` does not bind, and those `ρ` binds to an expression temporal wherever read. -/
def temT (ρ : Env) (y : _root_.String) : Bool := (T y && (ρ.lookup y).isNone) || visTemE ρ y

/-- The names that may be temporal where `ρ` binds some: the module's, and `ρ`'s temporal closures. -/
def quietMb (ρ : Env) (y : _root_.String) : Bool := Mb y || visTemE ρ y

/-- An expression a name is bound to by a closure: temporal wherever read, or quiet. -/
def admit? (ρ : Env) (a : Expr) : Bool := quiet? (quietMb Mb ρ) a || temW? (fun _ => false) a

/-- An argument that stays an expression (`toLtl` folds it to no value): an expression `admit?` finds
temporal or quiet, that no operator can be read as: neither a `LAMBDA` nor the name of one (a name bound by `ρ`, a definition
of no parameters, or one neither reserved nor defined, a variable). -/
def stayArg? (ρ : Env) (a : Expr) : Bool :=
  (match foldDef c (c.arg ρ a) with | .expr _ _ => true | _ => false) && admit? Mb ρ a &&
    match a with
    | .lambda .. => false
    | .name g => (ρ.lookup g).isSome || (defs.lookup g).any (·.1.isEmpty) || ((defs.lookup g).isNone && !reserved.contains g)
    | _ => true

/-- A part not temporal that `toLtl` writes as an atom with the closures it names wrapped around it. -/
def clLeafOk? (ρ : Env) (e : Expr) : Bool :=
  (constBool c ρ e).isNone && quiet? (quietMb Mb ρ) e && clLeaf ρ e

/-- A guard of a `CASE` read where `ρ` has closures: quiet, no instance marking an `ENABLED` in it, that `wrapEnv` wraps
the closures of `ρ` around (it may be a constant, or an `ENABLED`, which the wrapped guard then reads as `den` does) and,
in the empty environment the check of the guards reads it in (`caseEnv`), of the fragment. -/
def clGuard? (ρ : Env) (g : Expr) : Bool :=
  quiet? (quietMb Mb ρ) g && !marksIn g && match wrapEnv 64 ρ g with
    | some g' => !marksIn g' && leafOk? c θ O Rs [] g' &&
        (leaf c [] true g').atoms.all fun a => valsOk? Rs a.2 && atomOk? θ O Rs a.1
    | none => false

/-- Whether the bridge for closures covers `e` (`~e`, if not `pos`), as `toLtl` writes it of an environment `ρ` of
closures: the connectives, `[]`, `<>`, `~>`, `WF`, `SF` and `IF`; a name of a temporal definition, or of a closure
`ρ` binds to a temporal expression; an operator the module defines, its arguments expressions that stay so; a `LET`
of an expression that is temporal or quiet, or of an operator of a quiet expression; each part it reads as an atom
`clLeafOk?`. -/
def clOk? (ρ : Env) (pos : Bool) (e : Expr) (depth : _root_.Nat := 0) : Bool :=
  if !temporal c ρ 64 e then (match e with | .bool _ => true | _ => clLeafOk? c Mb ρ e) else
  if _h : depth > 1000 then false else
  temW? (temT T ρ) e && (match e with
    | .op o _ => (ρ.lookup o).isNone
    | _ => true) && match e with
  | .op "~" [a] => clOk? ρ (!pos) a depth
  | .op "/\\" [a, b] => clOk? ρ pos a depth && clOk? ρ pos b depth
  | .op "\\/" [a, b] => clOk? ρ pos a depth && clOk? ρ pos b depth
  | .op "=>" [a, b] => clOk? ρ (!pos) a depth && clOk? ρ pos b depth
  | .op "<=>" [a, b] => clOk? ρ (!pos) a depth && clOk? ρ pos b depth &&
      clOk? ρ (!pos) b depth && clOk? ρ pos a depth
  | .op "[]" [a] => clOk? ρ pos a depth
  | .op "<>" [a] => clOk? ρ pos a depth
  | .op "~>" [a, b] => clOk? ρ (!pos) a depth && clOk? ρ pos b depth
  | .op "WF_" [v, a] => clLeafOk? c Mb ρ (.op "ENABLED" [.op "<<A>>_" [a, v]]) &&
      clLeafOk? c Mb ρ (.op "<<A>>_" [a.unmark, v])
  | .op "SF_" [v, a] => clLeafOk? c Mb ρ (.op "ENABLED" [.op "<<A>>_" [a, v]]) &&
      clLeafOk? c Mb ρ (.op "<<A>>_" [a.unmark, v])
  | .op "IF" [p, a, b] => clLeafOk? c Mb ρ p && clOk? ρ pos a depth && clOk? ρ pos b depth
  | .case arms other => !arms.isEmpty && arms.all (fun q => clGuard? c Mb θ O Rs ρ q.1) &&
      arms.any (fun q => (constBool c ρ q.1).isNone) &&
      arms.attach.all (fun q => clOk? ρ pos q.1.2 depth) && (match other with | some o => clOk? ρ pos o depth | none => true)
  | .letIn x ps d body =>
    if ps.isEmpty then
      (match foldDef c (.expr d ρ) with | .expr _ _ => true | _ => false) && admit? Mb ρ d &&
        clOk? ((x, .expr d ρ) :: ρ) pos body depth
    else quiet? (quietMb Mb ρ) d && clOk? ((x, .op ps d ρ) :: ρ) pos body depth
  | .name x => match ρ.lookup x with
    | some (.expr d ρ') => clOk? ρ' pos d (depth + 1)
    | some _ => false
    | none => T x && match c.lookup ρ x with
      | some (.expr d []) => clOk? [] pos d (depth + 1)
      | _ => false
  | .op f args => T f && match c.lookup ρ f with
    | some (.op ps body []) =>
      ps.length == args.length && args.all (stayArg? c defs Mb ρ) &&
        clOk? (ps.zip (args.map (foldDef c ∘ c.arg ρ))) pos body (depth + 1)
    | _ => false
  | _ => false
termination_by (1001 - depth, sizeOf e)
decreasing_by all_goals first | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; assumption) | (apply Prod.Lex.right; split <;> simp <;> omega) | (apply Prod.Lex.right; simp; omega) | (apply Prod.Lex.right; have := List.sizeOf_lt_of_mem (Subtype.property ‹{x // x ∈ arms}›); have := pair_snd_lt (Subtype.val ‹{x // x ∈ arms}›); simp at *; omega)

end Check

section ClLeaf
variable {U : Type u} {M : Model U} {ι : _root_.String → U} {Γ : List (_root_.String × Val)}
  {defs : List (_root_.String × List _root_.String × Expr)} {T Mb : _root_.String → Bool}

/-- A part of a temporal formula that `clLeaf` accepts, as `toLtl` writes it, is its atom: it holds of a step
where `tden` reads the part as an atom of the scope the environment makes. -/
theorem leafAtom_cl {c : Ctx} {ρ : Env} {σ : Scope U} {τ : TScope U}
    (hc : ClEnv M (M.scopeRec (M.constScope ι Γ ++ M.preludeScope) defs) defs T Mb ρ σ τ) {pos : Bool} {e : Expr}
    (hn : constBool c ρ e = none) (hl : clLeaf ρ e = true) (b : Behavior U) :
    (leafAtom c ρ pos e).Sat (AtomSat M ι (M.constScope ι Γ) defs) b ↔ (M.atom σ e b ↔ pos = true) := by
  unfold leafAtom
  rw [hn]
  simp only [Ltl.Sat, AtomSat]
  unfold clLeaf at hl
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hl
  obtain ⟨hmk, hl⟩ := hl
  rw [M.atom_plain hmk]
  suffices key : M.holds (atomIn M ι (M.constScope ι Γ) defs (leafAtomOf ρ e).2 (leafAtomOf ρ e).1 ⟨b 0, b 1, false⟩) ↔
      M.holds (M.den σ e ⟨b 0, b 1, false⟩) by rw [key]
  cases hea : enabledArg e with
  | none =>
    rw [hea] at hl
    obtain ⟨e', he'⟩ := Option.isSome_iff_exists.1 hl
    rw [leafAtomOf_plain hc hea he']
    have hnE : ∀ z, e' = .op "ENABLED" [z] → enabledMarks z = none := by
      intro z hz
      rcases wrapEnv_shape he' with rfl | ⟨n, ps, w', b', rfl⟩
      · rw [hz] at hea; simp [enabledArg] at hea
      · cases hz
    rw [atomIn_of_none hnE, semIn_nil, Model.sem, wrapEnv_den 64 hc he']
  | some y =>
    rw [hea] at hl
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hl
    obtain ⟨⟨hy, hw⟩, hE⟩ := hl
    obtain ⟨y', hy'⟩ := Option.isSome_iff_exists.1 hw
    obtain rfl := enabledArg_eq hea
    rw [leafAtomOf_enabled hc hy']
    have hm : enabledMarks y = none := by
      simpa [marksIn] using hmk
    have hm' := enabledMarks_wrapEnv hy' hm
    rw [atomIn_of_none (fun z hz => by
      simp only [Expr.op.injEq, List.cons.injEq, and_true, true_and] at hz; subst hz; exact hm'),
      semIn_nil, Model.sem]
    obtain ⟨τb, -, hσ, -⟩ := hc.lookup_none hE
    have hden := wrapEnv_den 64 hc hy'
    cases y with
    | op o args =>
      have hshape : (∀ g, y' ≠ .name g) ∧ (∀ ps b', y' ≠ .lambda ps b') := by
        rcases wrapEnv_shape hy' with rfl | ⟨n', ps', w', b', rfl⟩
        · exact ⟨fun g h => Expr.noConfusion h, fun ps b h => Expr.noConfusion h⟩
        · exact ⟨fun g h => Expr.noConfusion h, fun ps b h => Expr.noConfusion h⟩
      exact Iff.of_eq (congrArg (fun f => M.holds (f ⟨b 0, b 1, false⟩))
        (den_op_args hσ.symm hden hshape.1 (fun g h => Expr.noConfusion h) hshape.2
          (fun ps b' h => Expr.noConfusion h)))
    | _ => simp at hy

/-- `TRUE` and `FALSE` as a part of a temporal formula are their values. -/
theorem atom_bool {σ : Scope U} {g : Bool} (b : Behavior U) : M.atom σ (.bool g) b ↔ g = true := by
  rw [M.atom_plain (by simp [marksIn])]
  cases g <;> simp [Model.den]
  · exact M.falseE
  · exact rfl

theorem wrapEnv_bool {ρ : Env} {g : Bool} : wrapEnv 64 ρ (.bool g) = some (.bool g) := by
  rw [show (64 : _root_.Nat) = 63 + 1 from rfl, wrapEnv]
  simp [valNamed, closureNames, namesIn, dedupNames, wrapSafe, safeOrder]

theorem constBool_bool {w : World} {n : _root_.Nat} {ρ : Env} {g g' : Bool}
    (h : constBool (tie Oracle.exec w n) ρ (.bool g) = some g') : g' = g := by
  cases n with
  | zero => simp [constBool, Ctx.constLevel, tie, Except.toOption, bind, Except.bind] at h
  | succ n =>
    have : (tie Oracle.exec w (n + 1)).ev .empty ρ (.bool g) = .ok (.bool g) := by
      show Val.canon <$> (tie Oracle.exec w n).eval .empty ρ (.bool g) = _
      simp [Ctx.eval, Val.canon]
      rfl
    simp only [constBool, Ctx.constLevel, this] at h
    simp [Except.toOption, bind, Except.bind, asBool] at h
    exact (Option.some.inj h).symm

theorem leafAtomOf_bool {ρ : Env} {g : Bool} : (leafAtomOf ρ (.bool g)).1 = .bool g := by
  unfold leafAtomOf
  split
  · simp [enabledArg, wrapEnv_bool]
  · rfl

/-- The literals `TRUE` and `FALSE`, as `toLtl` writes them, hold where `tden` says they do. -/
theorem leafAtom_bool {σ : Scope U} {w : World} {n : _root_.Nat} {ρ : Env} {pos g : Bool} (b : Behavior U) :
    (leafAtom (tie Oracle.exec w n) ρ pos (.bool g)).Sat (AtomSat M ι (M.constScope ι Γ) defs) b ↔
      (M.atom σ (.bool g) b ↔ pos = true) := by
  rw [atom_bool]
  unfold leafAtom
  cases hc : constBool (tie Oracle.exec w n) ρ (.bool g) with
  | some g' =>
    obtain rfl := constBool_bool hc
    cases g' <;> cases pos <;> simp [Ltl.Sat]
  | none =>
    simp only [Ltl.Sat, AtomSat]
    have key : M.holds (atomIn M ι (M.constScope ι Γ) defs (leafAtomOf ρ (.bool g)).2 (leafAtomOf ρ (.bool g)).1
        ⟨b 0, b 1, false⟩) ↔ g = true := by
      rw [leafAtomOf_bool, atomIn_of_none (fun y h => by cases h)]
      unfold semIn
      cases g <;> simp [Model.den]
      · exact M.falseE
      · exact rfl
    rw [key]

end ClLeaf

theorem foldDef_stay {c : Ctx} {ρ : Env} {d : Expr} (h : (match foldDef c (.expr d ρ) with | .expr _ _ => true | _ => false) = true) :
    foldDef c (.expr d ρ) = .expr d ρ := by
  by_cases hl : c.constLevel 100 ρ d = true
  · cases hv : c.ev .empty ρ d with
    | ok v => simp [foldDef, hl, hv] at h
    | error e => simp [foldDef, hl, hv]
  · simp [foldDef, hl]

section Params
variable {U : Type u} {M : Model U} {ι : _root_.String → U} {Γ : List (_root_.String × Val)}
  {defs : List (_root_.String × List _root_.String × Expr)} {T Mb : _root_.String → Bool}

/-- No name an environment of closures binds is bound to a value. -/
theorem ClEnv.no_val {ρ : Env} {σ : Scope U} {τ : TScope U}
    (h : ClEnv M (M.scopeRec (M.constScope ι Γ ++ M.preludeScope) defs) defs T Mb ρ σ τ) {g : _root_.String} {v : Val} :
    ρ.lookup g ≠ some (.val v) := by
  induction h with
  | nil _ => simp [List.lookup]
  | @expr x d ρ' σ' τ' ρ σ τ _ _ _ _ _ ih =>
    by_cases e : g = x
    · subst e; simp [List.lookup]
    · simpa [List.lookup, beq_false_of_ne e] using ih
  | @op x ps d ρ' σ' τ' ρ σ τ _ _ _ _ _ ih =>
    by_cases e : g = x
    · subst e; simp [List.lookup]
    · simpa [List.lookup, beq_false_of_ne e] using ih

theorem arg_stay_expr {c : Ctx} {ρ : Env} {a : Expr}
    (h : (match foldDef c (c.arg ρ a) with | .expr _ _ => true | _ => false) = true) :
    c.arg ρ a = .expr a ρ ∧ foldDef c (.expr a ρ) = .expr a ρ := by
  rcases arg_cases c ρ a with e | ⟨ps, d, ρ', e⟩
  · rw [e] at h ⊢; exact ⟨rfl, foldDef_stay h⟩
  · rw [e] at h; simp [foldDef] at h

theorem denArgs_stay {σ : Scope U} : ∀ {args : List Expr},
    (∀ a ∈ args, (∀ ps b, a ≠ .lambda ps b) ∧ ∀ g, a = .name g → ∀ f, σ.lookup g ≠ some (.op f)) →
    M.denArgs σ args = args.map fun a => Arg.exp (M.den σ a)
  | [], _ => rfl
  | a :: args, h => by
    have ih := denArgs_stay (fun a' ha' => h a' (.tail _ ha'))
    obtain ⟨hl, hn⟩ := h a (.head _)
    rw [List.map_cons, ← ih]
    cases a with
    | lambda ps b => exact absurd rfl (hl ps b)
    | name g =>
      cases hσ : σ.lookup g with
      | none => simp [Model.denArgs, hσ]
      | some m =>
        cases m with
        | exp e => simp [Model.denArgs, hσ]
        | op f => exact absurd hσ (hn g rfl f)
    | _ => simp [Model.denArgs]

theorem targ_stay {σ : Scope U} {τ : TScope U} {a : Expr} {te : TProp U} {tb : Scope U → TScope U → TProp U}
    (hl : ∀ ps b, a ≠ .lambda ps b) (hn : ∀ g, a = .name g → ∀ f, σ.lookup g ≠ some (.op f)) :
    M.targ σ τ a te tb = if tem τ a then some (true, fun _ _ => te) else none := by
  unfold Model.targ
  cases a with
  | lambda ps b => exact absurd rfl (hl ps b)
  | name g =>
    cases hσ : σ.lookup g with
    | none => simp [hσ]
    | some m =>
      cases m with
      | exp e => simp [hσ]
      | op f => exact absurd hσ (hn g rfl f)
  | _ => rfl

theorem bindTemporal_stay {σ : Scope U} {τ : TScope U} : ∀ (ps : List _root_.String) (args : List Expr),
    ps.length = args.length →
    (∀ a ∈ args, (∀ ps b, a ≠ .lambda ps b) ∧ ∀ g, a = .name g → ∀ f, σ.lookup g ≠ some (.op f)) →
    bindTemporal ps (args.map fun e => M.targ σ τ e (M.tden σ τ e) (fun ρ τ => M.tdenLam ρ τ e)) =
      ps.zip (args.map fun a => (if tem τ a then some (true, fun _ _ => M.tden σ τ a) else none))
  | [], args, hl, _ => by
    cases args with
    | nil => rfl
    | cons => simp at hl
  | p :: ps, args, hl, h => by
    cases args with
    | nil => simp at hl
    | cons a args =>
      obtain ⟨h1, h2⟩ := h a (.head _)
      simp only [List.map_cons, Model.bindTemporal, List.zip_cons_cons]
      rw [targ_stay h1 h2, bindTemporal_stay ps args (by simpa using hl) (fun a' ha' => h a' (.tail _ ha'))]
      by_cases ht : tem τ a = true <;> simp [ht]

theorem zip_lookup_not_mem {α : Type _} {y : _root_.String} : ∀ {ps : List _root_.String} {l : List α}, y ∉ ps →
    (ps.zip l).lookup y = none
  | [], _, _ => rfl
  | p :: ps, [], _ => rfl
  | p :: ps, d :: l, h => by
    simp only [List.mem_cons, not_or] at h
    simp only [List.zip_cons_cons, List.lookup, beq_false_of_ne h.1]
    exact zip_lookup_not_mem h.2

/-- The parameters of an operator of the module bound to expressions that stay so. -/
theorem ClEnv.params {ρ : Env} {σ : Scope U} {τ : TScope U} {τo : TScope U}
    (hc : ClEnv M (M.scopeRec (M.constScope ι Γ ++ M.preludeScope) defs) defs T Mb ρ σ τ)
    (hb : Model.WScope M (M.scopeRec (M.constScope ι Γ ++ M.preludeScope) defs) defs T Mb τo) :
    ∀ (ps : List _root_.String) (args : List Expr), ps.length = args.length →
      (∀ a ∈ args, (tem τ a = true → temW? (fun _ => false) a = true) ∧
        ∀ y, T y = true → ρ.lookup y = none → Mentions y a → Spec.tflag τ y = true) →
      ClEnv M (M.scopeRec (M.constScope ι Γ ++ M.preludeScope) defs) defs T Mb
        (ps.zip (args.map fun a => Def.expr a ρ))
        (ps.zip (args.map fun a => Meaning.exp (M.den σ a)) ++ M.scopeRec (M.constScope ι Γ ++ M.preludeScope) defs)
        (ps.zip (args.map fun a => (if tem τ a then some (true, fun _ _ => M.tden σ τ a) else none)) ++ τo)
  | [], args, hl, _ => by
    cases args with
    | nil => exact .nil hb
    | cons => simp at hl
  | p :: ps, args, hl, h => by
    cases args with
    | nil => simp at hl
    | cons a args =>
      obtain ⟨h1, h2⟩ := h a (.head _)
      have ih := ClEnv.params hc hb ps args (by simpa using hl) (fun a' ha' => h a' (.tail _ ha'))
      simp only [List.map_cons, List.zip_cons_cons, List.cons_append]
      exact ClEnv.expr hc ih h1 h2

/-- A name that is neither reserved nor defined is no operator of the module's scope. -/
theorem ModOk.lookup_var {θ : Kinds} {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) (hM : M.Axioms)
    {y : _root_.String} (hr : y ∉ reserved) (hd : y ∉ defs.map (·.1)) :
    ∀ f, (M.scopeRec (M.constScope ι Γ ++ M.preludeScope) defs).lookup y ≠ some (.op f) := by
  have hp : y ∉ prelude.map (·.1) := fun h => hr (by simp [reserved, h])
  have hb := M.built_scopeRec hM (N := 0) (R := fun x => θ.recs x = true ∧ cyclic? (constEnv Γ ++ defsEnv defs) x = true)
    (Fx := FixRun θ (opsOf defs S) Rs) (M.constScope ι Γ ++ M.preludeScope) (mo.good ι) defs
    (fun g hg hi => (mo.hm g hg hi).elim (fun h' => .inl fun q hq => ⟨(h' q hq).1, (h' q hq).2⟩) (fun fr => .inr ⟨fr.data, fr⟩))
    mo.hpa fun q hq => (mo.hr q hq).1
  intro f hf
  have hκ : (M.constScope ι Γ).lookup y = (Γ.lookup y).map fun v => Meaning.exp fun _ => M.ofVal ι v :=
    lookup_map_snd (fun v => Meaning.exp fun _ => M.ofVal ι v) y Γ
  rw [hb.lookup hd, List.lookup_append, hκ, preludeScope_none hp] at hf
  cases hg : Γ.lookup y <;> simp [hg] at hf

/-- Arguments `stayArg?` accepts are neither `LAMBDA`s nor names that the scope reads as operators. -/
theorem stay_args_plain {θ : Kinds} {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) (hM : M.Axioms) {c : Ctx} {ρ : Env}
    {σ : Scope U} {τ : TScope U}
    (hc : ClEnv M (M.scopeRec (M.constScope ι Γ ++ M.preludeScope) defs) defs T Mb ρ σ τ) {args : List Expr}
    (hs : ∀ a ∈ args, stayArg? c defs Mb ρ a = true) :
    ∀ a ∈ args, (∀ ps b, a ≠ .lambda ps b) ∧ ∀ g, a = .name g → ∀ f, σ.lookup g ≠ some (.op f) := by
  intro a ha
  have h := hs a ha
  unfold stayArg? at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hA, -⟩, hC⟩ := h
  refine ⟨fun ps b e => by subst e; simp at hC, fun g e f hf => ?_⟩
  subst e
  by_cases hρ : (ρ.lookup g).isSome = true
  · obtain ⟨d0, hd0⟩ := Option.isSome_iff_exists.1 hρ
    cases d0 with
    | val v => exact hc.no_val hd0
    | expr d ρ' =>
      obtain ⟨σ', τ', -, hσ, -⟩ := hc.expr_lookup hd0
      rw [hσ] at hf; cases hf
    | op ps d ρ' =>
      obtain ⟨hps, -⟩ := hc.op_lookup hd0
      have := (arg_stay_expr hA).1
      unfold Ctx.arg at this
      simp only [hd0, Option.some_or] at this
      cases ps with
      | nil => exact hps rfl
      | cons p ps => simp at this
  · have hn : ρ.lookup g = none := by
      cases hh : ρ.lookup g with
      | none => rfl
      | some _ => simp [hh] at hρ
    simp only [hρ, Bool.false_or, Bool.false_eq_true] at hC
    cases hl : defs.lookup g with
    | none =>
      simp only [hl, Option.any_none, Option.isNone_none, Bool.false_or, Bool.true_and, Bool.not_eq_true',
        Bool.not_eq_eq_eq_not, Bool.not_true] at hC
      obtain ⟨τb, -, hσ, -⟩ := hc.lookup_none hn
      exact mo.lookup_var hM (by simpa using hC) (lookup_none_iff.1 hl) f (hσ ▸ hf)
    | some q =>
      obtain ⟨ps', d'⟩ := q
      simp only [hl, Option.any_some, Option.isNone_some, Bool.false_and, Bool.or_false, List.isEmpty_iff] at hC
      subst hC
      have hm : (g, [], d') ∈ defs := mem_of_lookup hl
      obtain ⟨-, Δ₀, hlk, -⟩ := mo.lookup_def hm (M.constScope ι Γ ++ M.preludeScope) hM
      obtain ⟨τb, -, hσ, -⟩ := hc.lookup_none hn
      rw [hσ, hlk] at hf; cases hf

end Params

section ClBridge
variable {U : Type u} {M : Model U} (hM : M.Axioms) {ι : _root_.String → U} (hι : M.Fresh ι)
  {θ : Kinds} {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
  {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) (hw : ∀ p ∈ Γ, M.Wf ι p.2)
  {w : World} (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x) (hwv : w.vars = vars)
  (hE : EnabledOk M ι θ w.defs w)
  {n : _root_.Nat} {T Mb : _root_.String → Bool}

local notation "ρ0" => M.scopeRec (M.constScope ι Γ ++ M.preludeScope) defs

/-- A closure that is temporal wherever it is read is a temporal name of the scope. -/
theorem ClEnv.visTem_tflag {ρ : Env} {σ : Scope U} {τ : TScope U} (h : ClEnv M ρ0 defs T Mb ρ σ τ) {y : _root_.String}
    (hv : visTemE ρ y = true) : Spec.tflag τ y = true := by
  unfold visTemE at hv
  cases hl : ρ.lookup y with
  | none => simp [hl] at hv
  | some d =>
    cases d with
    | val v => simp [hl] at hv
    | op ps d ρ' => simp [hl] at hv
    | expr d ρ' =>
      rw [hl] at hv
      obtain ⟨σ', τ', -, -, hτ, -, -⟩ := h.expr_lookup hl
      have ht : tem τ' d = true := temW_sound (fun y hy => by simp at hy) hv
      simp [Spec.tflag, hτ, ht]

theorem admit_tem {ρ : Env} {σ : Scope U} {τ : TScope U} (h : ClEnv M ρ0 defs T Mb ρ σ τ) {a : Expr}
    (ha : admit? Mb ρ a = true) : tem τ a = true → temW? (fun _ => false) a = true := by
  intro ht
  unfold admit? at ha
  rcases Bool.or_eq_true_iff.1 ha with hq | hq
  · have hMb : ∀ y, Spec.tflag τ y = true → quietMb Mb ρ y = true := fun y hy => by
      rcases h.tflag hy with ⟨-, hm⟩ | hv
      · simp [quietMb, hm]
      · simp [quietMb, hv]
    rw [quiet_sound hMb hq] at ht; cases ht
  · exact hq

theorem clLeafOk?_iff {c : Ctx} {ρ : Env} {e : Expr} (h : clLeafOk? c Mb ρ e = true) :
    constBool c ρ e = none ∧ quiet? (quietMb Mb ρ) e = true ∧ clLeaf ρ e = true := by
  unfold clLeafOk? at h
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem clGuard?_iff {c : Ctx} {Mb : _root_.String → Bool} {θ : Kinds} {O Rs : List _root_.String} {ρ : Env} {g : Expr}
    (h : clGuard? c Mb θ O Rs ρ g = true) :
    marksIn g = false ∧ ∃ g', wrapEnv 64 ρ g = some g' ∧ marksIn g' = false ∧ leafOk? c θ O Rs [] g' = true ∧
      ((leaf c [] true g').atoms.all fun a => valsOk? Rs a.2 && atomOk? θ O Rs a.1) = true := by
  unfold clGuard? at h
  split at h
  · next g' hg' =>
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨h.1.2, g', hg', h.2.1.1, h.2.1.2, h.2.2⟩
  · simp at h

theorem pairs_mem_right {β γ : Type} {R : β → γ → Prop} : ∀ {l : List β} {r : List γ}, Pairs R l r →
    ∀ y ∈ r, ∃ x ∈ l, R x y
  | _, _, .nil, y, hy => by cases hy
  | _, _, .cons h hp, y, hy => by
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨_, .head _, h⟩
    · obtain ⟨x, hx, hr⟩ := pairs_mem_right hp y hy
      exact ⟨x, .tail _ hx, hr⟩

theorem pairs_mem_left {β γ : Type} {R : β → γ → Prop} : ∀ {l : List β} {r : List γ}, Pairs R l r →
    ∀ x ∈ l, ∃ y ∈ r, R x y
  | _, _, .nil, x, hx => by cases hx
  | _, _, .cons h hp, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨_, .head _, h⟩
    · obtain ⟨y, hy, hr⟩ := pairs_mem_left hp x hx
      exact ⟨y, .tail _ hy, hr⟩

/-- Of lists paired, what is computed of the elements of each is equal where the pairs agree on it. -/
theorem pairs_map_eq {β γ δ : Type} {R : β → γ → Prop} {f : β → δ} {f' : γ → δ} (hf : ∀ x y, R x y → f x = f' y) :
    ∀ {l : List β} {r : List γ}, Pairs R l r → l.map f = r.map f'
  | _, _, .nil => rfl
  | _, _, .cons h hp => by simp only [List.map_cons, hf _ _ h, pairs_map_eq hf hp]

theorem pairs_comp {β γ δ : Type} {R : β → δ → Prop} {S : β → γ → Prop} {R' : γ → δ → Prop}
    (h : ∀ x y z, S x y → R x z → R' y z) :
    ∀ {l : List β} {l' : List γ} {r : List δ}, Pairs S l l' → Pairs R l r → Pairs R' l' r
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons hs hp, .cons hr hq => .cons (h _ _ _ hs hr) (pairs_comp h hp hq)

/-- Guards that leave no value open, read as the guards of arms that agree with them are. -/
theorem settledE_pairs {G G' : Expr → Prop} {o : Bool} {arms arms' : List (Expr × Expr)}
    (hp : Pairs (fun q q' => q'.2 = q.2 ∧ (G' q'.1 ↔ G q.1)) arms arms') :
    SettledE G' arms' o ↔ SettledE G arms o := by
  induction hp with
  | nil => exact Iff.rfl
  | @cons q q' l l' hr hp ih =>
    obtain ⟨g, a⟩ := q
    obtain ⟨g', a'⟩ := q'
    obtain ⟨h2, h1⟩ := hr
    simp only at h2 h1
    subst h2
    have hall : (∀ x ∈ l', ¬ x.2.same a' = true → ¬ G' x.1) ↔ (∀ x ∈ l, ¬ x.2.same a' = true → ¬ G x.1) := by
      constructor
      · intro H x hx hs hg
        obtain ⟨y, hy, e2, e1⟩ := pairs_mem_left hp x hx
        exact H y hy (by rw [e2]; exact hs) (e1.2 hg)
      · intro H y hy hs hg
        obtain ⟨x, hx, e2, e1⟩ := pairs_mem_right hp y hy
        exact H x hx (by rw [← e2]; exact hs) (e1.1 hg)
    simp only [SettledE, h1, ih, hall]

theorem wrapArms_of {ρ : Env} : ∀ {arms : List (Expr × Expr)}, (∀ q ∈ arms, (wrapEnv 64 ρ q.1).isSome = true) →
    ∃ arms', wrapArms ρ arms = some arms' ∧
      Pairs (fun q q' => wrapEnv 64 ρ q.1 = some q'.1 ∧ q'.2 = q.2) arms arms'
  | [], _ => ⟨[], rfl, .nil⟩
  | q :: arms, h => by
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 (h q (.head _))
    obtain ⟨arms', ha, hp⟩ := wrapArms_of (arms := arms) fun q' hq' => h q' (.tail _ hq')
    refine ⟨(g, q.2) :: arms', ?_, .cons ⟨hg, rfl⟩ hp⟩
    have ha' : arms.mapM (fun q => (wrapEnv 64 ρ q.1).map fun g => (g, q.2)) = some arms' := ha
    simp [wrapArms, List.mapM_cons, hg, ha']

/-- The arms of a `CASE` the guards of which `wrapEnv` wraps, `caseEnv` reads in the empty environment, paired with
the arms they were. -/
theorem caseEnv_pairs {ρ : Env} {σ : Scope U} {τ : TScope U} (hc : ClEnv M ρ0 defs T Mb ρ σ τ)
    {arms : List (Expr × Expr)} (h : ∀ q ∈ arms, (wrapEnv 64 ρ q.1).isSome = true) :
    ∃ arms', caseEnv ρ arms = ([], arms') ∧
      Pairs (fun q q' => wrapEnv 64 ρ q.1 = some q'.1 ∧ q'.2 = q.2) arms arms' := by
  by_cases ha : ρ.any (·.2.isClosure) = true
  · obtain ⟨arms', hw, hp⟩ := wrapArms_of h
    exact ⟨arms', by unfold caseEnv; simp [ha, hw], hp⟩
  · have ha' : ρ.any (·.2.isClosure) = false := by simpa using ha
    obtain rfl := hc.any_closure ha'
    refine ⟨arms, caseEnv_vals ha' arms, ?_⟩
    clear h
    induction arms with
    | nil => exact .nil
    | cons q l ih => exact .cons ⟨wrapEnv_nil 63 q.1, rfl⟩ ih

include hM hι mo hw hwd hwv hE in
/-- The formula `toLtl` writes of a formula `clOk?` covers, of an environment of closures, holds of a behavior just where
`tden` says the formula does. -/
theorem toLtl_tden_cl (ρ : Env) {σ : Scope U} {τ : TScope U} (hc : ClEnv M ρ0 defs T Mb ρ σ τ) (pos : Bool) (e : Expr)
    (depth : _root_.Nat) {f : Formula} {Z : Calm}
    (h : toLtl (tie Oracle.exec w n) ρ pos e depth Z = .ok f)
    (hb : clOk? (tie Oracle.exec w n) defs T Mb θ (opsOf defs S) Rs ρ pos e depth = true)
    (hT : ∀ y, T y = true → ρ.lookup y = none → Mentions y e → tflag τ y = true) (b : Behavior U)
    (hS : CalmIn M ι Γ defs (tie Oracle.exec w n) (AtomOkP θ (opsOf defs S) Rs vars defs) Z b := by assumption) :
    f.Sat (AtomSat M ι (M.constScope ι Γ) defs) b ↔ (M.tden σ τ e b ↔ pos = true) := by
  have hMb : ∀ y, tflag τ y = true → quietMb Mb ρ y = true := fun y hy => by
    rcases hc.tflag hy with ⟨-, hm⟩ | hv
    · simp [quietMb, hm]
    · simp [quietMb, hv]
  unfold toLtl at h
  unfold clOk? at hb
  cases ht : temporal (tie Oracle.exec w n) ρ 64 e
  · simp only [ht, Bool.not_false, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h hb
    subst h
    cases e with
    | bool g =>
      rw [tden_quiet M (quiet_sound hMb (show quiet? (quietMb Mb ρ) (.bool g) = true from rfl))]
      exact leafAtom_bool b
    | _ =>
      obtain ⟨hn, hq, hl⟩ := clLeafOk?_iff hb
      rw [tden_quiet M (quiet_sound hMb hq)]
      exact leafAtom_cl hc hn hl b
  simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h hb
  by_cases hd : depth > 1000
  · simp [hd] at hb
  simp only [hd, dite_false, Bool.and_eq_true] at h hb
  obtain ⟨⟨hW, hop⟩, hb⟩ := hb
  have htem : tem τ e = true := temW_sound (fun y hy hm => by
      simp only [temT, Bool.or_eq_true, Bool.and_eq_true, Option.isNone_iff_eq_none] at hy
      rcases hy with ⟨hy, hl⟩ | hv
      · exact hT y hy hl hm
      · exact hc.visTem_tflag hv) hW
  have hcon : ∀ o args, e = .op o args → o ∈ connectives → τ.lookup o = none := by
    rintro o args rfl ho
    simp only [Option.isNone_iff_eq_none] at hop
    obtain ⟨τb, hk, -, hτ⟩ := hc.lookup_none hop
    rw [hτ]; obtain ⟨_, -, hcn, -⟩ := hk; exact hcn o ho
  have sub : ∀ {o args a}, e = .op o args → a ∈ args →
      ∀ y, T y = true → ρ.lookup y = none → Mentions y a → tflag τ y = true :=
    fun he ha y hy hl hm => hT y hy hl (he ▸ .arg ha hm)
  split at h
  · -- ~a
    next a =>
    rw [toLtl_tden_cl ρ hc (!pos) a depth h hb (sub rfl (.head _)) b,
      tden_prim M htem (hcon _ _ rfl (by simp [connectives])) (by decide)]
    cases pos <;> simp [Model.tprim]
  · -- a /\ g
    next a g =>
    obtain ⟨F, hF, h⟩ := bind_ok h
    obtain ⟨G, hG, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    try simp only [Bool.and_eq_true] at hb
    have iF := toLtl_tden_cl ρ hc pos a depth hF hb.1 (sub rfl (.head _)) b
    have iG := toLtl_tden_cl ρ hc pos g depth hG hb.2 (sub rfl (.tail _ (.head _))) b
    rw [tden_prim M htem (hcon _ _ rfl (by simp [connectives])) (by decide)]
    simp only [Model.tprim, List.map_cons, List.map_nil]
    cases pos
    · simp only [Bool.false_eq_true, ↓reduceIte, Ltl.disj_sat, iF, iG]
      by_cases hA : M.tden σ τ a b <;> simp [hA]
    · simp only [↓reduceIte, Ltl.conj_sat, iF, iG]; simp
  · -- a \/ g
    next a g =>
    obtain ⟨F, hF, h⟩ := bind_ok h
    obtain ⟨G, hG, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    try simp only [Bool.and_eq_true] at hb
    have iF := toLtl_tden_cl ρ hc pos a depth hF hb.1 (sub rfl (.head _)) b
    have iG := toLtl_tden_cl ρ hc pos g depth hG hb.2 (sub rfl (.tail _ (.head _))) b
    rw [tden_prim M htem (hcon _ _ rfl (by simp [connectives])) (by decide)]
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
    have iF := toLtl_tden_cl ρ hc (!pos) a depth hF hb.1 (sub rfl (.head _)) b
    have iG := toLtl_tden_cl ρ hc pos g depth hG hb.2 (sub rfl (.tail _ (.head _))) b
    rw [tden_prim M htem (hcon _ _ rfl (by simp [connectives])) (by decide)]
    simp only [Model.tprim, List.map_cons, List.map_nil]
    cases pos
    · simp only [Bool.false_eq_true, ↓reduceIte, Ltl.conj_sat, iF, iG]; simp
    · simp only [↓reduceIte, Ltl.disj_sat, iF, iG]
      by_cases hA : M.tden σ τ a b <;> simp [hA]
  · -- a <=> g
    next a g =>
    obtain ⟨F1, hF1, h⟩ := bind_ok h
    obtain ⟨G1, hG1, h⟩ := bind_ok h
    obtain ⟨F2, hF2, h⟩ := bind_ok h
    obtain ⟨G2, hG2, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    try simp only [Bool.and_eq_true] at hb
    have i1 := toLtl_tden_cl ρ hc (!pos) a depth hF1 hb.1.1.1 (sub rfl (.head _)) b
    have i2 := toLtl_tden_cl ρ hc pos g depth hG1 hb.1.1.2 (sub rfl (.tail _ (.head _))) b
    have i3 := toLtl_tden_cl ρ hc (!pos) g depth hF2 hb.1.2 (sub rfl (.tail _ (.head _))) b
    have i4 := toLtl_tden_cl ρ hc pos a depth hG2 hb.2 (sub rfl (.head _)) b
    rw [tden_prim M htem (hcon _ _ rfl (by simp [connectives])) (by decide)]
    simp only [Model.tprim, List.map_cons, List.map_nil]
    cases pos
    · simp only [Bool.false_eq_true, ↓reduceIte, Ltl.conj_sat, Ltl.disj_sat, i1, i2, i3, i4]
      by_cases hA : M.tden σ τ a b <;>
        by_cases hB : M.tden σ τ g b <;> simp [hA, hB]
    · simp only [↓reduceIte, Ltl.conj_sat, Ltl.disj_sat, i1, i2, i3, i4]
      by_cases hA : M.tden σ τ a b <;>
        by_cases hB : M.tden σ τ g b <;> simp [hA, hB]
  · -- []a
    next a =>
    obtain ⟨F, hF, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    have i := fun j => toLtl_tden_cl ρ hc pos a depth hF hb (sub rfl (.head _)) (fun k => b (j + k)) (hS.shift j)
    rw [tden_prim M htem (hcon _ _ rfl (by simp [connectives])) (by decide)]
    simp only [Model.tprim, List.map_cons, List.map_nil]
    cases pos
    · simp only [Bool.false_eq_true, ↓reduceIte, Ltl.Sat, i]; simp
    · simp only [↓reduceIte, Ltl.Sat, i]; simp
  · -- <>a
    next a =>
    obtain ⟨F, hF, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    have i := fun j => toLtl_tden_cl ρ hc pos a depth hF hb (sub rfl (.head _)) (fun k => b (j + k)) (hS.shift j)
    rw [tden_prim M htem (hcon _ _ rfl (by simp [connectives])) (by decide)]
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
    have iF := fun j => toLtl_tden_cl ρ hc (!pos) a depth hF hb.1 (sub rfl (.head _)) (fun k => b (j + k)) (hS.shift j)
    have iG := fun j l => toLtl_tden_cl ρ hc pos g depth hG hb.2 (sub rfl (.tail _ (.head _)))
      (fun k => b (j + (l + k))) ((hS.shift j).shift l)
    rw [tden_prim M htem (hcon _ _ rfl (by simp [connectives])) (by decide)]
    simp only [Model.tprim, List.map_cons, List.map_nil]
    cases pos
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Ltl.Sat, Ltl.conj_sat, iF, iG]; simp
    · simp only [↓reduceIte, Bool.not_true, Ltl.Sat, Ltl.disj_sat, iF, iG]
      simp [Classical.or_iff_not_imp_left]
  · -- WF_v(a)
    next v a =>
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    try simp only [Bool.and_eq_true] at hb
    have ix : ∀ (X : Expr) p {i j}, clLeafOk? (tie Oracle.exec w n) Mb ρ X = true →
        ((leafAtom (tie Oracle.exec w n) ρ p X).Sat (AtomSat M ι (M.constScope ι Γ) defs) (fun k => b (i + (j + k))) ↔
          (M.atom σ X (fun k => b (i + (j + k))) ↔ p = true)) :=
      fun X p i j hx => by obtain ⟨hn, -, hl⟩ := clLeafOk?_iff hx; exact leafAtom_cl hc hn hl _
    have wf := wf_logic (fun m => M.atom σ (.op "ENABLED" [.op "<<A>>_" [a, v]]) fun k => b (m + k))
      (fun m => M.atom σ (.op "<<A>>_" [a.unmark, v]) fun k => b (m + k))
    have ha : ∀ X {i j}, M.atom σ X (fun k => b (i + (j + k))) ↔ M.atom σ X (fun k => b (i + j + k)) := by
      intro X i j; simp only [Nat.add_assoc]
    rw [tden_prim M htem (hcon _ _ rfl (by simp [connectives])) (by decide)]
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
    have ix : ∀ (X : Expr) p {i j}, clLeafOk? (tie Oracle.exec w n) Mb ρ X = true →
        ((leafAtom (tie Oracle.exec w n) ρ p X).Sat (AtomSat M ι (M.constScope ι Γ) defs) (fun k => b (i + (j + k))) ↔
          (M.atom σ X (fun k => b (i + (j + k))) ↔ p = true)) :=
      fun X p i j hx => by obtain ⟨hn, -, hl⟩ := clLeafOk?_iff hx; exact leafAtom_cl hc hn hl _
    have sf := sf_logic (fun m => M.atom σ (.op "ENABLED" [.op "<<A>>_" [a, v]]) fun k => b (m + k))
      (fun m => M.atom σ (.op "<<A>>_" [a.unmark, v]) fun k => b (m + k))
    have ha : ∀ X {i j}, M.atom σ X (fun k => b (i + (j + k))) ↔ M.atom σ X (fun k => b (i + j + k)) := by
      intro X i j; simp only [Nat.add_assoc]
    rw [tden_prim M htem (hcon _ _ rfl (by simp [connectives])) (by decide)]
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
    obtain ⟨⟨hp, hba⟩, hbg⟩ := hb
    obtain ⟨hnp, -, hlp⟩ := clLeafOk?_iff hp
    rw [tden_prim M htem (hcon _ _ rfl (by simp [connectives])) (by decide)]
    simp only [Model.tprim, List.map_cons, List.map_nil]
    split at h
    · next q hq => rw [hq] at hnp; cases hnp
    · next hq =>
      obtain ⟨A, hA, h⟩ := bind_ok h
      obtain ⟨G, hG, h⟩ := bind_ok h
      simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      have iA := toLtl_tden_cl ρ hc pos a depth hA hba (sub rfl (.tail _ (.head _))) b
      have iG := toLtl_tden_cl ρ hc pos g depth hG hbg (sub rfl (.tail _ (.tail _ (.head _)))) b
      have iP := fun p' => leafAtom_cl hc (pos := p') hnp hlp b
      cases pos
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Ltl.conj_sat, Ltl.disj_sat, iA, iG, iP]
        by_cases hq : M.atom σ p b <;> simp [hq]
      · simp only [↓reduceIte, Bool.not_true, Ltl.conj_sat, Ltl.disj_sat, iA, iG, iP]
        by_cases hq : M.atom σ p b <;> simp [hq]
  · -- CASE, its guards not constants: read where they leave no value open
    next arms other =>
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hb
    obtain ⟨⟨⟨⟨hne, hgd⟩, hany⟩, harms⟩, hother⟩ := hb
    obtain ⟨q0, hq0, hq0n⟩ := List.any_eq_true.1 hany
    have hca : caseArm (tie Oracle.exec w n) ρ arms other = none := by
      unfold caseArm
      simp [hany]
    have hnc : (arms.all fun q => (constBool (tie Oracle.exec w n) ρ q.1).isSome) = false := by
      cases hh : arms.all (fun q => (constBool (tie Oracle.exec w n) ρ q.1).isSome) with
      | false => rfl
      | true =>
        have := List.all_eq_true.1 hh q0 hq0
        rw [Option.isNone_iff_eq_none.1 hq0n] at this
        cases this
    split at h
    · next a ha => rw [hca] at ha; cases ha
    next hn =>
    simp only [hnc, Bool.false_eq_true, ↓reduceIte] at h
    have hwr : ∀ q ∈ arms, (wrapEnv 64 ρ q.1).isSome = true := fun q hq => by
      obtain ⟨-, g', hg', -⟩ := clGuard?_iff (hgd q hq)
      simp [hg']
    obtain ⟨arms', hce, hpw⟩ := caseEnv_pairs hc hwr
    simp only [hce] at h
    obtain ⟨z, hz, h⟩ := bind_ok h
    cases z
    · simp [unknown, throw, throwThe, MonadExceptOf.throw] at h
    simp only [↓reduceIte] at h
    obtain ⟨fs, hfs, h⟩ := bind_ok h
    -- each guard, wrapped: the guard of the scope, an atom of the fragment
    have hfacts : ∀ q ∈ arms, ∀ q' : Expr × Expr, wrapEnv 64 ρ q.1 = some q'.1 →
        leafOk? (tie Oracle.exec w n) θ (opsOf defs S) Rs [] q'.1 = true ∧
        ((leaf (tie Oracle.exec w n) [] true q'.1).atoms.all fun a => valsOk? Rs a.2 && atomOk? θ (opsOf defs S) Rs a.1) = true ∧
        (M.atom σ q.1 b ↔ M.atom (M.constScope ι (vals ([] : Env)) ++ ρ0) q'.1 b) := by
      intro q hq q' hr
      obtain ⟨hmg, g', hg', hmg', hlo, hat⟩ := clGuard?_iff (hgd q hq)
      rw [hr] at hg'
      obtain rfl : q'.1 = g' := Option.some.inj hg'
      refine ⟨hlo, hat, ?_⟩
      have h0 : M.constScope ι (vals ([] : Env)) ++ ρ0 = ρ0 := by simp [vals, Model.constScope]
      rw [Model.atom_plain M hmg, Model.atom_plain M hmg', h0, wrapEnv_den 64 hc hr]
    have hG' : ∀ (p : Bool), ∀ q' ∈ arms', (leaf (tie Oracle.exec w n) [] p q'.1).Sat (AtomSat M ι (M.constScope ι Γ) defs) b ↔
        (M.atom (M.constScope ι (vals ([] : Env)) ++ ρ0) q'.1 b ↔ p = true) := fun p q' hq' => by
      obtain ⟨q, hq, hr, -⟩ := pairs_mem_right hpw q' hq'
      exact leaf_tden hM hι mo hw hwd hwv hE (ρ := []) (by simp [valsOk?]) (hfacts q hq q' hr).1 b
    have hpR : Pairs (fun q q' => q'.2 = q.2 ∧ (M.atom (M.constScope ι (vals ([] : Env)) ++ ρ0) q'.1 b ↔ M.atom σ q.1 b)) arms arms' :=
      pairs_mono hpw fun q hq q' hr => ⟨hr.2, (hfacts q hq q' hr.1).2.2.symm⟩
    have hQ : ∀ q' ∈ arms', (leaf (tie Oracle.exec w n) [] true q'.1).All (AtomOkP θ (opsOf defs S) Rs vars defs) :=
      fun q' hq' => by
        obtain ⟨q, hq, hr, -⟩ := pairs_mem_right hpw q' hq'
        exact Ltl.All_of_atoms fun a ha => by
          have := List.all_eq_true.1 (hfacts q hq q' hr).2.1 a ha
          simp only [Bool.and_eq_true] at this
          exact ⟨valsOk?_sound this.1, valsOk?_apart this.1, .atom (atomOk?_sound this.2)⟩
    -- the guards leave no value open at `b`
    have hset : SettledE (fun p => M.atom σ p b) arms other.isSome := by
      have := hS [] arms' other.isSome hz hQ 0
      simp only [Nat.zero_add] at this
      have h1 := (((settledF_sat (I := AtomSat M ι (M.constScope ι Γ) defs) (b := b) (c := tie Oracle.exec w n) (ρ := [])
        (G := fun p => M.atom (M.constScope ι (vals ([] : Env)) ++ ρ0) p b) true other.isSome hG').1 this).2 rfl)
      exact (settledE_pairs hpR).1 h1
    have hp : Pairs (fun (q : Expr × Expr) (g : Formula) => g.Sat (AtomSat M ι (M.constScope ι Γ) defs) b ↔
        (M.tden σ τ q.2 b ↔ pos = true)) arms fs :=
      pairs_mono (pairs_of_mapM (fun _ _ h => h) hfs) fun q hq g hg =>
        toLtl_tden_cl ρ hc pos q.2 depth hg (harms ⟨q, hq⟩ (List.mem_attach _ _))
          (fun y hy hl hm => hT y hy hl (.arm hq hm)) b
    have hp' : Pairs (fun (q : Expr × Expr) (g : Formula) => g.Sat (AtomSat M ι (M.constScope ι Γ) defs) b ↔
        (M.tden σ τ q.2 b ↔ pos = true)) arms' fs :=
      pairs_comp (fun q q' g hs hr => by rw [hs.1]; exact hr) hpR hp
    have hmap : arms'.map (fun q => (M.atom (M.constScope ι (vals ([] : Env)) ++ ρ0) q.1 b, M.tden σ τ q.2 b)) =
        arms.map (fun q => (M.atom σ q.1 b, M.tden σ τ q.2 b)) :=
      (pairs_map_eq (fun q q' hr => by
        obtain ⟨h1, h2⟩ := hr
        show (_, _) = (_, _)
        rw [h1, propext h2]) hpR).symm
    have hcs := caseSat_first hM (gs := arms.map fun q => (M.atom σ q.1 b, M.tden σ τ q.2 b))
      (o := other.map fun e => M.tden σ τ e b)
      (by simpa using settledE_caseSettled (A := fun e => M.tden σ τ e b) hset)
    rw [Model.tden]
    simp only [htem, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [tdenArms_eq, tdenOther_eq, hcs]
    cases other with
    | none =>
      simp only [pure, Except.pure, bind, Except.bind, Except.ok.injEq] at h; subst h
      rw [caseFormula_sat (G := fun p => M.atom (M.constScope ι (vals ([] : Env)) ++ ρ0) p b)
        (A := fun e => M.tden σ τ e b) (O := False) pos
        (by cases pos <;> simp [Ltl.Sat]) hp' hG', hmap]
      simp
    | some e =>
      obtain ⟨o, ho, h⟩ := bind_ok h
      simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      have hO := toLtl_tden_cl ρ hc pos e depth ho hother
        (fun y hy hl hm => hT y hy hl (.other hm)) b
      rw [caseFormula_sat (G := fun p => M.atom (M.constScope ι (vals ([] : Env)) ++ ρ0) p b)
        (A := fun e => M.tden σ τ e b)
        (O := M.tden σ τ e b) pos hO hp' hG', hmap]
      simp only [Option.map_some, Option.getD_some]
  · -- LET
    next x ps d body =>
    have hTb : ∀ (t : Option (TEntry U)) (d' : Def), (∀ y, T y = true → ρ.lookup y = none → Mentions y (.letIn x ps d body) →
        tflag τ y = true) → ∀ y, T y = true → ((x, d') :: ρ).lookup y = none → Mentions y body →
        tflag ((x, t) :: τ) y = true := fun t d' hT' y hy hl hm => by
      have hne : y ≠ x := by rintro rfl; simp [List.lookup] at hl
      have hl' : ρ.lookup y = none := by simpa [List.lookup, beq_false_of_ne hne] using hl
      rw [tflag_cons_ne hne]; exact hT' y hy hl' (.letBody hne hm)
    by_cases hps : ps.isEmpty = true
    · have hps' : ps = [] := List.isEmpty_iff.1 hps
      subst hps'
      simp only [List.isEmpty_nil, ↓reduceIte, Bool.and_eq_true] at hb h
      obtain ⟨⟨hfd, hadm⟩, hb⟩ := hb
      rw [foldDef_stay hfd] at h
      have hcl := ClEnv.expr (x := x) hc hc (admit_tem hc hadm) (fun y hy hl hm => hT y hy hl (.letDef hm))
      rw [Model.tden]
      simp only [htem, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil, Model.entry]
      exact toLtl_tden_cl _ hcl pos body depth h hb (hTb _ _ hT) b
    · have hps' : ps ≠ [] := by rintro rfl; simp at hps
      simp only [hps, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hb h
      obtain ⟨hq, hb⟩ := hb
      have hfd : foldDef (tie Oracle.exec w n) (.op ps d ρ) = .op ps d ρ := rfl
      rw [hfd] at h
      have hq' : tem (ps.map ((·, (none : Option (TEntry U)))) ++ τ) d = false :=
        quiet_sound (fun y hy => hMb y (tflag_params_none hy)) hq
      have hcl := ClEnv.op (x := x) hps' hc hc hq'
      rw [Model.tden]
      simp only [htem, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hps]
      exact toLtl_tden_cl _ hcl pos body depth h hb (hTb _ _ hT) b
  · -- \A
    simp at hb
  · -- \E
    simp at hb
  · -- a name
    next x =>
    split at h
    · next d ρ' hl =>
      cases hρx : ρ.lookup x with
      | none =>
        simp only [hρx, Bool.and_eq_true] at hb
        obtain ⟨hTx, hb⟩ := hb
        rw [hl] at hb
        cases ρ' with
        | cons => simp at hb
        | nil =>
          simp only at hb
          have hm : (x, [], d) ∈ defs := by
            simp only [Ctx.lookup, hρx, tie_w] at hl; rw [hwd] at hl; exact world_expr hl
          obtain ⟨τb, hk, -, hτ⟩ := hc.lookup_none hρx
          have hfl : tflag τb x = true := by
            have := hT x hTx hρx .name
            unfold tflag at this ⊢; rwa [hτ] at this
          obtain ⟨sc, -, -, hent, hmen, hsc⟩ := hk
          have he := hent x [] d hm hTx hfl
          have ht' : tem (sc x) d = true := by
            unfold tflag at hfl; rw [he] at hfl; revert hfl; simp only [Model.entry]; split <;> simp_all
          have hn : M.tden σ τ (.name x) b ↔ M.tden ρ0 (sc x) d b := by
            rw [Model.tden, hτ, he]; simp only [Model.entry, ht', ↓reduceIte]
          rw [hn]
          exact toLtl_tden_cl [] (ClEnv.nil (hsc x [] d hm hTx hfl)) pos d (depth + 1) h hb
            (fun y hy _ hm' => hmen x [] d hm hTx hfl y hy (by simp) hm') b
      | some d0 =>
        cases d0 with
        | val v => simp [hρx] at hb
        | op ps d1 ρ1 => simp [hρx] at hb
        | expr d1 ρ1 =>
          simp only [Ctx.lookup, hρx, Option.some_or, Option.some.injEq, Def.expr.injEq] at hl
          obtain ⟨rfl, rfl⟩ := hl
          simp only [hρx] at hb
          obtain ⟨σ', τ', hc', hσ, hτ, hv3, hT4⟩ := hc.expr_lookup hρx
          have hvis : temW? (fun _ => false) d = true := by
            simp only [temW?, temT, hρx, visTemE, Bool.or_eq_true, Bool.and_eq_true] at hW
            rcases hW with ⟨-, hn⟩ | hv
            · simp at hn
            · exact hv
          have ht' : tem τ' d = true := temW_sound (fun y hy => by simp at hy) hvis
          have hn : M.tden σ τ (.name x) b ↔ M.tden σ' τ' d b := by
            rw [Model.tden, hτ]; simp [ht']
          rw [hn]
          exact toLtl_tden_cl _ hc' pos d (depth + 1) h hb hT4 b
    · next d ρ' hl =>
      cases hρx : ρ.lookup x with
      | none =>
        simp only [hρx, Bool.and_eq_true] at hb
        rw [hl] at hb; simp at hb
      | some d0 =>
        simp only [hρx] at hb
        cases d0 with
        | val v => simp at hb
        | op ps d1 ρ1 => simp at hb
        | expr d1 ρ1 =>
          simp only [Ctx.lookup, hρx, Option.some_or] at hl; cases hl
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
          obtain ⟨⟨hlen, hargs⟩, hb⟩ := hb
          split at h
          · next hne => simp [hlen] at hne
          rw [List.append_nil] at h
          obtain ⟨hm, hps⟩ : (o, ps, body) ∈ defs ∧ ps ≠ [] := by
            simp only [Ctx.lookup, hop, tie_w] at hl; rw [hwd] at hl; exact world_op hl
          obtain ⟨τb, hk, -, hτ⟩ := hc.lookup_none hop
          have hfl : tflag τb o = true := by
            have := hT o hTf hop .op
            unfold tflag at this ⊢; rwa [hτ] at this
          obtain ⟨sc, -, -, hent, hmen, hsc⟩ := hk
          have he := hent o ps body hm hTf hfl
          have hstay : ∀ a ∈ args, stayArg? (tie Oracle.exec w n) defs Mb ρ a = true := fun a ha =>
            List.all_eq_true.1 hargs a ha
          have hplain := stay_args_plain mo hM hc hstay
          have hds : args.map (foldDef (tie Oracle.exec w n) ∘ (tie Oracle.exec w n).arg ρ) =
              args.map fun a => Def.expr a ρ := by
            refine List.map_congr_left fun a ha => ?_
            have hh := hstay a ha
            unfold stayArg? at hh
            simp only [Bool.and_eq_true] at hh
            obtain ⟨e1, e2⟩ := arg_stay_expr hh.1.1
            simp only [Function.comp_apply, e1, e2]
          rw [hds] at h hb
          have hadm : ∀ a ∈ args, (tem τ a = true → temW? (fun _ => false) a = true) ∧
              ∀ y, T y = true → ρ.lookup y = none → Mentions y a → tflag τ y = true := fun a ha => by
            have hh := hstay a ha
            unfold stayArg? at hh
            simp only [Bool.and_eq_true] at hh
            exact ⟨admit_tem hc hh.1.2, fun y hy hl' hm' => hT y hy hl' (.arg ha hm')⟩
          have hnew := ClEnv.params hc (hsc o ps body hm hTf hfl) ps args hlen hadm
          let ts := args.map fun e => M.targ σ τ e (M.tden σ τ e) (fun ρ τ => M.tdenLam ρ τ e)
          obtain ⟨k, t, het, hta⟩ := M.entry_apply (ρ := ρ0) (τ := sc o) (d := body) hps (M.denArgs σ args) ts b
          have hlk : τ.lookup o = some (some (k, t)) := by rw [hτ, he, het]
          have hbp : M.bindParams ps (args.map fun a => Arg.exp (M.den σ a)) =
              ps.zip (args.map fun a => Meaning.exp (M.den σ a)) := by
            have := bindParams_exps (M := M) ps (args.map (M.den σ)) (by simpa using hlen)
            simpa [List.map_map, Function.comp_def] using this
          rw [tden_entry M htem hlk ⟨fun e => (mo.hr _ hm).1 (by rw [e]; simp [reserved]),
            fun e => (mo.hr _ hm).1 (by rw [e]; simp [reserved])⟩ b, hta, denArgs_stay hplain, hbp,
            bindTemporal_stay ps args hlen hplain]
          exact toLtl_tden_cl _ hnew pos body (depth + 1) h hb
            (fun y hy hl' hm' => by
              have hyp : y ∉ ps := zip_lookup_none (by simp [hlen]) hl'
              have := hmen o ps body hm hTf hfl y hy hyp hm'
              unfold tflag at this ⊢
              rw [List.lookup_append, zip_lookup_not_mem hyp]; simpa using this) b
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

end ClBridge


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
  (connectives.all (fun o => !(defs.map (·.1)).contains o) && orderOk? (worldKinds P defs).1 [] defs) && !adjFix? defs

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
    simpa using hwo.1.1 o ho
  have hord := by unfold worldOk? at hwo; simp only [Bool.and_eq_true] at hwo; exact hwo.1.2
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
    rcases mo.hm g hg ⟨q', hq', y, by simpa using hy, hu.1⟩ with this | fr
    · exact ⟨(this q hq).1, (this q hq).2.1⟩
    · unfold worldOk? at hwo
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hwo
      rw [fr.adj hg] at hwo
      exact absurd hwo.2 (by simp)
  obtain ⟨h1, -, hW⟩ := tbuilt_wscope M ρ0 mo.hn hwo (tscopeOf_built M ρ0 defs hP) [] (by simp)
  exact ⟨hW, fun y hy => (h1 y (by simpa [worldKinds] using hy)).2⟩

end WorldScope

section Tsem
variable {U : Type u} {M : Model U} (hM : M.Axioms) {ι : _root_.String → U} (hι : M.Fresh ι)
  {θ : Kinds} {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
  {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) (hw : ∀ p ∈ Γ, M.Wf ι p.2)
  {w : World} (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x) (hwv : w.vars = vars)
  (hE : EnabledOk M ι θ w.defs w)
  {n : _root_.Nat}

/-- Whether the bridge covers a module's formula `e`, read as `toLtl`
reads it of `pos`: the kinds of the definitions, and the formula. -/
def tsemOk? (c : Ctx) (θ : Kinds) (O Rs : List _root_.String) (defs : List (_root_.String × List _root_.String × Expr))
    (pos : Bool) (e : Expr) : Bool :=
  worldOk? θ.recs defs && (bridgeOk? c θ O Rs (fun y => (worldKinds θ.recs defs).1.contains y)
    (fun y => (defs.map (·.1)).contains y && !(worldKinds θ.recs defs).2.contains y) [] pos e ||
    clOk? c defs (fun y => (worldKinds θ.recs defs).1.contains y)
      (fun y => (defs.map (·.1)).contains y && !(worldKinds θ.recs defs).2.contains y) θ O Rs [] pos e)

include hM hι mo hw hwd hwv hE in
/-- The formula `toLtl` writes of a module's formula `e` (of `~e`, if not
`pos`), its atoms read as `atomIn` reads them, holds of a behavior just
where `tsem` says `e` holds (does not), where `tsemOk?` covers it.

`toLtl` reads a `CASE` whose guards are not all constants only where `Z` says they
leave no value open at any step `b` is read at (`CalmIn`, which `Z`'s check
gives `b`); of guards that are all constants it reads one arm, as `caseArm` does.

Where `tsemOk?` does not, the bridge says nothing; it does not cover,
in a temporal formula, a `CASE` of guards that are all constants and several
TRUE with arms that differ, or none TRUE and no `OTHER`, a `LET`
with parameters or of a value that changes from moment to moment, a
quantifier over a set ref does not have whole and the same at every
moment, a formula `toLtl` nests deeper than 1000, one `temporal` cannot
read in its fuel (64), a temporal operator of `RECURSIVE` with
parameters, or an operator's argument that is temporal, an operator, or
a value that changes from moment to moment. -/
theorem toLtl_tsem {pos : Bool} {e : Expr} {f : Formula} {Z : Calm} (h : toLtl (tie Oracle.exec w n) [] pos e 0 Z = .ok f)
    (hb : tsemOk? (tie Oracle.exec w n) θ (opsOf defs S) Rs defs pos e = true) (b : Behavior U)
    (hS : CalmIn M ι Γ defs (tie Oracle.exec w n) (AtomOkP θ (opsOf defs S) Rs vars defs) Z b := by assumption) :
    f.Sat (AtomSat M ι (M.constScope ι Γ) defs) b ↔ (M.tsem (M.constScope ι Γ) defs e b ↔ pos = true) := by
  simp only [tsemOk?, Bool.and_eq_true] at hb
  obtain ⟨hW, hT⟩ := tscopeOf_wscope M (M.scopeRec (M.constScope ι Γ ++ M.preludeScope) defs) mo hb.1
  rcases Bool.or_eq_true_iff.1 hb.2 with hb2 | hb2
  · have := toLtl_tden hM hι mo hw hwd hwv hE [] pos e 0 h hb2 (by simp [valsOk?]) hW (fun y hy _ _ => hT y hy) b
    simpa [envScope, vals, Model.constScope, Model.tsem] using this
  · have := toLtl_tden_cl hM hι mo hw hwd hwv hE [] (ClEnv.nil hW) pos e 0 h hb2 (fun y hy _ _ => hT y hy) b
    simpa [Model.tsem] using this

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
are the conjuncts of the parts `specParts` reads; a temporal part folded to `FALSE` is fairness. -/
theorem mkModel_spec {m cfg univ md s} (h : mkModel m cfg univ = .ok md) (hs : cfg.spec = some s) :
    ∃ parts, specParts md.c s = .ok parts ∧
      md.init = parts.filterMap (fun (g, t) => if t && g matches .ff then none else Ltl.initPart g) ∧
      md.box = (parts.map (·.1)).filterMap Ltl.boxPart ∧
      md.fairness = (parts.filter fun (g, t) =>
        (t && g matches .ff) || ((Ltl.initPart g).isNone && (Ltl.boxPart g).isNone)).map (·.1) := by
  unfold mkModel at h
  simp only [bind, Except.bind, hs, pure, Except.pure] at h
  repeat (split at h <;> try contradiction)
  all_goals (try revert h; split <;> intro h <;> try contradiction)
  all_goals
    cases h
    exact ⟨_, ‹specParts _ _ = _›, rfl, rfl, rfl⟩

/-- An atom of the initial predicate or an action is no `ENABLED` of an action an instance marks:
`atomIn` reads it as `sem` does. -/
def marksFree (e : Expr) : Bool :=
  match e with
  | .op "ENABLED" [y] => (enabledMarks y).isNone
  | _ => true

/-- The model's initial atoms and actions have no `ENABLED` of an action an instance marks at their
top, so an atom of a formula reads them as the model's states do. -/
def initPlain? (md : Ref.Model) : Bool :=
  md.init.all (fun f => match f with
    | .atom (e, _) _ => marksFree e
    | _ => true) && md.box.all fun a => marksFree a.1

/-- Where `ref model` reports a property holds, of such a configuration,
and the checkers find the module, what `ref model` checks of it and the
atoms of the formula it searched for of `PropAtom`, and `tsemOk?` covers
the property: each behavior of the specification in a model of TLAPS's
axioms, where the constants are as ref has them and the fairness holds
(its atoms meaning what `atomIn` has them mean), satisfies the property
as `tsem` reads it. -/
theorem model_property_holds_tsem {θ : Kinds} {m : Module} {cfg : Config}
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true)
    {r} (h : md.check = .ok r) {x} (hx : (x, .ok true) ∈ r.properties) :
    ∃ e f Z, (x, e) ∈ md.properties ∧ toLtl md.c [] false e 0 Z = .ok f ∧
      ((md.fairness.foldl .and f).All (fun a => valsOk? Rs a.2 = true ∧
          propAtomOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs m.vars
            (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) a.2 a.1 = true) →
      tsemOk? md.c θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) false e = true →
      ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      ∀ b : _root_.Nat → _root_.String → V, modelInit M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars md (b 0) →
      (∀ i, modelStep M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars md (b i) (b (i + 1))) →
      (∀ g ∈ md.fairness, g.Sat (AtomSat M ι (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order)) b) →
      M.tsem (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) e b) := by
  obtain ⟨e, f, Z, hxe, hf, hn⟩ := model_property_holds_model hsub hw hmd hord hok hspec h hx
  obtain ⟨w', n, hc, hv, -, hwd⟩ := model_world hsub hw hmd hord
  refine ⟨e, f, Z, hxe, hf, fun ha hb V M hM ι hι b hb0 hbs hfair => Classical.byContradiction fun ht =>
    (hn ha V M hM ι hι b hb0 hbs).2 ((foldl_and_sat _ _).2 ⟨?_, hfair⟩)⟩
  have hcalm := (hn ha V M hM ι hι b hb0 hbs).1
  rw [hc] at hf hb hcalm
  exact (toLtl_tsem hM hι (modOk?_sound hok) ((modOk?_sound hok).wf hM hι) hwd hv (mkModel_enabledOk hmd hc hM hι (modOk?_sound hok).depth (by rw [hv]; exact (modOk?_sound hok).hv)) hf hb b hcalm).2 (by simpa using ht)

/-- Where `ref model` reports a property holds, of a configuration with a
`SPECIFICATION` and as `model_property_holds_tsem` asks, and `tsemOk?`
covers the specification too: each behavior of the specification in a
model of TLAPS's axioms, where the constants are as ref has them and the
specification holds as `tsem` reads it, satisfies the property as `tsem`
reads it. -/
theorem model_property_holds_spec {θ : Kinds} {m : Module} {cfg : Config}
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true)
    {r} (h : md.check = .ok r) {x} (hx : (x, .ok true) ∈ r.properties) {s : _root_.String} (hs : cfg.spec = some s) :
    ∃ e f Z, (x, e) ∈ md.properties ∧ toLtl md.c [] false e 0 Z = .ok f ∧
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
  obtain ⟨e, f, Z, hxe, hf, hn⟩ := model_property_holds_tsem hsub hw hmd hord hok hspec h hx
  obtain ⟨w', n, hc, hv, -, hwd⟩ := model_world hsub hw hmd hord
  obtain ⟨-, ps, hps, hmem⟩ := mkModel_fairness hmd hs
  obtain ⟨parts, hparts, -⟩ := mkModel_spec hmd hs
  obtain ⟨ps', hps', hpok⟩ := specParts_ok hparts
  obtain rfl : ps' = ps := Except.ok.inj (hps'.symm.trans hps)
  obtain ⟨F, hF, -⟩ := tlcParts_conv.{0} [] (.name s) 0 hps fun p hp => (hpok p hp).imp fun _ h => h.1
  refine ⟨e, f, Z, hxe, hf, fun ha hb hS V M hM ι hι b hb0 hbs hsb => hn ha hb V M hM ι hι b hb0 hbs fun g hg => ?_⟩
  have hF' := hF
  rw [hc] at hF' hS
  have hFs := (toLtl_tsem hM hι (modOk?_sound hok) ((modOk?_sound hok).wf hM hι) hwd hv (mkModel_enabledOk hmd hc hM hι (modOk?_sound hok).depth (by rw [hv]; exact (modOk?_sound hok).hv)) hF' hS b (CalmIn.never _ _ _ _ _ _ _)).2 (by simpa using hsb)
  obtain ⟨p, hp, G, hG, hgG⟩ := hmem g hg
  exact conjuncts_sat G (tlcParts_sat [] (.name s) 0 hps hF hFs p hp G hG) g hgG

/-- Where `ref model` reports a property violated, of such a
configuration with no constraints, and the checkers find the module,
what `ref model` checks of it and the atoms of the formula it searched
for of `PropAtom`, and `tsemOk?` covers the property: it has a lasso of
states that, in every model of TLAPS's axioms where the constants are as
ref has them, draws a behavior of the specification where the fairness
holds (its atoms meaning what `atomIn` has them mean) and the property,
as `tsem` reads it, does not. -/
theorem model_property_violated_tsem {θ : Kinds} {m : Module} {cfg : Config}
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true)
    {r} (h : md.check = .ok r) {x} (hcon : md.constraints = []) (hacon : md.actionConstraints = [])
    (hx : (x, .ok false) ∈ r.properties) :
    ∃ e f, (x, e) ∈ md.properties ∧
      ∃ (trace : List State) (j : _root_.Nat) (hj : j < trace.length), toLtl md.c [] false e 0 (md.settledOn trace j hj) = .ok f ∧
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
  obtain ⟨e, f, hxe, trace, j, hj, hf, hn⟩ :=
    model_property_violated_model hsub hw hmd hcon hacon hord hok hspec h hx
  obtain ⟨w', n, hc, hv, -, hwd⟩ := model_world hsub hw hmd hord
  refine ⟨e, f, hxe, trace, j, hj, hf, fun ha hb V M hM ι hι => ?_⟩
  obtain ⟨h0, hs, hcalm, hsat⟩ := hn ha V M hM ι hι
  rw [foldl_and_sat] at hsat
  refine ⟨h0, hs, hsat.2, fun ht => ?_⟩
  rw [hc] at hf hb hcalm
  have := (toLtl_tsem hM hι (modOk?_sound hok) ((modOk?_sound hok).wf hM hι) hwd hv (mkModel_enabledOk hmd hc hM hι (modOk?_sound hok).depth (by rw [hv]; exact (modOk?_sound hok).hv)) hf hb _ hcalm).1 hsat.1
  simp only [Bool.false_eq_true, iff_false] at this
  exact this ht

/-- `model_property_violated_tsem` of a `SPECIFICATION` `tsemOk?` covers
too, its initial atoms and actions not `ENABLED` at their top
(`initPlain?`): the lasso draws a behavior of the specification as
`tsem` reads it, of which the property, as `tsem` reads it, does not
hold. -/
theorem model_property_violated_spec {θ : Kinds} {m : Module} {cfg : Config}
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true)
    {r} (h : md.check = .ok r) {x} (hcon : md.constraints = []) (hacon : md.actionConstraints = [])
    (hx : (x, .ok false) ∈ r.properties) {s : _root_.String} (hs : cfg.spec = some s) :
    ∃ e f, (x, e) ∈ md.properties ∧
      ∃ (trace : List State) (j : _root_.Nat) (hj : j < trace.length), toLtl md.c [] false e 0 (md.settledOn trace j hj) = .ok f ∧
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
  obtain ⟨w', n, hc, hv, -, hwd⟩ := model_world hsub hw hmd hord
  obtain ⟨w₁, w'', -, hc'', hd'', hv'', -, hst, hen, hen₁⟩ := mkModel_ctx hmd
  obtain rfl : w' = w'' := by simpa [tie_w] using congrArg Ctx.w (hc.symm.trans hc'')
  obtain ⟨-, hi, hbA, hhA, -, -⟩ := specOk?_sound hspec
  have hb := BoxOk.mk hbA hhA hst ⟨_, _, hen, (modOk?_sound hok).depth, hd''.symm, hv''.symm, rfl, hen₁⟩
  obtain ⟨e, f, hxe, trace, j, hj, hf, hn⟩ := property_violated_model_init (modOk?_sound hok) hc hwd hv hcon hacon
    hst hen (modOk?_sound hok).depth hd''.symm hv''.symm rfl hen₁ hi hb h hx
  obtain ⟨parts, hparts, hinit, hbox, hfair⟩ := mkModel_spec hmd hs
  obtain ⟨ps, hps, hpok⟩ := specParts_ok hparts
  obtain ⟨F, hF, hconv⟩ := tlcParts_conv.{u} [] (.name s) 0 hps fun p hp => (hpok p hp).imp fun _ h => h.1
  refine ⟨e, f, hxe, trace, j, hj, hf, fun ha he hS hpl V M hM ι hι => ?_⟩
  obtain ⟨h0, h0', hsteps, hcalm, hsat⟩ := hn (ha.imp fun _ ⟨h1, h2⟩ =>
    ⟨valsOk?_sound h1, valsOk?_apart h1, propAtomOk?_sound h2⟩) V M hM ι hι ((modOk?_sound hok).wf hM hι)
  rw [foldl_and_sat] at hsat
  rw [hc] at hf he hF hS hcalm
  have bridge := fun {pos e f Z} (h : toLtl (tie Oracle.exec w' n) [] pos e 0 Z = .ok f) hb b hZ =>
    toLtl_tsem (pos := pos) (e := e) hM hι (modOk?_sound hok) ((modOk?_sound hok).wf hM hι) hwd hv (mkModel_enabledOk hmd hc hM hι (modOk?_sound hok).depth (by rw [hv]; exact (modOk?_sound hok).hv)) h hb b hZ
  simp only [initPlain?, Bool.and_eq_true, List.all_eq_true] at hpl
  -- an atom of the initial predicate or an action reads as `sem` does
  have plain : ∀ {e' : Expr}, marksFree e' = true → ∀ μ,
      atomIn M ι (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) [] e' μ = M.sem (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) e' μ := fun h' μ => by
    rw [atomIn_of_none fun y hy => by subst hy; simpa [marksFree] using h', semIn_nil]
  have hprop := (bridge hf he _ hcalm).1 hsat.1
  simp only [Bool.false_eq_true, iff_false] at hprop
  refine ⟨h0, hsteps, ((bridge hF hS _ (CalmIn.never _ _ _ _ _ _ _)).1
    (hconv fun p hp G hG => sat_of_conjuncts G fun g hg => ?_)).mpr rfl, hprop⟩
  obtain ⟨F', hF', hcomp⟩ := hpok p hp
  obtain rfl : F' = G := Except.ok.inj (hF'.symm.trans hG)
  have hmem := hcomp g hg
  by_cases hff : temporal md.c p.2.1 64 p.1 = true ∧ g = .ff
  · exact hsat.2 g (by rw [hfair]; exact List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hmem, by simp [hff]⟩, rfl⟩)
  cases hip : Ltl.initPart g with
  | some a =>
    have hm : a ∈ md.init := by
      rw [hinit]; exact List.mem_filterMap.2 ⟨_, hmem, by revert hff hip; cases g <;> simp [Ltl.initPart] <;> exact fun h1 h2 => ⟨h1, h2⟩⟩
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
      have hm : a ∈ md.box := by
        rw [hbox]; exact List.mem_filterMap.2 ⟨g, List.mem_map.2 ⟨_, hmem, rfl⟩, hbp⟩
      obtain ⟨ha2, -⟩ := hb.atoms a hm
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
      exact hsat.2 g (by
        rw [hfair]; exact List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hmem, by simp [hip, hbp]⟩, rfl⟩)

end Model

end Manyanlib.Ref.Spec
