import Manyanlib.Ref.Spec.Module
import Manyanlib.Ref.Graph

/-!
# Verdicts

What ref finds of a module of the fragment holds in every model of
TLAPS's axioms where the constants and the states are as ref has them
(`Wf`): an expression TRUE or FALSE at a state is so in the model
(`fragment_holds`), and a run of ref's search is a run of the
specification (`run_sound`). The verdicts are in `Manyanlib/Ref/Spec/Complete.lean`.
-/
namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref

variable {U : Type _} {M : Model U} {θ : Kinds}

/-- The specification of `md`, as `sem` means it in the module: its
initial predicate's conjuncts true or false as they say, each step one
every action of `md.box` allows. -/
def specSys (M : Model U) (ι : _root_.String → U) (Γ : List (_root_.String × Val))
    (defs : List (_root_.String × List _root_.String × Expr)) (md : Ref.Model) : Sys State where
  init s := ∀ e pos, Ltl.atom (e, ([] : Env)) pos ∈ md.init →
    (M.holds (M.sem (M.constScope ι Γ) defs e (M.moment ι s s)) ↔ pos = true)
  step s t := ∀ e, (e, ([] : Env)) ∈ md.box → M.holds (M.sem (M.constScope ι Γ) defs e (M.moment ι s t))

section
variable {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
  {vars S Rs : List _root_.String}

/-- A state of the module's variables, its values as ref has them. -/
def StateOk (M : Model U) (ι : _root_.String → U) (vars : List _root_.String) (s : State) : Prop :=
  ∀ p ∈ s, p.1 ∈ vars ∧ Ground p.2 ∧ M.Wf ι p.2

theorem stateOk_lookup {ι : _root_.String → U} {s : State} (hs : StateOk M ι vars s) {x v} (e : s.lookup x = some v) :
    Rep M ι v (((s.lookup x).map (M.ofVal ι)).getD M.default) := by
  have := hs _ (mem_of_lookup e)
  rw [e]; exact ⟨this.2.1, this.2.2, rfl⟩

/-- A state's values, each standing for what a model's `c` gives its variable: what a moment's current values must be, of a
step from the state, for ref's answers to be the moment's. -/
def CurRep (M : Model U) (ι : _root_.String → U) (c : _root_.String → U) (s : State) : Prop :=
  ∀ x v, s.lookup x = some v → Rep M ι v (c x)

theorem StateOk.curRep {ι : _root_.String → U} {s : State} (hs : StateOk M ι vars s) :
    CurRep M ι (M.moment ι s s).cur s := fun _ _ e => stateOk_lookup hs e

theorem stateOk_none {ι : _root_.String → U} {s : State} (hs : StateOk M ι vars s) {x} (hx : x ∉ vars) :
    s.lookup x = none := by
  rcases e : s.lookup x with _ | v
  · rfl
  · exact absurd (hs _ (mem_of_lookup e)).1 hx

theorem stRep_step {ι : _root_.String → U} {s t : State} (hs : StateOk M ι vars s) (ht : StateOk M ι vars t) :
    StRep M ι (.mk s (some t) false) (M.moment ι s t) :=
  ⟨fun e => (by cases e), fun _ _ e => stateOk_lookup hs (by simpa using e),
    fun _ t' et _ _ e => by cases et; exact stateOk_lookup ht e⟩

theorem stRep_state {ι : _root_.String → U} {s : State} (hs : StateOk M ι vars s) :
    StRep M ι (.mk s none false) (M.moment ι s s) :=
  ⟨fun e => (by cases e), fun _ _ e => stateOk_lookup hs (by simpa using e),
    fun _ t' (et : none = some t') => absurd et (by simp)⟩

/-- An initial state, as ref evaluates the initial predicate, stands for
every moment that has it current, primed or not, whatever the next. -/
theorem stRep_init {ι : _root_.String → U} {s : State} (hs : StateOk M ι vars s) {m : Moment U}
    (hm : m.cur = (M.moment ι s s).cur) : StRep M ι (.mk [] (some s) true) m :=
  ⟨fun _ => rfl, fun _ _ e => by rw [hm]; exact stateOk_lookup hs (by simpa using e), fun h => by cases h⟩

/-- The values `ρ` binds. -/
def vals : Env → List (_root_.String × Val)
  | [] => []
  | (x, .val v) :: ρ => (x, v) :: vals ρ
  | _ :: ρ => vals ρ

/-- `ρ` binds only values, each to a name the fragment may bind and a
value ref has whole. -/
def ValsOk (R : List _root_.String) (ρ : Env) : Prop :=
  ∀ p ∈ ρ, p.1 ∉ reserved ∧ p.1 ∉ R ∧ ∃ v, p.2 = .val v ∧ Ground v ∧ Canon v

/-- Each value `ρ` binds the model has: no function in it maps an element
of the model twice. -/
def ValsWf (M : Model U) (ι : _root_.String → U) (ρ : Env) : Prop :=
  ∀ p ∈ ρ, ∀ v, p.2 = .val v → M.Wf ι v

/-- Each function in each value `ρ` binds has arguments `=` finds apart:
so every model has the values (`ValsOk.wf`). -/
def ValsApart (ρ : Env) : Prop :=
  ∀ p ∈ ρ, ∀ v, p.2 = .val v → v.apart = true

/-- `ρ` binds only values, whole, to names the fragment may bind, each one
the model has. -/
def ValsIn (M : Model U) (ι : _root_.String → U) (R : List _root_.String) (ρ : Env) : Prop :=
  ValsOk R ρ ∧ ValsWf M ι ρ

/-- Every model has the constants' values. -/
theorem ModOk.wf {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) (h : M.Axioms) {ι : _root_.String → U}
    (hι : M.Fresh ι) : ∀ p ∈ Γ, M.Wf ι p.2 := fun p hp =>
  wf_of_apart h hι (mo.hΓ p hp).2.2 (mo.hΓa p hp)

theorem ValsOk.wf (h : M.Axioms) {ι : _root_.String → U} (hι : M.Fresh ι) {R : List _root_.String} {ρ : Env}
    (hρ : ValsOk R ρ) (ha : ValsApart ρ) : ValsWf M ι ρ := fun p hp v e => by
  obtain ⟨-, -, v', e', g, -⟩ := hρ p hp
  rw [e] at e'; cases e'
  exact wf_of_apart h hι g (ha p hp v e)

/-- What `e` means in the module with `ρ`'s values bound, as `sem` means
it with none. -/
noncomputable def semIn (M : Model U) (ι : _root_.String → U) (κ : Scope U)
    (defs : List (_root_.String × List _root_.String × Expr)) (ρ : Env) (e : Expr) : Exp U :=
  M.den (M.constScope ι (vals ρ) ++ M.scopeRec (κ ++ M.preludeScope) defs) e

theorem semIn_nil {ι : _root_.String → U} {κ : Scope U} {defs : List (_root_.String × List _root_.String × Expr)}
    {e : Expr} : semIn M ι κ defs [] e = M.sem κ defs e := rfl

/-- What an atom of a temporal formula means: as `semIn`, but `ENABLED A`
where an instance `I == INSTANCE N WITH x <- e` marks `A`
(`Expr.markEnabled`) is Specifying Systems' `I!(ENABLED A)` (§17.8):
`ENABLED` of `A`'s twin `T` (`enabledMarks`), whose `x^` is `e` in the
current state, its `x^'` as any next state has it. -/
noncomputable def atomIn (M : Model U) (ι : _root_.String → U) (κ : Scope U)
    (defs : List (_root_.String × List _root_.String × Expr)) (ρ : Env) (e : Expr) : Exp U :=
  match e with
  | .op "ENABLED" [y] => match enabledMarks y with
    | some (xs, t) => fun m => M.ofProp (∃ n, M.holds (semIn M ι κ defs ρ t
        { cur := fun x => match xs.lookup x with
            | some z => semIn M ι κ defs [] (.name z) m
            | none => m.cur x,
          nxt := n }))
    | none => semIn M ι κ defs ρ e
  | _ => semIn M ι κ defs ρ e

theorem atomIn_of_none {ι : _root_.String → U} {κ : Scope U} {defs : List (_root_.String × List _root_.String × Expr)}
    {ρ : Env} {e : Expr} (h : ∀ y, e = .op "ENABLED" [y] → enabledMarks y = none) :
    atomIn M ι κ defs ρ e = semIn M ι κ defs ρ e := by
  unfold atomIn
  split
  · rename_i y; rw [h y rfl]
  · rfl

/-- What `ENABLED A` means where an instance marks `A` (`enabledMarks`): `ENABLED` of `A`'s twin `t`, whose
`x^` of each `(x^, z)` of `xs` is `z` in the current state, its `x^'` as any next state has it. -/
noncomputable def markedAtom (M : Model U) (ι : _root_.String → U) (κ : Scope U)
    (defs : List (_root_.String × List _root_.String × Expr)) (ρ : Env)
    (xs : List (_root_.String × _root_.String)) (t : Expr) : Exp U :=
  fun m => M.ofProp (∃ n, M.holds (semIn M ι κ defs ρ t
    { cur := fun x => match xs.lookup x with
        | some z => semIn M ι κ defs [] (.name z) m
        | none => m.cur x,
      nxt := n }))

theorem atomIn_marked_eq {ι : _root_.String → U} {κ : Scope U} {defs : List (_root_.String × List _root_.String × Expr)}
    {ρ : Env} {y : Expr} {xs : List (_root_.String × _root_.String)} {t : Expr} (hm : enabledMarks y = some (xs, t)) :
    atomIn M ι κ defs ρ (.op "ENABLED" [y]) = markedAtom M ι κ defs ρ xs t := by
  unfold atomIn
  simp only [hm]
  rfl

omit M in
/-- Where `o` applied to `n` arguments, with `ρ` bound, is a call of a definition `o(ps)` whose body is an instance's
marked `ENABLED` (`enabledMarks`): its parameters, and the variables and twin of the action. `ρ` binds no `o`. -/
def markedCall (defs : List (_root_.String × List _root_.String × Expr)) (ρ : Env) (o : _root_.String) (n : _root_.Nat) :
    Option (List _root_.String × List (_root_.String × _root_.String) × Expr) :=
  if (ρ.lookup o).isNone && !reserved.contains o then
    match defs.lookup o with
    | some (ps, .op "ENABLED" [y]) =>
      if !ps.isEmpty && ps.length == n then (enabledMarks y).map fun (xs, t) => (ps, xs, t) else none
    | _ => none
  else none

/-- Whether a binder of `s` is `\\A` or `\\E` over a set, not over everything. -/
def quantOver : Binder → Expr → Bool
  | .all, s | .ex, s => !(s matches .name "$any")
  | _, _ => false

omit M in
/-- Whether `e`, read with `ρ` bound, has an instance's marked `ENABLED` of its own below its top: in the name of a
definition of no parameters whose body has one (`k` names deep), in a call of a definition of parameters whose body is
one (`markedCall`), or under `~`, `/\\`, `\\/`, `=>` and `<=>`, or under a bounded `\\A` or `\\E` (the bound name
shadows, whatever value it has). -/
def markedBelow (defs : List (_root_.String × List _root_.String × Expr)) : _root_.Nat → Env → Expr → Bool
  | _, _, .op "ENABLED" [y] => (enabledMarks y).isSome
  | k, ρ, .name y => (ρ.lookup y).isNone && match k, defs.lookup y with
    | k + 1, some ([], d) => markedBelow defs k [] d
    | _, _ => false
  | k, ρ, .op o args => (markedCall defs ρ o args.length).isSome ||
      ["~", "/\\", "\\/", "=>", "<=>"].contains o && args.attach.any fun ⟨a, _⟩ => markedBelow defs k ρ a
  | k, ρ, .bind b x s body => quantOver b s && markedBelow defs k ((x, .val (.bool true)) :: ρ) body
  | _, _, _ => false
termination_by k ρ e => (k, sizeOf e)
decreasing_by
  · exact Prod.Lex.left _ _ (Nat.lt_succ_self _)
  · refine Prod.Lex.right _ ?_
    have := List.sizeOf_lt_of_mem ‹_ ∈ args›
    simp_wf; omega
  · refine Prod.Lex.right _ ?_
    simp_wf; omega

/-- What `ENABLED A` means where an instance marks it, in a call of the operator `o(ps)` of the module whose body it is:
`ENABLED` of the action's twin `t`, read with `ps` bound to the arguments as `den` binds them (`bindParams`, `denArgs`,
each read at the moment `ENABLED` quantifies a next state of, so a prime of an argument is the argument's, §17.8:
`I!G(a, b)` is `G` with the instance's substitution applied and its parameters bound to `a` and `b`, not substituted
again), each variable of the instance valued as `markedAtom` has it. -/
noncomputable def callAtom (M : Model U) (ι : _root_.String → U) (κ : Scope U)
    (defs : List (_root_.String × List _root_.String × Expr)) (ρ : Env) (ps : List _root_.String)
    (xs : List (_root_.String × _root_.String)) (t : Expr) (args : List Expr) : Exp U :=
  fun m => M.ofProp (∃ n, M.holds (M.den (M.bindParams ps (M.denArgs (M.constScope ι (vals ρ) ++ M.scopeRec (κ ++ M.preludeScope) defs) args) ++
      M.scopeRec (κ ++ M.preludeScope) defs) t
    { cur := fun x => match xs.lookup x with
        | some z => semIn M ι κ defs [] (.name z) m
        | none => m.cur x,
      nxt := n }))

/-- What an atom of a temporal formula means as `atomIn` has it, and so too an instance's marked `ENABLED` that a
definition names, `k` names deep, that a call of a definition of parameters is the body of (`callAtom`), or that is
under `~`, `/\\`, `\\/`, `=>` or `<=>`, or under a bounded `\\A` or `\\E`. -/
noncomputable def atomK (M : Model U) (ι : _root_.String → U) (κ : Scope U)
    (defs : List (_root_.String × List _root_.String × Expr)) : _root_.Nat → Env → Expr → Exp U
  | _, ρ, .op "ENABLED" [y] => atomIn M ι κ defs ρ (.op "ENABLED" [y])
  | k, ρ, .name y => match ρ.lookup y, k, defs.lookup y with
    | none, k + 1, some ([], d) => if markedBelow defs k [] d then atomK M ι κ defs k [] d else atomIn M ι κ defs ρ (.name y)
    | _, _, _ => atomIn M ι κ defs ρ (.name y)
  | k, ρ, .op o args => match markedCall defs ρ o args.length with
    | some (ps, xs, t) => callAtom M ι κ defs ρ ps xs t args
    | none =>
      if markedBelow defs k ρ (.op o args) then fun m => M.op o (args.attach.map fun ⟨a, _⟩ => atomK M ι κ defs k ρ a m)
      else atomIn M ι κ defs ρ (.op o args)
  | k, ρ, .bind b x s body =>
    if markedBelow defs k ρ (.bind b x s body) then fun m =>
      -- `\\A` or `\\E` of the set, each member read as the value that names it where the body is
      let B (e : U) : U := M.ofProp (∃ u : Val, e = M.ofVal ι u ∧ M.holds (atomK M ι κ defs k ((x, .val u) :: ρ) body m))
      match b with
      | .all => M.bAll (semIn M ι κ defs ρ s m) B
      | _ => M.bEx (semIn M ι κ defs ρ s m) B
    else atomIn M ι κ defs ρ (.bind b x s body)
  | _, ρ, e => atomIn M ι κ defs ρ e
termination_by k ρ e => (k, sizeOf e)
decreasing_by
  · exact Prod.Lex.left _ _ (Nat.lt_succ_self _)
  · exact Prod.Lex.right _ (by simp_wf; have := List.sizeOf_lt_of_mem ‹_ ∈ args›; omega)
  · exact Prod.Lex.right _ (by simp_wf; omega)

/-- What an atom of a temporal formula means: `atomK` through as many definitions' names as the module has. -/
noncomputable def atomM (M : Model U) (ι : _root_.String → U) (κ : Scope U)
    (defs : List (_root_.String × List _root_.String × Expr)) (ρ : Env) (e : Expr) : Exp U :=
  atomK M ι κ defs defs.length ρ e

omit M in
theorem defs_lookup_of_mem {α : Type _} {y : _root_.String} : ∀ {l : List (_root_.String × α)}, (l.map (·.1)).Nodup → ∀ {a}, (y, a) ∈ l → l.lookup y = some a
  | [], _, _, h => by cases h
  | (k, b) :: l, hn, a, h => by
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 h with h | h
    · cases h; simp
    · have hk : (y == k) = false := by
        cases e : y == k
        · rfl
        · exact absurd (List.mem_map_of_mem (f := (·.1)) h) (by simp at e; subst e; exact hn.1)
      simp only [List.lookup, hk]
      exact defs_lookup_of_mem hn.2 h

/-- An expression with no marked `ENABLED` below its top is read by `atomIn` as by `semIn`. -/
theorem atomIn_of_clean {ι : _root_.String → U} {κ : Scope U} {defs : List (_root_.String × List _root_.String × Expr)}
    {k : _root_.Nat} {ρ : Env} {e : Expr} (h : markedBelow defs k ρ e = false) :
    atomIn M ι κ defs ρ e = semIn M ι κ defs ρ e :=
  atomIn_of_none fun y hy => by subst hy; simpa [markedBelow.eq_1] using h

omit M in
theorem markedCall_some {defs : List (_root_.String × List _root_.String × Expr)} {ρ : Env} {o : _root_.String}
    {n : _root_.Nat} {ps : List _root_.String} {xs : List (_root_.String × _root_.String)} {t : Expr}
    (h : markedCall defs ρ o n = some (ps, xs, t)) :
    ρ.lookup o = none ∧ ∃ y, defs.lookup o = some (ps, .op "ENABLED" [y]) ∧ enabledMarks y = some (xs, t) ∧
      ps ≠ [] ∧ ps.length = n := by
  unfold markedCall at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
    refine ⟨hc.1, ?_⟩
    split at h
    · rename_i ps' y hl
      split at h
      · rename_i hp
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, beq_iff_eq] at hp
        rcases hm : enabledMarks y with _ | ⟨xs', t'⟩
        · simp [hm] at h
        · simp only [hm, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨y, hl, hm, hp.1, hp.2⟩
      · cases h
    · cases h
  · cases h

omit M in
theorem markedCall_reserved {defs : List (_root_.String × List _root_.String × Expr)} {ρ : Env} {o : _root_.String}
    (ho : o ∈ reserved) (n : _root_.Nat) : markedCall defs ρ o n = none := by
  simp [markedCall, ho]

omit M in
theorem markedCall_connective {defs : List (_root_.String × List _root_.String × Expr)} {ρ : Env} {o : _root_.String}
    (ho : o ∈ ["~", "/\\", "\\/", "=>", "<=>"]) (n : _root_.Nat) : markedCall defs ρ o n = none :=
  markedCall_reserved (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl <;> simp [reserved, coreOps]) n

omit M in
theorem markedCall_none_of_clean {defs : List (_root_.String × List _root_.String × Expr)} {k : _root_.Nat} {ρ : Env}
    {o : _root_.String} {args : List Expr} (h : markedBelow defs k ρ (.op o args) = false) :
    markedCall defs ρ o args.length = none := by
  by_cases hn : o = "ENABLED"
  · subst hn; exact markedCall_reserved (by simp [reserved]) _
  · rw [markedBelow.eq_4 _ _ _ _ _ (fun y h1 _ => hn h1)] at h
    simpa [Bool.or_eq_false_iff] using (Bool.or_eq_false_iff.1 h).1

theorem atomK_op_none {ι : _root_.String → U} {κ : Scope U} {defs : List (_root_.String × List _root_.String × Expr)}
    {k : _root_.Nat} {ρ : Env} {o : _root_.String} {args : List Expr}
    (hE : ∀ y, o = "ENABLED" → args = [y] → False) (hc : markedCall defs ρ o args.length = none) :
    atomK M ι κ defs k ρ (.op o args) = if markedBelow defs k ρ (.op o args) then
      fun m => M.op o (args.attach.map fun ⟨a, _⟩ => atomK M ι κ defs k ρ a m) else atomIn M ι κ defs ρ (.op o args) := by
  rw [atomK.eq_4 _ _ _ _ _ _ _ _ hE, hc]

/-- An expression with no marked `ENABLED` below its top is read by `atomK` as by `atomIn`. -/
theorem atomK_of_clean {ι : _root_.String → U} {κ : Scope U} {defs : List (_root_.String × List _root_.String × Expr)}
    {k : _root_.Nat} {ρ : Env} {e : Expr} (h : markedBelow defs k ρ e = false) :
    atomK M ι κ defs k ρ e = atomIn M ι κ defs ρ e := by
  cases e with
  | name y =>
    by_cases hd : ∃ k' d, ρ.lookup y = none ∧ k = k' + 1 ∧ defs.lookup y = some ([], d)
    · obtain ⟨k', d, hρ, rfl, hl⟩ := hd
      rw [atomK.eq_2 _ _ _ _ _ _ _ _ hρ hl, markedBelow.eq_2 _ _ _ _ _ hl, hρ] at *
      simp only [Option.isNone_none, Bool.true_and] at h
      simp [h]
    · exact atomK.eq_3 _ _ _ _ _ _ _ fun k' d h1 h2 h3 => hd ⟨k', d, h1, h2, h3⟩
  | op o args =>
    by_cases hE : ∃ y, o = "ENABLED" ∧ args = [y]
    · obtain ⟨y, rfl, rfl⟩ := hE
      rw [atomK.eq_1]
    · have hE' : ∀ y, o = "ENABLED" → args = [y] → False := fun y h1 h2 => hE ⟨y, h1, h2⟩
      rw [atomK_op_none hE' (markedCall_none_of_clean h), if_neg (by rw [h]; simp)]
  | bind b x s body =>
    rw [atomK.eq_5, if_neg (by rw [h]; simp)]
  | _ =>
    exact atomK.eq_6 _ _ _ _ _ _ _ (by intro y h; cases h) (by intro y h; cases h) (by intro o a h; cases h)
      (by intro b x s body h; cases h)

/-- Under a connective, `atomK` reads each argument as it reads an atom. -/
theorem atomK_op {ι : _root_.String → U} {κ : Scope U} {defs : List (_root_.String × List _root_.String × Expr)}
    {k : _root_.Nat} {ρ : Env} {o : _root_.String} {args : List Expr} (ho : o ∈ ["~", "/\\", "\\/", "=>", "<=>"])
    (l : (M.constScope ι (vals ρ) ++ M.scopeRec (κ ++ M.preludeScope) defs).lookup o = none) (m : Moment U) :
    atomK M ι κ defs k ρ (.op o args) m = M.op o (args.map (atomK M ι κ defs k ρ · m)) := by
  have hc : o ∈ coreOps := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl <;> decide
  have hE : ∀ y, o = "ENABLED" → args = [y] → False := fun y h _ => by
    subst h; simp at ho
  have eq3 : atomK M ι κ defs k ρ (.op o args) = if markedBelow defs k ρ (.op o args) then
      fun m => M.op o (args.attach.map fun ⟨a, _⟩ => atomK M ι κ defs k ρ a m) else atomIn M ι κ defs ρ (.op o args) := by
    exact atomK_op_none hE (markedCall_connective ho _)
  rw [eq3]
  by_cases hb : markedBelow defs k ρ (.op o args) = true
  · rw [if_pos hb]
    simp only [List.map_attach_eq_pmap, List.pmap_eq_map]
  · rw [if_neg hb]
    have hb' : markedBelow defs k ρ (.op o args) = false := by simpa using hb
    rw [markedBelow.eq_4 _ _ _ _ _ hE, markedCall_connective ho, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hb'
    have hcl : ∀ a ∈ args, markedBelow defs k ρ a = false := fun a ha => by
      rcases hb'.2 with h | h
      · exact absurd (by simpa using ho) (by simpa using h)
      · simpa using List.any_eq_false.1 h ⟨a, ha⟩ (List.mem_attach _ _)
    have h1 : atomIn M ι κ defs ρ (.op o args) = semIn M ι κ defs ρ (.op o args) :=
      atomIn_of_none fun y hy => by cases hy; simp at ho
    rw [h1]
    unfold semIn
    rw [den_coreOp hc l]
    exact congrArg (M.op o) (List.map_congr_left fun a ha => by
      rw [atomK_of_clean (hcl a ha), atomIn_of_clean (hcl a ha)]; rfl)

theorem envRep_vals {ι : _root_.String → U} {Δ : Env} {Δ' : Scope U}
    {w : World} {N : _root_.Nat} {O R : List _root_.String} (h0 : EnvRep M ι θ Δ w N O R [] Δ') :
    ∀ {ρ : Env}, ValsIn M ι R ρ → EnvRep M ι θ Δ w N O R ρ (M.constScope ι (vals ρ) ++ Δ')
  | [], _ => h0
  | (x, b) :: ρ, ⟨hv, hw⟩ => by
    obtain ⟨hx, hxR, v, rfl, g, -⟩ := hv _ (.head _)
    exact .val hx hxR ⟨g, hw _ (.head _) v rfl, rfl⟩
      (envRep_vals h0 ⟨fun p hp => hv p (.tail _ hp), fun p hp => hw p (.tail _ hp)⟩)

/-- What ref gives an expression of the fragment in the module, with
values bound, at a moment its state stands for, every model gives it. -/
theorem fragment_rep_in (h : M.Axioms) {ι : _root_.String → U} (hι : M.Fresh ι)
    (mo : ModOk θ Γ defs vars S Rs) (hw : ∀ p ∈ Γ, M.Wf ι p.2){w : World} (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) (hE : EnabledOk M ι θ w.defs w) {σ : St} {m : Moment U} (hs : StRep M ι σ m)
    {ρ : Env} (hρ : ValsIn M ι Rs ρ)
    {e : Expr} (ce : Core θ (opsOf defs S) Rs e) {n : _root_.Nat} {v : Val}
    (ev : (tie Oracle.exec w n).ev σ ρ e = .ok v) :
    Rep M ι v (semIn M ι (M.constScope ι Γ) defs ρ e m) := by
  subst hwv
  exact ev_sound h hι (w := w) rfl mo.hv hE (N := n) hs
    (envRep_vals (EnvRep.nil ((mo.defsRep hw).congr fun x => (hwd x).symm)) hρ) (Nat.le_refl _) ce ev

/-- What ref gives a set expression of the fragment, with values bound,
at a moment, stands for the set every model gives it. -/
theorem fragment_set_rep_in (h : M.Axioms) {ι : _root_.String → U} (hι : M.Fresh ι)
    (mo : ModOk θ Γ defs vars S Rs) (hw : ∀ p ∈ Γ, M.Wf ι p.2){w : World} (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) (hE : EnabledOk M ι θ w.defs w) {σ : St} {m : Moment U} (hs : StRep M ι σ m)
    {ρ : Env} (hρ : ValsIn M ι Rs ρ)
    {e : Expr} (cs : SetE θ (opsOf defs S) Rs e) {n : _root_.Nat} {v : Val}
    (ev : (tie Oracle.exec w n).ev σ ρ e = .ok v) :
    SetRep M ι w n v (semIn M ι (M.constScope ι Γ) defs ρ e m) := by
  subst hwv
  exact ev_set_sound h hι (w := w) rfl mo.hv hE (N := n) hs
    (envRep_vals (EnvRep.nil ((mo.defsRep hw).congr fun x => (hwd x).symm)) hρ) (Nat.le_refl _) cs ev

/-- Where ref finds an expression of the fragment TRUE or FALSE, with
values bound, at a moment, every model does. -/
theorem fragment_holds_in (h : M.Axioms) {ι : _root_.String → U} (hι : M.Fresh ι)
    (mo : ModOk θ Γ defs vars S Rs) (hw : ∀ p ∈ Γ, M.Wf ι p.2){w : World} (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) (hE : EnabledOk M ι θ w.defs w) {σ : St} {m : Moment U} (hs : StRep M ι σ m)
    {ρ : Env} (hρ : ValsIn M ι Rs ρ)
    {e : Expr} (ce : Core θ (opsOf defs S) Rs e) {n : _root_.Nat} {b : Bool}
    (ev : ((tie Oracle.exec w n).ev σ ρ e >>= asBool) = .ok b) :
    M.holds (semIn M ι (M.constScope ι Γ) defs ρ e m) ↔ b = true := by
  obtain ⟨v, ev, eb⟩ := bind_ok ev
  cases asBool_ok eb
  exact holds_of_rep (fragment_rep_in h hι mo hw hwd hwv hE hs hρ ce ev)

/-- What ref finds TRUE or FALSE of an expression of the fragment, evaluated with an environment `ρ` that stands for the
scope `ρ'`, every model finds as `den` reads it in `ρ'`. -/
theorem fragment_holds_env (h : M.Axioms) {ι : _root_.String → U} (hι : M.Fresh ι)
    (mo : ModOk θ Γ defs vars S Rs) {w : World} (hwv : w.vars = vars) (hE : EnabledOk M ι θ w.defs w)
    {σ : St} {m : Moment U} (hs : StRep M ι σ m) {ρ : Env} {ρ' : Scope U} {n : _root_.Nat}
    (hr : EnvRep M ι θ w.defs w n (opsOf defs S) Rs ρ ρ')
    {e : Expr} (ce : Core θ (opsOf defs S) Rs e) {b : Bool}
    (ev : ((tie Oracle.exec w n).ev σ ρ e >>= asBool) = .ok b) :
    M.holds (M.den ρ' e m) ↔ b = true := by
  obtain ⟨v, ev, eb⟩ := bind_ok ev
  cases asBool_ok eb
  subst hwv
  exact holds_of_rep (ev_sound h hι (w := w) rfl mo.hv hE (N := n) hs hr (Nat.le_refl _) ce ev)

/-- What ref gives an expression of the fragment in the module, at a
moment its state stands for, every model gives it. -/
theorem fragment_rep (h : M.Axioms) {ι : _root_.String → U} (hι : M.Fresh ι)
    (mo : ModOk θ Γ defs vars S Rs) (hw : ∀ p ∈ Γ, M.Wf ι p.2){w : World} (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) (hE : EnabledOk M ι θ w.defs w) {σ : St} {m : Moment U} (hs : StRep M ι σ m)
    {e : Expr} (ce : Core θ (opsOf defs S) Rs e) {n : _root_.Nat} {v : Val}
    (ev : (tie Oracle.exec w n).ev σ [] e = .ok v) :
    Rep M ι v (M.sem (M.constScope ι Γ) defs e m) := by
  subst hwv
  exact ev_sound h hι (w := w) rfl mo.hv hE (N := n) hs (EnvRep.nil ((mo.defsRep hw).congr fun x => (hwd x).symm)) (Nat.le_refl _) ce ev

/-- Where ref finds an expression of the fragment TRUE or FALSE at a
moment, every model does. -/
theorem fragment_holds (h : M.Axioms) {ι : _root_.String → U} (hι : M.Fresh ι)
    (mo : ModOk θ Γ defs vars S Rs) (hw : ∀ p ∈ Γ, M.Wf ι p.2){w : World} (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) (hE : EnabledOk M ι θ w.defs w) {σ : St} {m : Moment U} (hs : StRep M ι σ m)
    {e : Expr} (ce : Core θ (opsOf defs S) Rs e) {n : _root_.Nat} {b : Bool}
    (ev : ((tie Oracle.exec w n).ev σ [] e >>= asBool) = .ok b) :
    M.holds (M.sem (M.constScope ι Γ) defs e m) ↔ b = true := by
  obtain ⟨v, ev, eb⟩ := bind_ok ev
  cases asBool_ok eb
  exact holds_of_rep (fragment_rep h hι mo hw hwd hwv hE hs ce ev)

end

/-- A run ref's search finds: a state ref finds initial, then steps ref
finds, to `s`. -/
theorem reach_run {md : Ref.Model} {init outside : List State} (hi : md.initial = .ok (init, outside)) :
    ∀ {k s}, (searched md.successors init).Reach k s → ∃ is, md.initStates = .ok is ∧
      ∃ p : _root_.Nat → State, p 0 ∈ is ∧ (∀ i < k, ∃ ss, md.steps (p i) = .ok ss ∧ p (i + 1) ∈ ss) ∧ p k = s := by
  unfold Model.initial at hi
  obtain ⟨is, his, hp⟩ := bind_ok hi
  intro k s r
  refine ⟨is, his, ?_⟩
  induction r with
  | init hs => exact ⟨fun _ => _, (partitionM_sub hp).1 _ hs, fun _ h => absurd h (Nat.not_lt_zero _), rfl⟩
  | @step n s t _ hst ih =>
    obtain ⟨p, h0, hstep, hn⟩ := ih
    obtain ⟨ts, x, hsx, ht⟩ := hst
    unfold Model.successors at hsx
    obtain ⟨ss, hss, hpart⟩ := bind_ok hsx
    refine ⟨fun i => if i ≤ n then p i else t, by simpa using h0, fun i hi => ?_, show (if n + 1 ≤ n then p (n + 1) else t) = t from if_neg (by omega)⟩
    by_cases e : i + 1 ≤ n
    · simp only [Nat.le_of_succ_le e, e, ↓reduceIte]; exact hstep i (by omega)
    · have : i = n := by omega
      subst this
      simp only [Nat.le_refl, ↓reduceIte, e, hn]
      exact ⟨ss, hss, (partitionM_sub hpart).1 _ ht⟩

theorem ordered_mem {vars : List _root_.String} {t : State} (h : State.Ordered vars t) {q : _root_.String × Val}
    (hq : q ∈ t) : q.1 ∈ vars := by
  rw [h] at hq
  obtain ⟨y, hy, e⟩ := List.mem_filterMap.1 hq
  cases hl : t.lookup y <;> simp [hl] at e
  subst e; exact hy


end Manyanlib.Ref.Spec.Model
