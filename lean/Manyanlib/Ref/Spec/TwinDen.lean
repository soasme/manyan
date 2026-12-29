import Manyanlib.Ref.Spec.Instances

/-!
# The twin where it reads as written

`den` reads each temporal operator, `WF_v(A)` and `[]F` alike, as
`default`: what a temporal formula says is read from its syntax, and
`den` reads only the state and action expressions the formula is made of.
So a definition's twin (`twinOf`), where it differs from the definition
only by writing `WF_v(A)` as `[](...)`, means what the definition does
(`den_tw`), under any scope that binds neither operator
(`TwFree`): an instance then reads the module as written, though it
is not its twin syntactically.
-/
namespace Manyanlib.Ref

mutual
/-- Whether `b` is `a`, or `a` with some `WF_v(A)` written `[](...)`. -/
def Expr.tw? : Expr → Expr → Bool
  | .op o as, .op p bs => (o == "WF_" && p == "[]") || (o == p && Expr.twList as bs)
  | a, b => a.same b
  termination_by structural a _ => a
def Expr.twList : List Expr → List Expr → Bool
  | a :: as, b :: bs => a.tw? b && Expr.twList as bs
  | [], [] => true
  | _, _ => false
  termination_by structural a _ => a
end

end Manyanlib.Ref

namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref
variable {U : Type _} {M : Model U}

/-- A scope that binds neither `WF_` nor `[]`. -/
def TwFree (ρ : Scope U) : Prop := ρ.lookup "WF_" = none ∧ ρ.lookup "[]" = none

theorem op_wf (l : List U) : M.op "WF_" l = M.default := by
  unfold Model.op; rfl

theorem op_box (l : List U) : M.op "[]" l = M.default := by
  unfold Model.op; rfl

theorem den_wf {ρ : Scope U} (hρ : TwFree ρ) (as : List Expr) :
    M.den ρ (.op "WF_" as) = fun _ => M.default := by
  rw [den, hρ.1]; funext m
  show M.prim "WF_" (M.denList ρ as) m = _
  unfold prim
  exact op_wf _

theorem den_box {ρ : Scope U} (hρ : TwFree ρ) (as : List Expr) :
    M.den ρ (.op "[]" as) = fun _ => M.default := by
  rw [den, hρ.2]; funext m
  show M.prim "[]" (M.denList ρ as) m = _
  unfold prim
  exact op_box _

theorem twList_length : ∀ {as bs : List Expr}, Expr.twList as bs = true → as.length = bs.length
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [Expr.twList, Bool.and_eq_true] at h
    simp [twList_length h.2]
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

theorem tw_nonop {a b : Expr} (ha : ∀ o as, a ≠ .op o as) (h : a.tw? b = true) : a = b := by
  cases a with
  | op o as => exact absurd rfl (ha o as)
  | _ => exact Expr.eq_of_same _ (by cases b <;> simpa [Expr.tw?] using h)

theorem tw_shape {a b : Expr} (h : a.tw? b = true) : a = b ∨ ∃ o as p bs, a = .op o as ∧ b = .op p bs := by
  cases a with
  | op o as =>
    cases b with
    | op p bs => exact .inr ⟨o, as, p, bs, rfl, rfl⟩
    | _ => exact .inl (Expr.eq_of_same _ (by simpa [Expr.tw?] using h))
  | _ => exact .inl (Expr.eq_of_same _ (by cases b <;> simpa [Expr.tw?] using h))

mutual
theorem den_tw {ρ : Scope U} (hρ : TwFree ρ) : ∀ (a b : Expr), a.tw? b = true → M.den ρ a = M.den ρ b
  | .op o as, .op p bs, h => by
    simp only [Expr.tw?, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, h⟩
    · rw [den_wf hρ, den_box hρ]
    · have hl := twList_length h
      have e := denList_tw hρ as bs h
      have ea := denArgs_tw hρ as bs h
      rw [den, den]
      cases ρ.lookup o with
      | none => simp only [e]
      | some μ =>
        cases μ with
        | exp d => simp only [List.isEmpty_iff_length_eq_zero, hl]
        | op f => simp only [ea]
  | .bool x, b, h => by rw [tw_nonop (a := .bool x) (fun _ _ => nofun) h]
  | .int x, b, h => by rw [tw_nonop (a := .int x) (fun _ _ => nofun) h]
  | .str x, b, h => by rw [tw_nonop (a := .str x) (fun _ _ => nofun) h]
  | .name x, b, h => by rw [tw_nonop (a := .name x) (fun _ _ => nofun) h]
  | .bind c x s e, b, h => by rw [tw_nonop (a := .bind c x s e) (fun _ _ => nofun) h]
  | .lambda ps e, b, h => by rw [tw_nonop (a := .lambda ps e) (fun _ _ => nofun) h]
  | .record fs, b, h => by rw [tw_nonop (a := .record fs) (fun _ _ => nofun) h]
  | .recordSet fs, b, h => by rw [tw_nonop (a := .recordSet fs) (fun _ _ => nofun) h]
  | .except f us, b, h => by rw [tw_nonop (a := .except f us) (fun _ _ => nofun) h]
  | .letIn x ps d e, b, h => by rw [tw_nonop (a := .letIn x ps d e) (fun _ _ => nofun) h]
  | .case arms o, b, h => by rw [tw_nonop (a := .case arms o) (fun _ _ => nofun) h]
theorem denList_tw {ρ : Scope U} (hρ : TwFree ρ) : ∀ (as bs : List Expr), Expr.twList as bs = true →
    M.denList ρ as = M.denList ρ bs
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [Expr.twList, Bool.and_eq_true] at h
    rw [denList, denList, den_tw hρ a b h.1, denList_tw hρ as bs h.2]
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
theorem denArgs_tw {ρ : Scope U} (hρ : TwFree ρ) : ∀ (as bs : List Expr), Expr.twList as bs = true →
    M.denArgs ρ as = M.denArgs ρ bs
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [Expr.twList, Bool.and_eq_true] at h
    have ih := denArgs_tw hρ as bs h.2
    have e := den_tw hρ a b h.1
    rcases tw_shape h.1 with rfl | ⟨o, as', p, bs', rfl, rfl⟩
    · rw [denArgs_cons ρ _ as, denArgs_cons ρ _ bs, ih]
    · rw [denArgs_cons ρ _ as, denArgs_cons ρ _ bs, ih]
      simp only [denArgs, e]
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
end

/-- The operators `tw?` tells apart. -/
def twNames : List _root_.String := ["WF_", "[]"]

/-- Whether `ds'` defines what `ds` does, each body as `tw?` has it. -/
def twDefs? : List (_root_.String × List _root_.String × Expr) → List (_root_.String × List _root_.String × Expr) → Bool
  | [], [] => true
  | p :: a, q :: b => p.1 == q.1 && p.2.1 == q.2.1 && p.2.2.tw? q.2.2 && twDefs? a b
  | _, _ => false

/-- Whether none of `ds` is named, nor takes a parameter named, as an operator `tw?` tells apart. -/
def twApart? (ds : List (_root_.String × List _root_.String × Expr)) : Bool :=
  ds.all fun q => !twNames.contains q.1 && q.2.1.all (!twNames.contains ·)

omit M in
theorem TwFree.append {ρ : Scope U} (h : TwFree ρ) {l : Scope U} (hl : ∀ k ∈ l.map (·.1), k ∉ twNames) :
    TwFree (l ++ ρ) :=
  ⟨by rw [lookup_app_not (fun hk => hl _ hk (by simp [twNames])), h.1],
   by rw [lookup_app_not (fun hk => hl _ hk (by simp [twNames])), h.2]⟩

/-- Definitions that `tw?` takes for each other make one scope. -/
theorem scopeOf_tw : ∀ {D D' : List (_root_.String × List _root_.String × Expr)}, twDefs? D D' = true →
    twApart? D = true → ∀ {ρ : Scope U}, TwFree ρ → M.scopeOf ρ D = M.scopeOf ρ D'
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, h, _, _, _ => by cases h
  | _ :: _, [], h, _, _, _ => by cases h
  | (x, ps, d) :: D, (x', ps', d') :: D', h, ha, ρ, hρ => by
    simp only [twDefs?, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, hd⟩, hD⟩ := h
    simp only [twApart?, List.all_cons, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at ha
    have hx : x ∉ twNames := by simpa using ha.1.1
    have hps : ∀ p ∈ ps, p ∉ twNames := fun p hp => by simpa using ha.1.2 p hp
    have hμ : M.meaningOf ρ x ps d = M.meaningOf ρ x ps d' := by
      unfold meaningOf
      split
      · exact congrArg Meaning.exp (den_tw hρ d d' hd)
      · refine congrArg Meaning.op (M.opOf_ext fun G as => ?_).symm
        have hf : TwFree (M.bindParams ps as ++ (x, Meaning.op G) :: ρ) := by
          have := hρ.append (l := M.bindParams ps as ++ [(x, Meaning.op G)]) fun k hk => by
            rw [List.map_append, bindParams_keys, List.map_cons, List.map_nil] at hk
            rcases List.mem_append.1 hk with hk | hk
            · exact hps k hk
            · simpa using (List.mem_singleton.1 hk ▸ hx)
          simpa [List.append_assoc] using this
        exact (den_tw (M := M) hf d d' hd).symm
    rw [scopeOf_cons, scopeOf_cons, hμ]
    exact scopeOf_tw hD (by simpa [twApart?] using ha.2) (hρ.append (l := [(x, M.meaningOf ρ x ps d')])
      fun k hk => by simpa using (List.mem_singleton.1 hk ▸ hx))

omit M in
theorem flatPlain_twin_names (mods : List Module) (xs : List _root_.String) (N : Module) :
    ∀ n, (flatPlain mods n (twinOf xs N)).map (·.1) = (flatPlain mods n N).map (·.1)
  | 0 => rfl
  | n + 1 => by
    obtain ⟨-, he, -, -, -, -, -, hn, -⟩ := twinOf_fields xs N
    simp only [flatPlain, List.map_append, he, hn]

omit M in
/-- A module that extends none of `mods` takes nothing from what it extends. -/
theorem extWith_nil {g : Module → List (Bool × _root_.String × Meaning U)} {mods : List Module} {m : Module}
    (h : ∀ x ∈ m.extends_, mods.find? (·.name == x) = none) : extWith mods g m = [] := by
  unfold extWith
  generalize m.extends_ = l at h
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.foldl_cons, h x (.head _)]
    exact ih fun y hy => h y (.tail _ hy)

omit M in
theorem list_eq_of_map_snd {α : Type _} : ∀ {l l' : List (Bool × α)}, l.map (·.2) = l'.map (·.2) →
    (∀ q ∈ l, q.1 = true) → (∀ q ∈ l', q.1 = true) → l = l'
  | [], [], _, _, _ => rfl
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => by simp at h
  | a :: l, b :: l', h, h1, h2 => by
    simp only [List.map_cons, List.cons.injEq] at h
    have ha := h1 a (.head _)
    have hb := h2 b (.head _)
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    simp only at ha hb h
    rw [ha, hb, h.1, list_eq_of_map_snd h.2 (fun q hq => h1 q (.tail _ hq)) fun q hq => h2 q (.tail _ hq)]

/-- A plain module that extends none of `mods`, and its twin, whose definitions are those of `tw?`,
define one scope where the scope beneath binds neither operator. -/
theorem definedSeq_tw {mods : List Module} {k : _root_.Nat} {N : Module} (hN : Plain mods (k + 1) N)
    (hK : Plain mods (k + 1) (twinMod mods (k + 1) N)) (hx : ∀ x ∈ N.extends_, mods.find? (·.name == x) = none)
    (hd : twDefs? N.defs (twinMod mods (k + 1) N).defs = true) (ha : twApart? N.defs = true)
    {σ : Scope U} (hσ : TwFree σ) :
    M.definedSeq mods (k + 1) (twinMod mods (k + 1) N) σ = M.definedSeq mods (k + 1) N σ := by
  have hext : M.extOf mods k (twinMod mods (k + 1) N) σ = [] ∧ M.extOf mods k N σ = [] := by
    refine ⟨extWith_nil fun y hy => hx y ?_, extWith_nil hx⟩
    rwa [(twinOf_fields _ N).2.1] at hy
  have e1 := defined_succ_plain (M := M) (n := k) hN.1 σ
  have e2 := defined_succ_plain (M := M) (n := k) hK.1 σ
  rw [hext.1] at e2
  rw [hext.2] at e1
  rw [← scopeOf_tw hd ha (by simpa using hσ)] at e2
  refine list_eq_of_map_snd (List.append_cancel_right (e2.trans e1.symm)) ?_ ?_
  · exact (defined_plain (M := M) (σ := σ) hK).1
  · exact (defined_plain (M := M) (σ := σ) hN).1

theorem preludeScope_twFree : TwFree (M.preludeScope : Scope U) := by
  have keys : ∀ (l : List (_root_.String × List _root_.String × Expr)) (ρ : Scope U),
      (l.foldl (fun ρ (x, ps, d) =>
        (x, if ps.isEmpty then .exp (M.den ρ d) else .op fun as => M.den (M.bindParams ps as ++ ρ) d) :: ρ) ρ).map (·.1)
        = (l.map (·.1)).reverse ++ ρ.map (·.1) := by
    intro l; induction l with
    | nil => simp
    | cons q l ih => intro ρ; rw [List.foldl_cons, ih]; simp
  have hn : ∀ y ∈ twNames, y ∉ prelude.map (·.1) := by decide
  refine ⟨lookup_of_not_mem ?_, lookup_of_not_mem ?_⟩ <;>
  · rw [preludeScope, keys]
    simpa using hn _ (by simp [twNames])

/-- What an instance gives `N`'s constants and variables, and the prelude, binds neither operator,
where `N` declares neither. -/
theorem TwFree.σN {mods : List Module} {n : _root_.Nat} {i : Instance} {N : Module} {ρ : Scope U}
    (h : ∀ c ∈ declared mods n N, c ∉ twNames) : TwFree (M.σN mods n i N ρ) :=
  preludeScope_twFree.append (l := (declared mods n N).map fun c =>
      (c, M.substMeaning (declaredArity mods n N c) ρ ((i.substs.lookup c).getD (.name c)))) fun k hk => by
    obtain ⟨⟨c, μ⟩, hc, rfl⟩ := List.mem_map.1 hk
    obtain ⟨d, hd, e⟩ := List.mem_map.1 hc
    have : d = c := congrArg Prod.fst e
    exact this ▸ h d hd

/-- A plain module `N` of `mods`, whose twin differs only as `tw?` allows, is as an instance's proof
takes it: it extends no module of `mods`, and its definitions, those of its twin and what it
declares are named apart from the operators `tw?` tells apart. -/
theorem FlatOf.plainTw {mods : List Module} {n : _root_.Nat} {i : Instance} {N n' : Module}
    (hN : Plain mods n N) (hs : Scoped mods ((flatPlain mods n N).map (·.1)) n N)
    (hnd : (n'.defs.map (·.1)).Nodup) (hK : Plain mods n (twinMod mods n N))
    (hl : Later (flatPlain mods n (twinMod mods n N)))
    (hx : ∀ x ∈ N.extends_, mods.find? (·.name == x) = none)
    (hd : twDefs? N.defs (twinMod mods n N).defs = true) (ha : twApart? N.defs = true)
    (hc : ∀ c ∈ declared mods n N, c ∉ twNames) : M.FlatOf mods n i N n' := by
  cases n with
  | zero => exact hN.elim
  | succ k =>
    exact FlatOf.plainK hN hs hnd hK (unitsFlat_plain hK hl) (flatPlain_twin_names _ _ _ _)
      fun ρ => definedSeq_tw hN hK hx hd ha (TwFree.σN hc)

end Manyanlib.Ref.Spec.Model
