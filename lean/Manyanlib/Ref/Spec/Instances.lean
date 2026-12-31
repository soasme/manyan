import Manyanlib.Ref.Spec.OpConst
import Manyanlib.Ref.Spec.Free
import Manyanlib.Ref.Spec.Hide

/-!
# Flattening a module's instances

A module may have instances among its definitions. `ref`'s flattening
puts each instance's definitions (`Manyanlib/Ref/Spec/InstanceFlat.lean`) first,
then the module's own; it keeps the module's meaning where each
instance is as `InstOk` takes it (`flatten_instances`).
-/

namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref
variable {U : Type _} {M : Model U}

/-- What an argument means depends only on the names it mentions. -/
theorem argMeaning_agree {ρ ρ' : Scope U} {e : Expr} (a : Agree ρ ρ' e) : M.argMeaning ρ e = M.argMeaning ρ' e := by
  have h : M.denArgs ρ [e] = M.denArgs ρ' [e] := by
    cases e with
    | lambda ps body =>
      simp only [denArgs]
      congr 2
      funext as
      exact den_agree body fun x hx => by rw [List.lookup_append, List.lookup_append, a x (.lamBody hx)]
    | name g => simp only [denArgs, a g .name, den_agree (.name g) a]
    | _ => simp only [denArgs, den_agree _ a]
  unfold argMeaning
  rw [h, den_agree e a]

variable (M) in
/-- The scope after a unit of a module, the draft's: a definition's
meaning, or what an instance adds, but a name the scope has above its
last `b` bindings (SANY keeps the first). -/
noncomputable def unitScope (mods : List Module) (n : _root_.Nat) (b : _root_.Nat) (D : Scope U) :
    (_root_.String × List _root_.String × Expr) ⊕ Instance → Scope U
  | .inl (x, ps, d) => (x, M.meaningOf D x ps d) :: D
  | .inr i => match mods.find? (·.name == i.module) with
    | none => D
    | some N => (M.instEntries mods n i N D).filter (fun p => !((D.take (D.length - b)).map (·.1)).contains p.1) ++ D

omit M in
theorem fold_map {α β γ : Type _} {F : List (α × β) → γ → List (α × β)} {G : List β → γ → List β}
    (E : List β) (hF : ∀ out u, (F out u).map (·.2) ++ E = G (out.map (·.2) ++ E) u) :
    ∀ (l : List γ) out, (l.foldl F out).map (·.2) ++ E = l.foldl G (out.map (·.2) ++ E)
  | [], _ => rfl
  | u :: l, out => by rw [List.foldl_cons, fold_map E hF l, hF, List.foldl_cons]

omit M in
theorem take_above {α} (A C B : List α) : (A ++ (C ++ B)).take ((A ++ (C ++ B)).length - B.length) = A ++ C := by
  rw [← List.append_assoc, List.length_append, Nat.add_sub_cancel, List.take_left' rfl]

/-- What a module defines, the draft's, unit by unit. -/
theorem defined_units {mods : List Module} {n : _root_.Nat} {m : Module} {σ : Scope U} :
    (M.definedSeq mods (n + 1) m σ).map (·.2) ++ σ =
      (units m).foldl (M.unitScope mods n σ.length) (M.extOf mods n m σ ++ σ) := by
  rw [definedSeq, List.map_append, List.map_map, List.append_assoc]
  unfold extOf
  have e : ∀ l : Scope U, List.map ((fun x : Bool × _root_.String × Meaning U => x.2) ∘ (true, ·)) l = l := fun l => by
    simp [Function.comp_def]
  rw [e]
  refine fold_map _ (fun out u => ?_) _ []
  match u with
  | .inl (x, ps, d) => simp only [List.map_cons, List.append_assoc, List.cons_append]; rfl
  | .inr i =>
    simp only [unitScope]
    cases hf : mods.find? (·.name == i.module) with
    | none => simp only [hf]
    | some N =>
      simp only [hf, instEntries, List.map_append, List.map_map, List.append_assoc, List.filter_map, take_above,
        Function.comp_def]

omit M in
/-- The names an instance's flattening gives its substitutions. -/
def substNames (i : Instance) (n' : Module) : List _root_.String := ((n'.vars ++ n'.consts).filter (!instKept i ·)).map (instInner i n')

omit M in
/-- The names module `N` exports (`namesSeq`). -/
def exportsOf (mods : List Module) (n : _root_.Nat) (N : Module) : List _root_.String :=
  ((namesSeq mods n N).filter (·.1)).map (·.2)

omit M in
/-- The names `n'`, module `N` flattened, defines that `N` does not
export: the substitutions of `N`'s instances, and the like. -/
def hiddenOf (mods : List Module) (n : _root_.Nat) (N n' : Module) : List _root_.String :=
  (n'.defs.map (·.1)).filter fun x => !(exportsOf mods n N).contains x

omit M in
/-- The names instance `i` of `N` (`n'` flattened) defines in the
flattening and not in the draft. -/
def instNames (mods : List Module) (n : _root_.Nat) (i : Instance) (N n' : Module) : List _root_.String :=
  substNames i n' ++ (hiddenOf mods n N n').map (instPre i ++ ·)

theorem forIn_decl {α ε : Type} {xs : List α} {body : α → Module → Except ε (ForInStep Module)}
    {V : α → _root_.String → Prop}
    (hb : ∀ x ∈ xs, ∀ s r, body x s = .ok r → ∃ s', r = .yield s' ∧
      ∀ c, c ∈ s'.vars ++ s'.consts ↔ c ∈ s.vars ++ s.consts ∨ V x c) :
    ∀ {s out}, forIn xs s body = .ok out → ∀ c, c ∈ out.vars ++ out.consts ↔ c ∈ s.vars ++ s.consts ∨ ∃ x ∈ xs, V x c := by
  induction xs with
  | nil => intro s out h c; cases h; simp
  | cons x xs ih =>
    intro s out h c
    rw [List.forIn_cons] at h
    cases hx : body x s with
    | error => rw [hx] at h; cases h
    | ok r =>
      rw [hx] at h
      obtain ⟨s', rfl, hd⟩ := hb x (List.mem_cons_self) s r hx
      rw [ih (fun y hy => hb y (List.mem_cons_of_mem _ hy)) h c, hd c]
      simp only [List.mem_cons, exists_eq_or_imp, or_assoc]

/-- A module, flattened: the constants and variables it declares, and
those the modules it extends do. -/
theorem flatten_decl {mods : List Module} : ∀ {n N fN}, flattenParts mods N [] n false = .ok fN →
    ∀ c, c ∈ declared mods n N ↔ c ∈ fN.vars ++ fN.consts
  | 0, _, _, h, _ => by cases h
  | n + 1, N, fN, h, c => by
    unfold flattenParts at h
    simp only [List.forIn_nil, pure, Except.pure, ↓reduceIte, Bool.false_eq_true] at h
    obtain ⟨_, -, h⟩ := ok_bind h
    obtain ⟨out, hf, h⟩ := ok_bind h
    obtain ⟨sh, hsh, h⟩ := ok_bind h
    cases hsh
    simp only [Module.renameOwn_nil] at h
    obtain ⟨out', ho, h⟩ := ok_bind h
    have hi := forIn_decl (V := fun _ _ => False) (fun i _ s r hr => by
      split at hr
      · cases hr; exact ⟨s, rfl, by simp⟩
      · split at hr
        · obtain ⟨_, -, hr⟩ := ok_bind hr
          cases hr; exact ⟨_, rfl, by simp⟩
        · split at hr
          · obtain ⟨_, hu, -⟩ := ok_bind hr; cases hu
          · obtain ⟨_, hu, -⟩ := ok_bind hr; cases hu) ho
    obtain ⟨_, -, h⟩ := ok_bind h
    obtain ⟨_, -, h⟩ := ok_bind h
    cases h
    have hd := forIn_decl (V := fun x c => match mods.find? (·.name == x) with
      | some e => c ∈ declared mods n e
      | none => False) (fun x hx s r hr => ?hb) hf c
    case hb =>
        split at hr
        · next e hfind =>
          obtain ⟨fe, hfe, hr⟩ := ok_bind hr
          cases hr
          refine ⟨_, rfl, fun c => ?_⟩
          simp only [hfind, flatten_decl hfe c]
          simp only [hideLocals, List.mem_append]
          constructor
          · rintro ((h | h) | (h | h))
            · exact .inr (.inl h)
            · exact .inl (.inl h)
            · exact .inr (.inr h)
            · exact .inl (.inr h)
          · rintro ((h | h) | (h | h))
            · exact .inl (.inr h)
            · exact .inr (.inr h)
            · exact .inl (.inl h)
            · exact .inr (.inl h)
        · next hnone =>
          cases hr
          refine ⟨_, rfl, fun c => ?_⟩
          split
          · next e hfind => exact absurd hfind (hnone e)
          · simp
    simp only at hd ⊢
    rw [hi c]; simp only [and_false, exists_false, or_false]; rw [hd, declared]
    simp only [List.mem_append, List.mem_flatMap]
    constructor
    · rintro ((⟨x, hx, hc⟩ | hc) | hc)
      · refine .inr ⟨x, hx, ?_⟩
        split at hc
        · next e hfind => simpa [hfind] using hc
        · simp at hc
      · exact .inl (.inr hc)
      · exact .inl (.inl hc)
    · rintro ((hc | hc) | ⟨x, hx, hc⟩)
      · exact .inr hc
      · exact .inl (.inr hc)
      · refine .inl (.inl ⟨x, hx, ?_⟩)
        split at hc
        · next e hfind => simpa [hfind] using hc
        · exact hc.elim

/-- A plain module is as an instance's proof takes it (`FlatAt`), where its twin `K` (`twinMod`),
a plain module of the same names that runs as a sequence, defines what it does where the
instance's substitutions are. -/
theorem FlatAt.ofPlainK {mods : List Module} {n : _root_.Nat} {i : Instance} {N fN : Module}
    (hN : Plain mods n N) (hs : Scoped mods ((flatPlain mods n N).map (·.1)) n N)
    (hfN : flattenParts mods N [] n false = .ok fN) (hnd : ((hideLocals fN).defs.map (·.1)).Nodup)
    (hK : Plain mods n (twinMod mods n N)) (hu : UnitsFlat mods n (twinMod mods n N))
    (hfp : (flatPlain mods n (twinMod mods n N)).map (·.1) = (flatPlain mods n N).map (·.1))
    (hσ : ∀ ρ : Scope U, M.definedSeq mods n (twinMod mods n N) (M.σN mods n i N ρ) =
      M.definedSeq mods n N (M.σN mods n i N ρ)) : M.FlatAt mods n i N (hideLocals fN) [] := by
  obtain ⟨hd, hloc⟩ := flatten_plain hN hfN
  have hdefs : (hideLocals fN).defs = flatPlain mods n N := by rw [(hideLocals_plain hloc).1, hd]
  have hfiltK : ∀ σ : Scope U, (M.definedSeq mods n (twinMod mods n N) σ).filter (·.1) =
      M.definedSeq mods n (twinMod mods n N) σ := fun σ =>
    List.filter_eq_self.2 fun q hq => by simpa using (defined_plain (M := M) (σ := σ) hK).1 q hq
  rw [hdefs] at hnd
  refine ⟨hu, fun c => (flatten_decl hfN c).trans Iff.rfl, fun σ x => ?_, fun ρ x hx => ?_⟩
  · rw [hfiltK, hdefs]; simpa [hfp] using (defined_plain (M := M) (σ := σ) hK).2 x
  · intro _
    rw [hfiltK, hσ ρ]
    rw [hdefs] at hx ⊢
    exact (flat_lookup (M := M) (σ := M.σN mods n i N ρ) hN hs hnd (fun _ h => h) (fun _ _ => rfl)
      (fun _ _ => rfl) x hx).symm

/-- A plain module is as an instance's proof takes it (`FlatAt`). -/
theorem FlatAt.ofPlain {mods : List Module} {n : _root_.Nat} {i : Instance} {N fN : Module}
    (hN : Plain mods n N) (hs : Scoped mods ((flatPlain mods n N).map (·.1)) n N)
    (hfN : flattenParts mods N [] n false = .ok fN) (hnd : ((hideLocals fN).defs.map (·.1)).Nodup)
    (hl : Later (hideLocals fN).defs) (htw : twinMod mods n N = N) : M.FlatAt mods n i N (hideLocals fN) [] := by
  obtain ⟨hd, hloc⟩ := flatten_plain hN hfN
  have hdefs : (hideLocals fN).defs = flatPlain mods n N := by rw [(hideLocals_plain hloc).1, hd]
  rw [hdefs] at hl
  exact FlatAt.ofPlainK hN hs hfN hnd (by rw [htw]; exact hN) (by rw [htw]; exact unitsFlat_plain hN hl) (by rw [htw])
    fun _ => by rw [htw]


theorem exportsOf_eq {mods : List Module} {n : _root_.Nat} {N : Module} (σ : Scope U) :
    exportsOf mods n N = ((M.definedSeq mods n N σ).filter (·.1)).map (·.2.1) := by
  rw [exportsOf, ← namesSeq_eq M n N σ, List.filter_map, List.map_map]
  rfl

theorem FlatAt.hidden_nil {mods : List Module} {n : _root_.Nat} {i : Instance} {N n' : Module}
    (h : M.FlatAt mods n i N n' []) : hiddenOf mods n N n' = [] := by
  refine List.filter_eq_nil_iff.2 fun x hx => ?_
  have := (h.names [] x).2 ⟨hx, List.not_mem_nil⟩
  rw [← exportsOf_eq (M := M), exportsOf, namesSeq_twinOf, ← exportsOf] at this
  simpa using this

/-- Instance `i` of `N` is as its proof takes it, `n'` `N` flattened. -/
def FlatOf (mods : List Module) (n : _root_.Nat) (i : Instance) (N n' : Module) : Prop :=
  ∀ fN, flattenParts mods N [] n false = .ok fN → n' = hideLocals fN → M.FlatAt mods n i N n' (hiddenOf mods n N n')

theorem FlatOf.plain {mods : List Module} {n : _root_.Nat} {i : Instance} {N n' : Module}
    (hN : Plain mods n N) (hs : Scoped mods ((flatPlain mods n N).map (·.1)) n N)
    (hnd : (n'.defs.map (·.1)).Nodup) (hl : Later n'.defs) (htw : twinMod mods n N = N) : M.FlatOf mods n i N n' := by
  intro fN hfN e
  subst e
  have h := FlatAt.ofPlain (M := M) (i := i) hN hs hfN hnd hl htw
  rwa [h.hidden_nil]

/-- A module with `LOCAL` definitions, as `PlainL` takes it, is as an
instance's proof takes it: its flattening renames them `N$x`, which it
does not export. -/
theorem FlatAt.ofPlainL {mods : List Module} {n : _root_.Nat} {i : Instance} {N fN : Module}
    (hN : PlainL mods n N) (hfN : flattenParts mods N [] n false = .ok fN) (hnd : ((hideLocals fN).defs.map (·.1)).Nodup)
    (hl : Later (hideLocals fN).defs) (htw : twinMod mods n N = N) :
    M.FlatAt mods n i N (hideLocals fN) (hiddenOf mods n N (hideLocals fN)) := by
  obtain ⟨hd, hloc, hname⟩ := flatten_plainL hN hfN
  have hdefs : (hideLocals fN).defs = hideDefs N (flatL mods n N) := by
    simp only [hideDefs, hideLocals, hd, hloc, hname]
  obtain ⟨hok, hn, hlat, hlocs⟩ := hN.hide
  have hexp : ∀ σ : Scope U, ∀ x, x ∈ exportsOf mods n N ↔ x ∈ expL mods n N := fun σ x => by
    rw [exportsOf_eq (M := M) σ]; exact names_filter hN x
  have hsub : ∀ x ∈ expL mods n N, x ∈ (hideLocals fN).defs.map (·.1) := fun x hx => by
    obtain ⟨h1, h2⟩ := expL_sub hN x hx
    rw [hdefs]
    exact hideDefs_mem_names h1 h2
  have hvis : ∀ x, (x ∈ (hideLocals fN).defs.map (·.1) ∧ x ∉ hiddenOf mods n N (hideLocals fN)) ↔ x ∈ expL mods n N :=
    fun x => by
      simp only [hiddenOf, List.mem_filter, Bool.not_eq_true', List.contains_iff_mem]
      constructor
      · rintro ⟨h1, h2⟩
        exact (hexp [] x).1 (Classical.byContradiction fun h => h2 ⟨h1, by simpa using h⟩)
      · exact fun h => ⟨hsub x h, fun ⟨_, h2⟩ => by simp [(hexp [] x).2 h] at h2⟩
  refine ⟨by rw [htw]; exact unitsFlat_plainL hN, fun c => flatten_decl hfN c, fun σ x => ?_, fun ρ x hx hH => ?_⟩
  · rw [htw, names_filter hN x, hvis]
  · rw [htw]
    have hxe := (hvis x).1 ⟨hx, hH⟩
    obtain ⟨hyF, hyl⟩ := expL_sub hN x hxe
    rw [hdefs, hide_lookup hok hn hlat hlocs _ hyF hyl, flat_lookupL hN x hxe]
    have hyD : x ∈ (M.definedSeq mods n N (M.σN mods n i N ρ)).map (·.2.1) := by
      obtain ⟨q, hq, e⟩ := List.mem_map.1 ((names_filter hN x).2 hxe)
      exact e ▸ List.mem_map_of_mem (List.mem_filter.1 hq).1
    rw [lookup_app_mem (by rw [List.map_map]; exact hyD), ← lookup_filter_true (definedSeq_flag hN hyl)]

theorem FlatOf.plainL {mods : List Module} {n : _root_.Nat} {i : Instance} {N n' : Module}
    (hN : PlainL mods n N) (hnd : (n'.defs.map (·.1)).Nodup) (hl : Later n'.defs) (htw : twinMod mods n N = N) :
    M.FlatOf mods n i N n' := by
  intro fN hfN e
  subst e
  exact FlatAt.ofPlainL hN hfN hnd hl htw

theorem FlatOf.plainK {mods : List Module} {n : _root_.Nat} {i : Instance} {N n' : Module}
    (hN : Plain mods n N) (hs : Scoped mods ((flatPlain mods n N).map (·.1)) n N)
    (hnd : (n'.defs.map (·.1)).Nodup) (hK : Plain mods n (twinMod mods n N))
    (hu : UnitsFlat mods n (twinMod mods n N))
    (hfp : (flatPlain mods n (twinMod mods n N)).map (·.1) = (flatPlain mods n N).map (·.1))
    (hσ : ∀ ρ : Scope U, M.definedSeq mods n (twinMod mods n N) (M.σN mods n i N ρ) =
      M.definedSeq mods n N (M.σN mods n i N ρ)) : M.FlatOf mods n i N n' := by
  intro fN hfN e
  subst e
  have h := FlatAt.ofPlainK (M := M) (i := i) hN hs hfN hnd hK hu hfp hσ
  rwa [h.hidden_nil]

/-- What an instance adds is named `instPre i ++ x`, `x` a definition of
its module's flattening. -/
theorem instEntries_names_at {mods : List Module} {n : _root_.Nat} {i : Instance} {N n' : Module} {D : Scope U}
    {H : List _root_.String} (hf : M.FlatAt mods n i N n' H) :
    ∀ p ∈ M.instEntries mods n i N D, ∃ x ∈ n'.defs.map (·.1), x ∉ H ∧ p.1 = instPre i ++ x := by
  intro p hp
  unfold instEntries at hp
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
  rw [List.mem_reverse, List.mem_eraseDups] at hx
  exact ⟨x, ((hf.names _ x).1 hx).1, ((hf.names _ x).1 hx).2, rfl⟩

variable (M) in
/-- An instance `i` of `N`, `n'` its module flattened, as `inst_base`
takes it, where `ρ` is in scope. -/
structure InstOk (mods : List Module) (n : _root_.Nat) (i : Instance) (N n' : Module) (ρ : Scope U) : Prop where
  params : i.params = []
  flat : M.FlatOf mods n i N n'
  noEnabled : instEnabledAll i.module (instXs i n') n'.defs n'.defs = n'.defs
  declNodup : (n'.vars ++ n'.consts).Nodup
  defsNodup : (n'.defs.map (·.1)).Nodup
  disjoint : ∀ c ∈ (n'.vars ++ n'.consts), c ∉ n'.defs.map (·.1)
  apart : ∀ c ∈ (n'.vars ++ n'.consts), ∀ x ∈ n'.defs.map (·.1), instInner i n' c ≠ instPre i ++ x
  kept : ∀ c ∈ (n'.vars ++ n'.consts), instKept i c → c ∉ substNames i n' ∧
    (ρ.lookup c = some (M.substMeaning (declaredArity mods n N c) ρ (instEs i c)) ∨ ρ.lookup c = none)
  keptArity : ∀ c ∈ (n'.vars ++ n'.consts), instKept i c → declaredArity mods n N c = 0
  unapplied : ∀ c ∈ (n'.vars ++ n'.consts), instKept i c → ρ.lookup c = none → c ≠ "SelectSeq" ∧
    (∀ q ∈ instanceDefs i n', ¬ Applies c q.2.2) ∧ ∀ c' ∈ (n'.vars ++ n'.consts), ¬ Applies c (instEs i c')
  unappliedSub : ∀ c ∈ (n'.vars ++ n'.consts), instKept i c → ρ.lookup c = none →
    ∀ c' ∈ (n'.vars ++ n'.consts).filter (!instKept i ·), ¬ Applies c (instSub i n' c').2
  substs : ∀ c ∈ (n'.vars ++ n'.consts).filter (!instKept i ·), ∀ z, Mentions z (instSub i n' c).2 →
    z ∉ (instSub i n' c).1 → z ∉ substNames i n'
  -- what the flattening defines for `c` means what `c` does in `N` (`Manyanlib/Ref/Spec/OpConst.lean`)
  values : ∀ c ∈ (n'.vars ++ n'.consts).filter (!instKept i ·),
    M.plainMeaning ρ (instSub i n' c).1 (instSub i n' c).2 = M.substMeaning (declaredArity mods n N c) ρ (instEs i c)
  later : Later n'.defs
  free : ∀ pre q post, n'.defs = pre ++ q :: post → ∀ y, Mentions y q.2.2 →
    (y ∈ (n'.vars ++ n'.consts) ∨ (y ∉ (n'.vars ++ n'.consts).map (instInner i n') ∧ ρ.lookup y = M.preludeScope.lookup y)) ∨ y ∈ pre.map (·.1)
  special : Untouched (instR i n') ["@", "$self", "$any", "SelectSeq"]
  binders : ∀ q ∈ n'.defs, Untouched (instR i n') q.2.2.binders ∧ Untouched (instR i n') q.2.1 ∧
    ∀ z, Mentions z q.2.2 → instR i n' z = none → ∀ y, instR i n' y ≠ some z

theorem InstOk.base {mods : List Module} {n : _root_.Nat} {i : Instance} {N fN : Module} {ρ : Scope U}
    (hfN : flattenParts mods N [] n false = .ok fN) (h : M.InstOk mods n i N (hideLocals fN) ρ) (y : _root_.String)
    (hy' : y ∉ instNames mods n i N (hideLocals fN)) :
    (M.instEntries mods n i N ρ ++ ρ).lookup y = (M.scopeOf ρ (instanceDefs i (hideLocals fN))).lookup y := by
  have hy : y ∉ substNames i (hideLocals fN) := fun h => hy' (List.mem_append_left _ h)
  have hf := h.flat fN hfN rfl
  have hdecl := hf.decl
  -- the kept names `ρ` does not bind, which `ρ'` binds to their free reading
  let K : _root_.String → Prop := fun c =>
    c ∈ (hideLocals fN).vars ++ (hideLocals fN).consts ∧ instKept i c = true ∧ ρ.lookup c = none
  by_cases hyK : K y
  · refine inst_other h.params hf h.noEnabled y hy fun ⟨x, hx, e⟩ => ?_
    rw [instPre_kept hyK.2.1, String.empty_append] at e
    exact h.disjoint y hyK.1 (e ▸ hx)
  let ks := ((hideLocals fN).vars ++ (hideLocals fN).consts).filter fun c => instKept i c && (ρ.lookup c).isNone
  have hks : ∀ c, c ∈ ks ↔ K c := fun c => by
    simp only [ks, K, List.mem_filter, Bool.and_eq_true, Option.isNone_iff_eq_none]
  have hkeys : (ks.map fun c => (c, Meaning.exp (M.free c))).map (·.1) = ks := by
    rw [List.map_map]; exact List.map_id' _
  let ρ' : Scope U := (ks.map fun c => (c, .exp (M.free c))) ++ ρ
  have hout : ∀ x, ¬ K x → ρ'.lookup x = ρ.lookup x := fun x hx =>
    lookup_app_not (by rw [hkeys]; exact fun h => hx ((hks x).1 h))
  have hin : ∀ x, K x → ρ'.lookup x = some (.exp (M.free x)) := fun x hx => by
    show ((ks.map fun c => (c, Meaning.exp (M.free c))) ++ ρ).lookup x = _
    rw [lookup_app_mem (by rw [hkeys]; exact (hks x).2 hx), lookup_map_self ((hks x).2 hx)]
  have hrel : RelF M K ρ ρ' := fun x => by
    by_cases hx : K x
    · exact .inr ⟨hx, hx.2.2, hin x hx⟩
    · exact .inl (hout x hx).symm
  have hSel : ¬ K "SelectSeq" := fun hk => (h.unapplied _ hk.1 hk.2.1 hk.2.2).1 rfl
  have hes : ∀ c ∈ (hideLocals fN).vars ++ (hideLocals fN).consts, ∀ x, K x → ¬ Applies x (instEs i c) :=
    fun c hc x hx => (h.unapplied x hx.1 hx.2.1 hx.2.2).2.2 c hc
  have harg : ∀ c ∈ (hideLocals fN).vars ++ (hideLocals fN).consts,
      M.argMeaning ρ (instEs i c) = M.argMeaning ρ' (instEs i c) := fun c hc => argMeaning_relF hSel hrel (hes c hc)
  have hname : ∀ c, instKept i c = true → instEs i c = .name c := fun c hk => by
    simp only [instKept, Bool.and_eq_true] at hk
    obtain ⟨-, hk⟩ := hk
    split at hk
    · next z e => simp only [beq_iff_eq] at hk; rw [e, hk]
    · exact absurd hk Bool.false_ne_true
  have h0 := inst_base (ρ := ρ') (n' := hideLocals fN) h.params hf h.noEnabled h.declNodup h.defsNodup h.disjoint h.apart
    (fun c hc hk => ⟨(h.kept c hc hk).1, by
      by_cases hcK : K c
      · rw [hin c hcK, hname c hk, h.keptArity c hc hk]
        unfold substMeaning
        rw [if_pos rfl]
        simp only [den, hin c hcK]
      · rw [hout c hcK, ← substMeaning_congr (harg c hc)]
        exact (h.kept c hc hk).2.resolve_right fun e => hcK ⟨hc, hk, e⟩⟩)
    h.substs
    (fun c hc => by
      rw [← substMeaning_congr (harg c (List.mem_filter.1 hc).1), ← h.values c hc]
      exact (plainMeaning_relF hSel hrel fun x hx => h.unappliedSub x hx.1 hx.2.1 hx.2.2 _ hc).symm)
    h.later
    (fun pre q post e z hz => by
      rcases h.free pre q post e z hz with (h1 | ⟨h1, h2⟩) | h3
      · exact .inl (.inl h1)
      · by_cases hzK : K z
        · exact .inl (.inl hzK.1)
        · exact .inl (.inr ⟨h1, by rw [hout z hzK]; exact h2⟩)
      · exact .inr h3)
    h.special h.binders y hy (fun h => hy' (List.mem_append_right _ h))
  have hE : M.instEntries mods n i N ρ' = M.instEntries mods n i N ρ := by
    have hσ : ((declared mods n N).map fun c => (c, M.substMeaning (declaredArity mods n N c) ρ' ((i.substs.lookup c).getD (.name c)))) =
        (declared mods n N).map fun c => (c, M.substMeaning (declaredArity mods n N c) ρ ((i.substs.lookup c).getD (.name c))) :=
      List.map_congr_left fun c hc => congrArg (c, ·) (substMeaning_congr (harg c ((hdecl c).1 hc))).symm
    unfold instEntries withParams
    simp only [h.params, List.isEmpty_nil, ite_true, hσ]
  rw [lookup_append_congr _ fun _ => (hout y hyK).symm, ← hE, h0]
  exact ((scopeOf_relF hSel (fun q hq x hx => (h.unapplied x hx.1 hx.2.1 hx.2.2).2.1 q hq) hrel y).resolve_right
    fun ⟨hk, _⟩ => hyK hk).symm

/-- What an instance `InstOk` takes adds is named as its flattening's
definitions are. -/
theorem instEntries_names {mods : List Module} {n : _root_.Nat} {i : Instance} {N fN : Module} {ρ D : Scope U}
    (hfN : flattenParts mods N [] n false = .ok fN) (h : M.InstOk mods n i N (hideLocals fN) ρ) :
    ∀ p ∈ M.instEntries mods n i N D, p.1 ∈ (instanceDefs i (hideLocals fN)).map (·.1) := by
  intro p hp
  obtain ⟨x, hx', -, e⟩ := instEntries_names_at (h.flat fN hfN rfl) p hp
  rw [e, instanceDefs_simple h.params h.noEnabled, List.map_append, List.mem_append]
  refine .inr (List.mem_map.2 ?_)
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx'
  exact ⟨_, List.mem_map.2 ⟨q, hq, rfl⟩, rfl⟩

variable (M) in
/-- An instance with parameters, `I(p) == INSTANCE N`, as `InstOk` takes
one without, but each constant and variable of `N` declared without
arguments, and the names `ref` binds `p` to (`instFresh`) apart from
those of `N` and of the instance; each name of `N` applied to as many
arguments as it takes. -/
structure InstOkP (mods : List Module) (n : _root_.Nat) (i : Instance) (N n' : Module) (ρ : Scope U) : Prop where
  params : i.params ≠ []
  named : (instPre i).isEmpty = false
  flat : M.FlatOf mods n i N n'
  noEnabled : instEnabledAll i.module (instXs i n') n'.defs n'.defs = n'.defs
  declNodup : (n'.vars ++ n'.consts).Nodup
  defsNodup : (n'.defs.map (·.1)).Nodup
  disjoint : ∀ c ∈ (n'.vars ++ n'.consts), c ∉ n'.defs.map (·.1)
  apart : ∀ c ∈ (n'.vars ++ n'.consts), ∀ x ∈ n'.defs.map (·.1), instInner i n' c ≠ instPre i ++ x
  substs : ∀ c ∈ n'.vars ++ n'.consts, ∀ z, Mentions z (instSub i n' c).2 → z ∉ (instSub i n' c).1 →
    z ∉ substNames i n'
  /-- What the flattening defines for `c`, under the parameters bound to
  any `A`, means what `c` does there (`Manyanlib/Ref/Spec/OpConst.lean`). -/
  values : ∀ A : List (Arg U), A.length = i.params.length → ∀ c ∈ n'.vars ++ n'.consts,
    M.plainMeaning (M.bindParams i.params A ++ ρ) (instSub i n' c).1 (instSub i n' c).2 =
      M.substMeaning (declaredArity mods n N c) (M.bindParams i.params A ++ ρ) (instEs i c)
  subKinds : ∀ c ∈ n'.vars ++ n'.consts, instK n' c = (instSub i n' c).1.length
  subApart : ∀ c ∈ n'.vars ++ n'.consts, ∀ x ∈ (instSub i n' c).1, x ∉ i.params ∧ x ≠ instInner i n' c
  freshNodup : (instFresh i).Nodup
  freshApart : (∀ c ∈ n'.vars ++ n'.consts, instInner i n' c ∉ instFresh i) ∧
    (∀ q ∈ n'.defs, instPre i ++ q.1 ∉ instFresh i) ∧ ∀ y ∈ ["@", "$self", "$any", "SelectSeq"], y ∉ instFresh i
  kinds : ∀ q ∈ n'.defs, instK n' q.1 = q.2.1.length
  later : Later n'.defs
  free : ∀ pre q post, n'.defs = pre ++ q :: post → ∀ y, Mentions y q.2.2 →
    (y ∈ (n'.vars ++ n'.consts) ∨ (y ∉ (n'.vars ++ n'.consts).map (instInner i n') ∧ ρ.lookup y = M.preludeScope.lookup y)) ∨ y ∈ pre.map (·.1)
  special : Untouched (instR i n') ["@", "$self", "$any", "SelectSeq"]
  defs : ∀ q ∈ n'.defs, ¬ Mentions q.1 q.2.2 ∧
    ¬ Mentions (instPre i ++ q.1) (q.2.2.rename (curryRen ((instFresh i).map .name) (instR i n') (instK n')) q.2.1) ∧
    Untouched (instR i n') q.2.2.binders ∧ (∀ y ∈ q.2.2.binders, y ∉ instFresh i) ∧
    Untouched (instR i n') q.2.1 ∧ (∀ p ∈ q.2.1, p ∉ instFresh i) ∧
    (∀ z, Mentions z q.2.2 → instR i n' z = none → (∀ y, instR i n' y ≠ some z) ∧ z ∉ instFresh i) ∧
    (∀ z, Bare z q.2.2 → instR i n' z ≠ none → QFresh (instR i n') (instFresh i) (instK n') z) ∧
    (∀ z, Applies z q.2.2 → instR i n' z ≠ none → instK n' z ≠ 0)

omit M in
theorem instKept_named {i : Instance} (h : (instPre i).isEmpty = false) (c : _root_.String) : instKept i c = false := by
  simp [instKept, h]

theorem InstOkP.base {mods : List Module} {n : _root_.Nat} {i : Instance} {N fN : Module} {ρ : Scope U}
    (hfN : flattenParts mods N [] n false = .ok fN) (h : M.InstOkP mods n i N (hideLocals fN) ρ) (y : _root_.String)
    (hy' : y ∉ instNames mods n i N (hideLocals fN)) :
    (M.instEntries mods n i N ρ ++ ρ).lookup y = (M.scopeOf ρ (instanceDefs i (hideLocals fN))).lookup y := by
  have hy : y ∉ substNames i (hideLocals fN) := fun h => hy' (List.mem_append_left _ h)
  have hf := h.flat fN hfN rfl
  have hdecl := hf.decl
  have hfilt : ((hideLocals fN).vars ++ (hideLocals fN).consts).filter (!instKept i ·) =
      (hideLocals fN).vars ++ (hideLocals fN).consts :=
    List.filter_eq_self.2 fun c _ => by simp [instKept_named h.named c]
  unfold substNames at hy
  rw [hfilt] at hy
  rw [instanceDefs_params h.params h.noEnabled, hfilt]
  by_cases hx : ∃ x ∈ (hideLocals fN).defs.map (·.1), y = instPre i ++ x
  · obtain ⟨x, hx, rfl⟩ := hx
    have hin : (((hideLocals fN).vars ++ (hideLocals fN).consts).map (instInner i (hideLocals fN))).Nodup := by
      rw [List.Nodup, List.pairwise_map]
      refine h.declNodup.imp_of_mem fun {a b} ha hb hab e => hab ?_
      rw [instInner_subst ha (instKept_named h.named a), instInner_subst hb (instKept_named h.named b)] at e
      exact (String.append_right_inj _).mp e
    have hstep := instance_step_params (M := M) (ρ := ρ) (opd := declaredArity mods n N) (g := (instPre i ++ ·))
      (imgc := instInner i (hideLocals fN)) (es := instEs i) (k := instK (hideLocals fN))
      (sp := fun c => (instSub i (hideLocals fN) c).1) (sb := fun c => (instSub i (hideLocals fN) c).2)
      h.params (by simp [instFresh]) h.freshNodup hin h.defsNodup h.disjoint
      (fun a _ b _ e => (String.append_right_inj _).mp e) h.apart
      h.values h.subKinds (fun c hc x hx => (h.subApart c hc x hx).1) (fun c hc hx => (h.subApart c hc _ hx).2 rfl) h.kinds
      (fun c hc z hz hzs => by have := h.substs c hc z hz hzs; unfold substNames at this; rwa [hfilt] at this)
      h.freshApart.1 h.freshApart.2.1 h.later h.free
      (by rw [extAll_instR h.defsNodup h.disjoint]; exact h.special) h.freshApart.2.2
      (by rw [extAll_instR h.defsNodup h.disjoint]; exact h.defs) x hx
    rw [extAll_instR h.defsNodup h.disjoint] at hstep
    rw [hstep, List.lookup_append, instEntries_lookup hf hx (fun h => hy' (List.mem_append_right _ (List.mem_map_of_mem h))), Option.some_or]
    congr 2
    funext ρ'
    congr 1
    refine scopeOf_agree_later (fun _ => True) (hideLocals fN).defs (fun z _ => ?_)
      (fun _ _ _ _ _ _ => .inl trivial) x (.inl trivial)
    unfold σN
    rw [List.lookup_append, List.lookup_append, lookup_map_congr (l := declared mods n N) hdecl]
    rfl
  · have hnot : (M.instEntries mods n i N ρ).lookup y = none := by
      unfold instEntries
      refine lookup_prefix_not fun x hxl e => hx ⟨x, ?_, e⟩
      rw [List.mem_reverse, List.mem_eraseDups] at hxl
      exact ((hf.names _ x).1 hxl).1
    rw [List.lookup_append, hnot, Option.none_or, scopeOf_lookup]
    rw [List.map_append, List.mem_append, not_or, List.map_map, List.map_map]
    refine ⟨fun h' => hy ?_, fun h' => hx ?_⟩
    · obtain ⟨c, hc, e⟩ := List.mem_map.1 h'; exact List.mem_map.2 ⟨c, hc, e⟩
    · obtain ⟨q, hq, e⟩ := List.mem_map.1 h'; exact ⟨q.1, List.mem_map.2 ⟨q, hq, rfl⟩, e.symm⟩

/-- What an instance `InstOkP` takes adds is named as its flattening's
definitions are. -/
theorem InstOkP.names {mods : List Module} {n : _root_.Nat} {i : Instance} {N fN : Module} {ρ D : Scope U}
    (hfN : flattenParts mods N [] n false = .ok fN) (h : M.InstOkP mods n i N (hideLocals fN) ρ) :
    ∀ p ∈ M.instEntries mods n i N D, p.1 ∈ (instanceDefs i (hideLocals fN)).map (·.1) := by
  intro p hp
  obtain ⟨x, hx', -, e⟩ := instEntries_names_at (h.flat fN hfN rfl) p hp
  rw [e, instanceDefs_params h.params h.noEnabled, List.map_append, List.mem_append]
  refine .inr (List.mem_map.2 ?_)
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx'
  exact ⟨_, List.mem_map.2 ⟨q, hq, rfl⟩, rfl⟩

/-- What an instance adds depends only on the names its substitutions
mention. -/
theorem instEntries_agree_any {mods : List Module} {n : _root_.Nat} {i : Instance} {N : Module} {ρ ρ' : Scope U}
    (h : ∀ c ∈ declared mods n N, Agree ρ ρ' (instEs i c)) :
    M.instEntries mods n i N ρ = M.instEntries mods n i N ρ' := by
  have hσ : ∀ l : Scope U, (declared mods n N).map (fun c =>
      (c, M.substMeaning (declaredArity mods n N c) (l ++ ρ) ((i.substs.lookup c).getD (.name c)))) =
      (declared mods n N).map (fun c => (c, M.substMeaning (declaredArity mods n N c) (l ++ ρ') ((i.substs.lookup c).getD (.name c)))) :=
    fun l => List.map_congr_left fun c hc => congrArg (c, ·) (substMeaning_congr (argMeaning_agree fun z hz => by
      rw [List.lookup_append, List.lookup_append, h c hc z hz]))
  have h0 := hσ []
  simp only [List.nil_append] at h0
  unfold instEntries withParams
  by_cases hp : i.params.isEmpty = true
  · simp only [hp, ite_true, h0]
  · simp only [hp, Bool.false_eq_true, ite_false, hσ]

/-- An instance `InstOk` or `InstOkP` takes: what both give. -/
theorem instOk_or {mods : List Module} {n : _root_.Nat} {i : Instance} {N fN : Module} {ρ : Scope U}
    (hfN : flattenParts mods N [] n false = .ok fN)
    (h : M.InstOk mods n i N (hideLocals fN) ρ ∨ M.InstOkP mods n i N (hideLocals fN) ρ) :
    UnitsFlat mods n (twinMod mods n N) ∧
    (∀ D : Scope U, ∀ p ∈ M.instEntries mods n i N D, p.1 ∈ (instanceDefs i (hideLocals fN)).map (·.1)) ∧
    ∀ y, y ∉ instNames mods n i N (hideLocals fN) →
      (M.instEntries mods n i N ρ ++ ρ).lookup y = (M.scopeOf ρ (instanceDefs i (hideLocals fN))).lookup y := by
  rcases h with h | h
  · exact ⟨(h.flat fN hfN rfl).units,
      fun _ => instEntries_names hfN h, h.base hfN⟩
  · exact ⟨(h.flat fN hfN rfl).units,
      fun _ => h.names hfN, h.base hfN⟩

omit M in
/-- The definitions an instance adds, flattened: none for a standard module's. -/
def instDefsOf (mods : List Module) (k : _root_.Nat) (i : Instance) : List (_root_.String × List _root_.String × Expr) :=
  match mods.find? (·.name == i.module) with
  | none => []
  | some N => match flattenParts mods N [] k false with
    | .ok fN => instanceDefs i (hideLocals fN)
    | .error _ => []

omit M in
/-- The names module `m` defines before its instance `i`: one the
instance gives again it does not (SANY keeps the first). -/
def earlier (m : Module) (i : Instance) : List _root_.String := (m.defs.take i.after).map (·.1)

omit M in
/-- A unit of a module, flattened. -/
def unitDefs (mods : List Module) (k : _root_.Nat) (m : Module) :
    (_root_.String × List _root_.String × Expr) ⊕ Instance → List (_root_.String × List _root_.String × Expr)
  | .inl q => [q]
  | .inr i => (instDefsOf mods k i).filter (!(earlier m i).contains ·.1)

/-- Dropping the definitions of the names `E`, each that a name `G`
holds of needs meaning beneath what it means where defined: the names
`G` holds of mean the same, where every one that is not dropped does and
the definitions kept mention only those. -/
theorem scopeOf_drop {ρ : Scope U} {E : List _root_.String} (G : _root_.String → Prop) (hG : ∀ y, y ∉ E → G y) :
    ∀ (D pre : List (_root_.String × List _root_.String × Expr)) (ρ1 : Scope U),
      (∀ q ∈ D, q.1 ∉ E → ∀ z, Mentions z q.2.2 → G z) →
      (∀ A q B, D = A ++ q :: B → q.1 ∈ E → G q.1 →
        ρ.lookup q.1 = some (M.meaningOf (M.scopeOf ρ (pre ++ A)) q.1 q.2.1 q.2.2)) →
      (∀ y, G y → ρ1.lookup y = (M.scopeOf ρ pre).lookup y) → (∀ y ∈ E, ρ1.lookup y = ρ.lookup y) →
      ∀ y, G y → (M.scopeOf ρ1 (D.filter (!E.contains ·.1))).lookup y = (M.scopeOf ρ (pre ++ D)).lookup y
  | [], pre, ρ1, _, _, h1, _ => fun y hy => by rw [List.append_nil]; exact h1 y hy
  | q :: D, pre, ρ1, hk, hd, h1, h2 => by
    have hnil : ∀ r : Scope U, M.scopeOf r [] = r := fun _ => rfl
    have hd' : ∀ A q' B, D = A ++ q' :: B → q'.1 ∈ E → G q'.1 →
        ρ.lookup q'.1 = some (M.meaningOf (M.scopeOf ρ (pre ++ [q] ++ A)) q'.1 q'.2.1 q'.2.2) := fun A q' B e =>
      by rw [List.append_assoc]; exact hd (q :: A) q' B (by rw [e]; rfl)
    have hk' : ∀ q' ∈ D, q'.1 ∉ E → ∀ z, Mentions z q'.2.2 → G z := fun q' h => hk q' (.tail _ h)
    obtain ⟨x, ps, d⟩ := q
    rw [show pre ++ (x, ps, d) :: D = (pre ++ [(x, ps, d)]) ++ D by simp]
    by_cases hx : x ∈ E
    · rw [List.filter_cons_of_neg (by simpa using hx)]
      refine scopeOf_drop G hG D _ ρ1 hk' hd' (fun y hy => ?_) h2
      rw [scopeOf_append, scopeOf_cons, hnil]
      simp only [List.lookup]
      split
      · next he =>
        have hy' : y = x := by simpa using he
        subst hy'
        rw [h2 y hx, hd [] (y, ps, d) D rfl hx hy, List.append_nil]
      · exact h1 y hy
    · rw [List.filter_cons_of_pos (by simpa using hx), scopeOf_cons]
      refine scopeOf_drop G hG D _ _ hk' hd' (fun y hy => ?_) (fun y hy => ?_)
      · rw [scopeOf_append, scopeOf_cons, hnil]
        simp only [List.lookup]
        split
        · congr 1
          exact meaningOf_congr fun z hz => h1 z (hk _ (.head _) hx z hz)
        · exact h1 y hy
      · simp only [List.lookup]
        have : (y == x) = false := beq_false_of_ne fun e => hx (e ▸ hy)
        rw [this]; exact h2 y hy

variable (M) in
/-- A unit of a module, where `ρ` is in scope, that mentions no name
`bad` holds and makes only such names its own: a definition, an instance
of a standard module, or one `InstOk` takes, in module `m`. -/
def UnitOk (mods : List Module) (n : _root_.Nat) (bad : _root_.String → Prop) (m : Module) (ρ : Scope U) :
    (_root_.String × List _root_.String × Expr) ⊕ Instance → Prop
  | .inl q => ∀ z, Mentions z q.2.2 → ¬ bad z
  | .inr i => mods.find? (·.name == i.module) = none ∨
      ∃ N fN, mods.find? (·.name == i.module) = some N ∧ flattenParts mods N [] n false = .ok fN ∧
        (M.InstOk mods n i N (hideLocals fN) ρ ∨ M.InstOkP mods n i N (hideLocals fN) ρ) ∧
        (∀ z ∈ instNames mods n i N (hideLocals fN), bad z) ∧
        (∀ c ∈ declared mods n N, ∀ z, Mentions z (instEs i c) → ¬ bad z) ∧
        -- a name `m` has already that the instance's own definitions use
        -- means there what it means in the instance
        ∀ A q B, instanceDefs i (hideLocals fN) = A ++ q :: B → q.1 ∈ earlier m i →
          (∃ q' ∈ instanceDefs i (hideLocals fN), q'.1 ∉ earlier m i ∧ Mentions q.1 q'.2.2) →
          ρ.lookup q.1 = some (M.meaningOf (M.scopeOf ρ A) q.1 q.2.1 q.2.2)

theorem lookup_filter_not {α} {T : List _root_.String} {L R : List (_root_.String × α)} {y : _root_.String}
    (hy : y ∉ T) : (L.filter (fun p => !T.contains p.1) ++ R).lookup y = (L ++ R).lookup y := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    by_cases hp : p.1 ∈ T
    · rw [List.filter_cons_of_neg (by simpa using hp), ih, List.cons_append]
      simp only [List.lookup]
      rw [beq_false_of_ne fun e => hy (by rw [e]; exact hp)]
    · rw [List.filter_cons_of_pos (by simpa using hp), List.cons_append, List.cons_append]
      simp only [List.lookup]
      split
      · rfl
      · exact ih

theorem not_mem_filter_names {α} {T : List _root_.String} (L : List (_root_.String × α)) {y : _root_.String}
    (hy : y ∈ T) : y ∉ (L.filter (fun p => !T.contains p.1)).map (·.1) := fun h => by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
  simp [hy] at hp

/-- Unit by unit, the draft's scope and the flattening's agree but on
`bad` names, where the names the draft has above `B` are among `S`, no
instance's flattening names one of those or of a unit before it, and
what `m` defines before an instance the draft has. -/
theorem units_agree {mods : List Module} {n : _root_.Nat} {bad : _root_.String → Prop} {B : Scope U} {m : Module} :
    ∀ (us : List ((_root_.String × List _root_.String × Expr) ⊕ Instance)) (X Fl : Scope U) (S : List _root_.String),
      (∀ y, ¬ bad y → (X ++ B).lookup y = Fl.lookup y) →
      (∀ pre u post, us = pre ++ u :: post → M.UnitOk mods n bad m (M.scopeOf Fl (pre.flatMap (unitDefs mods n m))) u) →
      (∀ y ∈ X.map (·.1), y ∈ S) →
      (∀ pre i post, us = pre ++ .inr i :: post → ∀ y ∈ (unitDefs mods n m (.inr i)).map (·.1),
        y ∉ S ∧ y ∉ (pre.flatMap (unitDefs mods n m)).map (·.1)) →
      (∀ pre i post, us = pre ++ .inr i :: post → ∀ y ∈ earlier m i,
        y ∈ X.map (·.1) ∨ ∃ q, q.1 = y ∧ .inl q ∈ pre) →
      ∀ y, ¬ bad y → (us.foldl (M.unitScope mods n B.length) (X ++ B)).lookup y =
        (M.scopeOf Fl (us.flatMap (unitDefs mods n m))).lookup y
  | [], _, _, _, h, _, _, _, _ => h
  | u :: us, X, Fl, S, h, hu, hX, hfr, hE => by
    rw [List.foldl_cons, List.flatMap_cons, scopeOf_append]
    have hu0 := hu [] u us rfl
    simp only [List.flatMap_nil] at hu0
    change M.UnitOk mods n bad m Fl u at hu0
    have hB : ((X ++ B).take ((X ++ B).length - B.length)) = X := by
      rw [List.length_append, Nat.add_sub_cancel, List.take_left' rfl]
    -- the unit adds `X'` above `B`, named among its flattening's names
    obtain ⟨X', hX', hn, hl, hsup, hinl⟩ : ∃ X' : Scope U, M.unitScope mods n B.length (X ++ B) u = X' ++ B ∧
        (∀ y ∈ X'.map (·.1), y ∈ S ∨ y ∈ (unitDefs mods n m u).map (·.1)) ∧
        (∀ y, ¬ bad y → (X' ++ B).lookup y = (M.scopeOf Fl (unitDefs mods n m u)).lookup y) ∧
        (∀ y ∈ X.map (·.1), y ∈ X'.map (·.1)) ∧ ∀ q, u = .inl q → q.1 ∈ X'.map (·.1) := by
      match u, hu0 with
      | .inl (x, ps, d), hm =>
        refine ⟨(x, M.meaningOf (X ++ B) x ps d) :: X, rfl, fun y hy => ?_, fun y hy => ?_,
          fun y hy => .tail _ hy, fun q e => by cases e; exact .head _⟩
        · simp only [List.map_cons, List.mem_cons] at hy
          rcases hy with rfl | hy
          · exact .inr (by simp [unitDefs])
          · exact .inl (hX y hy)
        · show (((x, M.meaningOf (X ++ B) x ps d) :: (X ++ B)).lookup y) = ((x, M.meaningOf Fl x ps d) :: Fl).lookup y
          rw [meaningOf_congr fun z hz => h z (hm z hz)]
          simp only [List.lookup]
          split
          · rfl
          · exact h y hy
      | .inr i, .inl hf =>
        refine ⟨X, by simp only [unitScope, hf], fun y hy => .inl (hX y hy), fun y hy => ?_, fun _ h => h,
          fun _ e => by cases e⟩
        simp only [unitDefs, instDefsOf, hf, List.filter_nil]; exact h y hy
      | .inr i, .inr ⟨N, fN, hf, hfN, hok, hsub, hes, hdrop⟩ =>
        have hud : unitDefs mods n m (.inr i) =
            (instanceDefs i (hideLocals fN)).filter (!(earlier m i).contains ·.1) := by
          simp only [unitDefs, instDefsOf, hf, hfN]
        have hEX : ∀ y ∈ earlier m i, y ∈ X.map (·.1) := fun y hy =>
          (hE [] i us rfl y hy).resolve_right (by simp)
        have hmem : ∀ p ∈ M.instEntries mods n i N (X ++ B), p.1 ∉ earlier m i →
            p.1 ∈ (unitDefs mods n m (.inr i)).map (·.1) := fun p hp hpE => by
          obtain ⟨q, hq, e⟩ := List.mem_map.1 ((instOk_or hfN hok).2.1 _ p hp)
          rw [hud]
          exact List.mem_map.2 ⟨q, List.mem_filter.2 ⟨hq, by simpa [e] using hpE⟩, e⟩
        have hsame : (M.instEntries mods n i N (X ++ B)).filter (fun p => !(X.map (·.1)).contains p.1) =
            (M.instEntries mods n i N (X ++ B)).filter (fun p => !(earlier m i).contains p.1) := by
          refine List.filter_congr fun p hp => ?_
          by_cases hpE : p.1 ∈ earlier m i
          · simp [hpE, hEX _ hpE]
          · have := (hfr [] i us rfl p.1 (hmem p hp hpE)).1
            rw [show ((X.map (·.1)).contains p.1) = false by simpa using fun h => this (hX _ h),
              show ((earlier m i).contains p.1) = false by simpa using hpE]
        refine ⟨(M.instEntries mods n i N (X ++ B)).filter (fun p => !(earlier m i).contains p.1) ++ X,
          by simp only [unitScope, hf, hB, hsame, List.append_assoc], fun y hy => ?_, fun y hy => ?_,
          fun y hy => by rw [List.map_append]; exact List.mem_append_right _ hy, fun _ e => by cases e⟩
        · rw [List.map_append, List.mem_append] at hy
          rcases hy with hy | hy
          · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
            obtain ⟨hp, hpE⟩ := List.mem_filter.1 hp
            exact .inr (hmem p hp (by simpa using hpE))
          · exact .inl (hX y hy)
        · rw [hud, List.append_assoc]
          by_cases hyE : y ∈ earlier m i
          · rw [lookup_app_not (not_mem_filter_names _ hyE), h y hy, scopeOf_lookup (not_mem_filter_names _ hyE)]
          · let G : _root_.String → Prop := fun z => z ∉ earlier m i ∨
              ∃ q' ∈ instanceDefs i (hideLocals fN), q'.1 ∉ earlier m i ∧ Mentions z q'.2.2
            rw [lookup_filter_not hyE, scopeOf_drop (ρ := Fl) G (fun _ h => .inl h) _ [] Fl
              (fun q hq hqE z hz => by
                by_cases hzE : z ∈ earlier m i
                · exact .inr ⟨q, hq, hqE, hz⟩
                · exact .inl hzE)
              (fun A q B e hqE hG => by
                rw [List.nil_append]; exact hdrop A q B e hqE (hG.resolve_left fun h => h hqE))
              (fun _ _ => rfl) (fun _ _ => rfl) y (.inl hyE), List.nil_append,
              instEntries_agree_any fun c hc z hz => h z (hes c hc z hz),
              ← (instOk_or hfN hok).2.2 y fun hy' => hy (hsub y hy')]
            have h' := h y hy
            simp only [List.lookup_append] at h' ⊢
            rw [h']
    rw [hX']
    refine units_agree us X' _ (S ++ (unitDefs mods n m u).map (·.1)) hl (fun pre v post e => ?_)
      (fun y hy => (hn y hy).elim (fun h => List.mem_append_left _ h) (fun h => List.mem_append_right _ h))
      (fun pre i post e y hy => ?_) (fun pre i post e y hy => ?_)
    · have := hu (u :: pre) v post (by rw [e]; rfl)
      simpa only [List.flatMap_cons, scopeOf_append] using this
    · obtain ⟨h1, h2⟩ := hfr (u :: pre) i post (by rw [e]; rfl) y hy
      simp only [List.flatMap_cons, List.map_append, List.mem_append, not_or] at h2
      exact ⟨by rw [List.mem_append, not_or]; exact ⟨h1, h2.1⟩, h2.2⟩
    · rcases hE (u :: pre) i post (by rw [e]; rfl) y hy with h1 | ⟨q, hq, h2⟩
      · exact .inl (hsup y h1)
      · rcases List.mem_cons.1 h2 with h2 | h2
        · exact .inl (hq ▸ hinl q h2.symm)
        · exact .inr ⟨q, hq, h2⟩

omit M in
theorem forIn_defs' {α ε : Type} {xs : List α} {body : α → Module → Except ε (ForInStep Module)}
    {D : α → List (_root_.String × List _root_.String × Expr)}
    (hb : ∀ x ∈ xs, ∀ s r, body x s = .ok r → ∃ s', r = .yield s' ∧ s'.defs = s.defs ++ D x) :
    ∀ {s out}, forIn xs s body = .ok out → out.defs = s.defs ++ xs.flatMap D := by
  induction xs with
  | nil => intro s out h; cases h; simp
  | cons x xs ih =>
    intro s out h
    rw [List.forIn_cons] at h
    cases hx : body x s with
    | error => rw [hx] at h; cases h
    | ok r =>
      rw [hx] at h
      obtain ⟨s', rfl, hd⟩ := hb x (List.mem_cons_self) s r hx
      rw [ih (fun y hy => hb y (List.mem_cons_of_mem _ hy)) h, hd, List.flatMap_cons, List.append_assoc]

omit M in
theorem mem_units {m : Module} (ha : ∀ i ∈ m.instances, i.after ≤ m.defs.length)
    (u : (_root_.String × List _root_.String × Expr) ⊕ Instance) :
    u ∈ units m ↔ (∃ q ∈ m.defs, u = .inl q) ∨ ∃ i ∈ m.instances, u = .inr i := by
  unfold units
  simp only [List.mem_flatMap, List.mem_range, List.mem_append, List.mem_map, List.mem_filter, Option.mem_toList,
    Option.map_eq_some_iff, beq_iff_eq]
  constructor
  · rintro ⟨k, hk, ⟨i, ⟨hi, -⟩, rfl⟩ | ⟨q, hq, rfl⟩⟩
    · exact .inr ⟨i, hi, rfl⟩
    · exact .inl ⟨q, List.mem_of_getElem? hq, rfl⟩
  · rintro (⟨q, hq, rfl⟩ | ⟨i, hi, rfl⟩)
    · obtain ⟨k, hk, e⟩ := List.getElem_of_mem hq
      exact ⟨k, by omega, .inr ⟨q, by rw [List.getElem?_eq_getElem hk, e], rfl⟩⟩
    · exact ⟨i.after, by have := ha i hi; omega, .inl ⟨i, ⟨hi, rfl⟩, rfl⟩⟩

omit M in
/-- What the modules `m` extends flatten to, in turn, each with its
`LOCAL` names hidden. -/
def extFlat (mods : List Module) (k : _root_.Nat) (m : Module) : List (_root_.String × List _root_.String × Expr) :=
  m.extends_.flatMap (extPart mods k m)

omit M in
/-- A module that extends only modules as `PlainL` takes them, flattened:
what it extends, its instances' definitions, then its own. -/
theorem flatten_parts {mods : List Module} {k : _root_.Nat} {m fm : Module}
    (hp : ∀ x ∈ m.extends_, ∀ e, mods.find? (·.name == x) = some e → PlainL mods k e)
    (hc : ∀ q ∈ m.defs, "$capture" ∉ q.2.2.uses) (h : flattenParts mods m [] (k + 1) false = .ok fm) :
    fm.defs = extFlat mods k m ++ interleave (m.instances.map fun i =>
      (if (mods.find? (·.name == i.module)).isSome then min i.after m.defs.length else 0,
        (instDefsOf mods k i).filter (!((m.defs.take i.after).map (·.1)).contains ·.1))) m.defs := by
  unfold flattenParts at h
  simp only [List.forIn_nil, pure, Except.pure, ↓reduceIte, Bool.false_eq_true] at h
  obtain ⟨_, -, h⟩ := ok_bind h
  obtain ⟨s0, hs0, h⟩ := ok_bind h
  obtain ⟨sh, hsh, h⟩ := ok_bind h
  cases hsh
  simp only [Module.renameOwn_nil] at h
  have he := forIn_defs' (D := extPart mods k m) (fun x hx s r hr => by
        split at hr
        · next e hfind =>
          obtain ⟨fe, hfe, hr⟩ := ok_bind hr
          cases hr
          obtain ⟨d1, l1, n1⟩ := flatten_plainL (hp x hx e hfind) hfe
          refine ⟨_, rfl, ?_⟩
          simp only [extPart, hfind, hideDefs, hideLocals, d1, l1, n1]
        · next hnone =>
          cases hr
          refine ⟨_, rfl, ?_⟩
          unfold extPart
          split
          · next e hfind => exact absurd hfind (hnone e)
          · simp) hs0
  obtain ⟨s1, hs1, h⟩ := ok_bind h
  obtain ⟨_, -, h⟩ := ok_bind h
  obtain ⟨adds, hadds, h⟩ := ok_bind h
  cases h
  have hd := forIn_defs' (D := fun i => (instDefsOf mods k i).filter
      (!((m.defs.take i.after).map (·.1)).contains ·.1)) (fun i _ s r hr => by
    cases hf : mods.find? (·.name == i.module) with
    | none =>
      simp only [hf, Option.isNone_none, Bool.true_and] at hr
      split at hr
      · cases hr; exact ⟨s, rfl, by simp [instDefsOf, hf]⟩
      · split at hr <;> simp [unknown, undef, bind, Except.bind] at hr
    | some N =>
      simp only [hf, Option.isNone_some, Bool.false_and, Bool.false_eq_true, ite_false] at hr
      obtain ⟨fN, hfN, hr⟩ := ok_bind hr
      cases hr
      exact ⟨_, rfl, by simp [instDefsOf, hf, hfN]⟩) hs1
  have hg := mapM_ok_eq (g := fun i =>
      (if (mods.find? (·.name == i.module)).isSome then min i.after m.defs.length else 0,
        (instDefsOf mods k i).filter (!((m.defs.take i.after).map (·.1)).contains ·.1))) (fun i _ r hr => by
    cases hf : mods.find? (·.name == i.module) with
    | none => simp only [hf] at hr; cases hr; simp [instDefsOf, hf]
    | some N =>
      simp only [hf] at hr
      obtain ⟨fN, hfN, hr⟩ := ok_bind hr
      cases hr
      simp [instDefsOf, hf, hfN]) hadds
  simp only [List.nil_append] at he
  simp only [he, hg, List.contains_nil, Bool.not_false, ite_true]
  unfold extFlat
  congr 2
  rw [List.map_map]
  conv => rhs; rw [← List.map_id m.defs]
  apply List.map_congr_left
  intro ⟨d, ps, e⟩ hq
  dsimp only [Function.comp_apply, id]
  congr 2
  exact Expr.rename_self _ e [] fun y hy _ => by
    have : y ≠ "$capture" := fun h => hc _ hq (h ▸ hy)
    simp [this]

omit M in
theorem flatMap_apart {α β} {g : α → List β} {a b : α} {y : β} :
    ∀ {l : List α}, (l.flatMap g).Nodup → a ∈ l → b ∈ l → a ≠ b → y ∈ g a → y ∈ g b → False
  | [], _, ha, _, _, _, _ => by cases ha
  | c :: l, h, ha, hb, hab, hya, hyb => by
    rw [List.flatMap_cons, List.nodup_append] at h
    obtain ⟨-, hl, hd⟩ := h
    rcases List.mem_cons.1 ha with ea | ha' <;> rcases List.mem_cons.1 hb with eb | hb'
    · exact hab (ea.trans eb.symm)
    · subst ea; exact hd y hya y (List.mem_flatMap.2 ⟨b, hb', hyb⟩) rfl
    · subst eb; exact hd y hyb y (List.mem_flatMap.2 ⟨a, ha', hya⟩) rfl
    · exact flatMap_apart hl ha' hb' hab hya hyb

omit M in
theorem flatMap_congr' {α β} {f g : α → List β} : ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | x :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h x (.head _), flatMap_congr' fun y hy => h y (.tail _ hy)]

omit M in
/-- What `m` defines before an instance comes before it in its units. -/
theorem units_earlier {m : Module} {pre post : List ((_root_.String × List _root_.String × Expr) ⊕ Instance)}
    {i : Instance} (e : units m = pre ++ .inr i :: post) {y : _root_.String} (hy : y ∈ earlier m i) :
    ∃ q, q.1 = y ∧ (.inl q : (_root_.String × List _root_.String × Expr) ⊕ Instance) ∈ pre := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hq
  have hja : j < i.after := by
    rcases Nat.lt_or_ge j i.after with h | h
    · exact h
    · rw [List.getElem?_take, if_neg (by omega)] at hj; cases hj
  rw [List.getElem?_take, if_pos hja] at hj
  let blk : _root_.Nat → List ((_root_.String × List _root_.String × Expr) ⊕ Instance) := fun k =>
    (m.instances.filter (·.after == k)).map .inr ++ (m.defs[k]?.map .inl).toList
  have hu : units m = (List.range (m.defs.length + 1)).flatMap blk := rfl
  have hin : (.inr i : (_root_.String × List _root_.String × Expr) ⊕ Instance) ∈ units m := by rw [e]; simp
  have hle : i.after ≤ m.defs.length := by
    rw [hu, List.mem_flatMap] at hin
    obtain ⟨k, hk, hk'⟩ := hin
    simp only [blk, List.mem_append, List.mem_map, List.mem_filter, beq_iff_eq, Option.mem_toList, Option.map_eq_some_iff,
      reduceCtorEq, and_false, exists_false, or_false, Sum.inr.injEq] at hk'
    obtain ⟨i', ⟨_, h1⟩, rfl⟩ := hk'
    have := List.mem_range.1 hk; omega
  have hr : List.range (m.defs.length + 1) = List.range i.after ++
      (List.range (m.defs.length + 1 - i.after)).map (i.after + ·) := by
    rw [← List.range_add]; congr 1; omega
  rw [hu, hr, List.flatMap_append] at e
  have hP : (.inl q : (_root_.String × List _root_.String × Expr) ⊕ Instance) ∈ (List.range i.after).flatMap blk :=
    List.mem_flatMap.2 ⟨j, List.mem_range.2 hja, by simp [blk, hj]⟩
  have hnP : (.inr i : (_root_.String × List _root_.String × Expr) ⊕ Instance) ∉ (List.range i.after).flatMap blk := by
    intro h
    obtain ⟨k, hk, hk'⟩ := List.mem_flatMap.1 h
    simp only [blk, List.mem_append, List.mem_map, List.mem_filter, beq_iff_eq, Option.mem_toList, Option.map_eq_some_iff,
      reduceCtorEq, and_false, exists_false, or_false, Sum.inr.injEq] at hk'
    obtain ⟨i', ⟨_, h1⟩, rfl⟩ := hk'
    have := List.mem_range.1 hk; omega
  refine ⟨q, rfl, ?_⟩
  rcases List.append_eq_append_iff.1 e with ⟨a', h1, -⟩ | ⟨c', h1, h2⟩
  · rw [h1]; exact List.mem_append_left _ hP
  · cases c' with
    | nil => rw [List.append_nil] at h1; rw [← h1]; exact hP
    | cons x c' =>
      cases h2
      exact absurd (by rw [h1]; simp) hnP

/-- A module that extends only plain modules, with instances among its
definitions, each without parameters, of a plain module, as `InstOk`
takes it (`UnitOk`): the scope it means its expressions in, `modSem`'s,
gives each name but those `bad` holds of (the names the flattening gives
the substitutions) the meaning the definitions `ref` flattens it to give
it, in any order `D` that defines each name before it is used. -/
theorem flatten_agree {mods : List Module} {k : _root_.Nat} {m fm : Module} {κ : Scope U}
    (bad : _root_.String → Prop) (hfl : flattenParts mods m [] (k + 1) false = .ok fm)
    (hpe : ∀ x ∈ m.extends_, ∀ e, mods.find? (·.name == x) = some e → PlainL mods k e)
    (hse : partsOk? mods k m = true) (hbad : ∀ y ∈ (extFlat mods k m).map (·.1), y ∉ extVis mods k m → bad y)
    (hmc : ∀ q ∈ m.defs, "$capture" ∉ q.2.2.uses) (ha : ∀ i ∈ m.instances, i.after ≤ m.defs.length)
    (hu : ∀ pre u post, units m = pre ++ u :: post →
      M.UnitOk mods k bad m (M.scopeOf (κ ++ M.preludeScope) (extFlat mods k m ++ pre.flatMap (unitDefs mods k m))) u)
    (hnw : ((extFlat mods k m ++ (units m).flatMap (unitDefs mods k m)).map (·.1)).Nodup)
    (D : List (_root_.String × List _root_.String × Expr)) (hD : ∀ q, q ∈ D ↔ q ∈ fm.defs)
    (hnd : (D.map (·.1)).Nodup)
    (hlw : Later (extFlat mods k m ++ (units m).flatMap (unitDefs mods k m))) (hlf : Later D)
:
    ∀ y, ¬ bad y → ((M.definedSeq mods (k + 1) m (κ ++ M.preludeScope)).map (·.2) ++ (κ ++ M.preludeScope)).lookup y =
      (M.scopeOf (κ ++ M.preludeScope) D).lookup y := by
  have hp : ∀ q, q ∈ extFlat mods k m ++ (units m).flatMap (unitDefs mods k m) ↔ q ∈ D := by
    refine fun q => (?_ : _ ↔ _).trans (hD q).symm
    have hnu := (List.nodup_append.1 (List.map_append ▸ hnw)).2.1
    rw [flatten_parts hpe hmc hfl, List.mem_append, List.mem_append, mem_interleave (fun a ha => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha; dsimp only; split <;> omega), List.mem_flatMap]
    refine or_congr Iff.rfl ?_
    constructor
    · rintro ⟨u, hu', hq⟩
      rcases (mem_units ha u).1 hu' with ⟨q', hq', rfl⟩ | ⟨i, hi, rfl⟩
      · simp only [unitDefs, List.mem_singleton] at hq; subst hq; exact .inl hq'
      · exact .inr ⟨_, List.mem_map_of_mem hi, hq⟩
    · rintro (hq | ⟨a, ha', hq⟩)
      · exact ⟨.inl q, (mem_units ha _).2 (.inl ⟨q, hq, rfl⟩), by simp [unitDefs]⟩
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha'
        exact ⟨.inr i, (mem_units ha _).2 (.inr ⟨i, hi, rfl⟩), hq⟩
  intro y hy
  rw [defined_units, ← scopeOf_reorder hnw hnd hp hlw hlf y, scopeOf_append]
  have hne := (List.nodup_append.1 (List.map_append ▸ hnw)).1
  refine units_agree (B := κ ++ M.preludeScope) (units m) (M.extOf mods k m (κ ++ M.preludeScope)) _
    ((extFlat mods k m).map (·.1)) (fun z hz => (ext_lookupL hpe hse hne z (by
      by_cases h : z ∈ (extFlat mods k m).map (·.1)
      · exact .inl (Classical.byContradiction fun h' => hz (hbad z h h'))
      · exact .inr h)).symm)
    (fun pre u post h => by rw [← scopeOf_append]; exact hu pre u post h) (fun z hz => (ext_namesL hpe z hz).1)
    (fun pre i post e z hz => ?_) (fun pre i post e z hz => .inr (units_earlier e hz)) y hy
  rw [e] at hnw
  simp only [List.flatMap_append, List.flatMap_cons, List.map_append] at hnw
  have h1 := List.nodup_append.1 hnw
  have h2 := List.nodup_append.1 h1.2.1
  exact ⟨fun hE => h1.2.2 z hE z (List.mem_append_right _ (List.mem_append_left _ hz)) rfl,
    fun hP => h2.2.2 z hP z (List.mem_append_left _ hz) rfl⟩

/-- Of a module as `flatten_instances` takes it, whose units mention no
definition after them, the modules it extends and instantiates too. -/
theorem unitsFlat_units {mods : List Module} {k : _root_.Nat} {m : Module} {ρs : List ((_root_.String × List _root_.String × Expr) ⊕ Instance) → Scope U}
    {bad : _root_.String → Prop}
    (hpe : ∀ x ∈ m.extends_, ∀ e, mods.find? (·.name == x) = some e → PlainL mods k e)
    (hu : ∀ pre u post, units m = pre ++ u :: post → M.UnitOk mods k bad m (ρs pre) u)
    (hlw : Later (extFlat mods k m ++ (units m).flatMap (unitDefs mods k m)))
    (hfw : ∀ pre u post, units m = pre ++ u :: post → ∀ y ∈ post.flatMap unitNames, ¬ unitMentions mods k y u) :
    UnitsFlat mods (k + 1) m := by
  refine ⟨hfw, fun q hq hps => ?_, fun x hx e hf => unitsFlat_plainL (hpe x hx e hf),
    fun i hi N hN => ?_⟩
  · obtain ⟨pre, post, e⟩ := List.mem_iff_append.1 hq
    rw [e, List.flatMap_append, List.flatMap_cons] at hlw
    exact (hlw (extFlat mods k m ++ pre.flatMap (unitDefs mods k m)) q (post.flatMap (unitDefs mods k m))
      (by simp [unitDefs, List.append_assoc])).2 hps
  · obtain ⟨pre, post, e⟩ := List.mem_iff_append.1 hi
    rcases hu pre _ post e with h | ⟨N', fN, hN', hfN, hok, -⟩
    · rw [hN] at h; cases h
    · rw [hN] at hN'; cases hN'
      exact (instOk_or (M := M) hfN hok).1

/-- A module that extends only plain modules, with instances among its
definitions, each without parameters, of a plain module, as `InstOk`
takes it (`UnitOk`): its meaning, `modSem`'s, is `sem`'s of the
definitions `ref` flattens it to, in any order `D` that defines each
name before it is used. `bad` holds of the names the flattening gives
the substitutions, which nothing else mentions. -/
theorem flatten_instances {mods : List Module} {k : _root_.Nat} {m fm : Module} {κ : Scope U} {chk : Bool}
    (bad : _root_.String → Prop) (hfl : flattenParts mods m [] (k + 1) chk = .ok fm)
    (hpe : ∀ x ∈ m.extends_, ∀ e, mods.find? (·.name == x) = some e → PlainL mods k e)
    (hse : partsOk? mods k m = true) (hbad : ∀ y ∈ (extFlat mods k m).map (·.1), y ∉ extVis mods k m → bad y)
    (hmc : ∀ q ∈ m.defs, "$capture" ∉ q.2.2.uses) (ha : ∀ i ∈ m.instances, i.after ≤ m.defs.length)
    (hu : ∀ pre u post, units m = pre ++ u :: post →
      M.UnitOk mods k bad m (M.scopeOf (κ ++ M.preludeScope) (extFlat mods k m ++ pre.flatMap (unitDefs mods k m))) u)
    (hnw : ((extFlat mods k m ++ (units m).flatMap (unitDefs mods k m)).map (·.1)).Nodup)
    (D : List (_root_.String × List _root_.String × Expr)) (hD : ∀ q, q ∈ D ↔ q ∈ fm.defs)
    (hnd : (D.map (·.1)).Nodup)
    (hlw : Later (extFlat mods k m ++ (units m).flatMap (unitDefs mods k m))) (hlf : Later D)
    (hfw : ∀ pre u post, units m = pre ++ u :: post → ∀ y ∈ post.flatMap unitNames, ¬ unitMentions mods k y u)
    (e : Expr) (he : ∀ y, Mentions y e → ¬ bad y) :
    M.modSem mods (k + 1) m κ e = M.sem κ D e := by
  unfold modSem sem
  rw [M.defined_seq (unitsFlat_units hpe hu hlw hfw), scopeRec_flat hlf, List.append_assoc]
  exact den_agree e fun y hy => flatten_agree bad (flattenParts_unchecked' hfl) hpe hse hbad hmc ha hu hnw D hD hnd hlw hlf y (he y hy)

end Manyanlib.Ref.Spec.Model
