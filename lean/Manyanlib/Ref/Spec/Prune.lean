import Manyanlib.Ref.Spec.Diamond
import Manyanlib.Ref.Spec.OpSubst

/-! # A module without the `LOCAL INSTANCE`s its definitions do not use

`SequenceTheorems` has theorems only, and `LOCAL INSTANCE`s their proofs
use: it exports none of what they define, and no statement of its own names
it. `prune ds` drops the instances of the modules `ds` names, and a module
extending one is then plain, so that one reaching a module twice is read as
`modSem_once` reads it. `modSem_prune`: it means the same, where `prunes?`
holds. -/

namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref
variable {U : Type _} {M : Model U}

/-- `m` without its instances, where `ds` names it. -/
def prune (ds : List _root_.String) (m : Module) : Module :=
  if ds.contains m.name then { m with instances := [] } else m

/-- The names a plain module's flattening defines. -/
def plainNames (mods : List Module) (n : _root_.Nat) (m : Module) : List _root_.String :=
  (flatPlain mods n m).map (·.1)

/-- Whether the instances of `m`, nesting `n + 1` deep, may be left out: each
`LOCAL`, unnamed, of a plain module none of whose names a definition of `m`
mentions; and no definition of `m` mentions itself or one after it. Not of a
built-in module, whose names SANY's checks then miss. -/
def droppable? (mods : List Module) (n : _root_.Nat) (m : Module) : Bool :=
  m.instances.all (fun i => i.isLocal && i.name.isEmpty && match mods.find? (·.name == i.module) with
    | none => false
    | some N => plain? mods n N && noEnabled? N &&
        once? mods ((flatPlain mods n N).foldl (fun D q => if D.any (·.1 == q.1) then D else D ++ [q]) []) n N &&
        (plainNames mods n N).all fun y => m.defs.all fun q => !mentions? y q.2.2) &&
  noEnabled? m && m.defs.all (fun q => !mentions? q.1 q.2.2) && unitsLater? mods n (units m) &&
  unitsLater? mods n (m.defs.map .inl)

/-- `droppable?` of each module `ds` names that `m` reaches, `m` nesting `n` deep. -/
def prunes? (mods : List Module) (ds : List _root_.String) : _root_.Nat → Module → Bool
  | 0, _ => true
  | n + 1, m =>
    m.extends_.all (fun x => match mods.find? (·.name == x) with
      | some e => prunes? mods ds n e
      | none => true) &&
    m.instances.all (fun i => match mods.find? (·.name == i.module) with
      | some N => prunes? mods ds n N
      | none => true) &&
    (!ds.contains m.name || droppable? mods n m)

theorem prune_name (ds : List _root_.String) (m : Module) : (prune ds m).name = m.name := by
  unfold prune; split <;> rfl
theorem prune_extends (ds : List _root_.String) (m : Module) : (prune ds m).extends_ = m.extends_ := by
  unfold prune; split <;> rfl
theorem prune_consts (ds : List _root_.String) (m : Module) : (prune ds m).consts = m.consts := by
  unfold prune; split <;> rfl
theorem prune_vars (ds : List _root_.String) (m : Module) : (prune ds m).vars = m.vars := by
  unfold prune; split <;> rfl
theorem prune_arities (ds : List _root_.String) (m : Module) : (prune ds m).arities = m.arities := by
  unfold prune; split <;> rfl

theorem declaredVars_prune (ds : List _root_.String) (mods : List Module) : ∀ n m,
    declaredVars (mods.map (prune ds)) n m = declaredVars mods n m
  | 0, _ => rfl
  | n + 1, m => by
    have e : ∀ N, declaredVars mods n (prune ds N) = declaredVars mods n N := fun N => by
      cases n with
      | zero => rfl
      | succ n => simp only [declaredVars, prune_extends, show (prune ds N).vars = N.vars by unfold prune; split <;> rfl]
    simp only [declaredVars]
    congr 2
    funext x
    rw [List.find?_map]
    have : ((fun x_1 : Module => x_1.name == x) ∘ prune ds) = fun x_1 => x_1.name == x := by
      funext N; simp [Function.comp, prune_name]
    rw [this]
    cases mods.find? (·.name == x) with
    | none => rfl
    | some N => simp only [Option.map_some]; rw [declaredVars_prune ds mods n, e]

theorem find?_prune (ds : List _root_.String) (mods : List Module) (x : _root_.String) :
    (mods.map (prune ds)).find? (·.name == x) = (mods.find? (·.name == x)).map (prune ds) := by
  rw [List.find?_map]
  congr 2
  funext m
  simp [Function.comp, prune_name]

theorem declared_self (ds : List _root_.String) (mods : List Module) : ∀ (n : _root_.Nat) (e : Module),
    declared mods n (prune ds e) = declared mods n e
  | 0, _ => rfl
  | _ + 1, e => by simp only [declared, prune_extends, prune_consts, prune_vars]

theorem declared_prune (ds : List _root_.String) (mods : List Module) : ∀ (n : _root_.Nat) (m : Module),
    declared (mods.map (prune ds)) n m = declared mods n m
  | 0, _ => rfl
  | n + 1, m => by
    simp only [declared]
    congr 3
    funext x
    rw [find?_prune]
    cases mods.find? (·.name == x) with
    | none => rfl
    | some e => simp only [Option.map_some]; rw [declared_prune ds mods n, declared_self]

theorem declaredArity_self (ds : List _root_.String) (mods : List Module) (c : _root_.String) :
    ∀ (n : _root_.Nat) (e : Module), declaredArity mods n (prune ds e) c = declaredArity mods n e c
  | 0, _ => rfl
  | _ + 1, e => by simp only [declaredArity, prune_extends, prune_arities]

theorem declaredArity_prune (ds : List _root_.String) (mods : List Module) (c : _root_.String) :
    ∀ (n : _root_.Nat) (m : Module), declaredArity (mods.map (prune ds)) n m c = declaredArity mods n m c
  | 0, _ => rfl
  | n + 1, m => by
    simp only [declaredArity]
    congr 1
    funext k x
    rw [find?_prune]
    cases mods.find? (·.name == x) with
    | none => rfl
    | some e => simp only [Option.map_some]; rw [declaredArity_prune ds mods c n, declaredArity_self]

omit M in
theorem units_defs (m : Module) : (units m).filter Sum.isLeft = m.defs.map .inl := by
  rw [← units_plain (m := { m with instances := [] }) rfl]
  unfold units
  rw [List.filter_flatMap]
  congr 1
  funext k
  rw [List.filter_append]
  have h1 : ((m.instances.filter (·.after == k)).map
      (Sum.inr (α := _root_.String × List _root_.String × Expr))).filter Sum.isLeft = [] := by
    rw [List.filter_eq_nil_iff]
    intro u hu
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hu
    simp
  have h2 : ((m.defs[k]?.map (Sum.inl (β := Instance))).toList).filter Sum.isLeft
      = (m.defs[k]?.map .inl).toList := by
    cases m.defs[k]? <;> rfl
  rw [h1, h2]
  rfl

/-- What a plain module's units define, its flattening names. -/
theorem defined_names {mods : List Module} {n : _root_.Nat} {N : Module}
    {D : List (_root_.String × List _root_.String × Expr)} (hp : plain? mods n N = true)
    (ho : once? mods D n N = true) (σ : Scope U) :
    ∀ p ∈ M.defined mods n N σ, p.2.1 ∈ plainNames mods n N := by
  intro p hp'
  rw [M.defined_seq (unitsFlat_once (plain?_sound hp) ho)] at hp'
  exact ((defined_plain (M := M) (σ := σ) (plain?_sound hp)).2 _).1 (List.mem_map_of_mem hp')

theorem runStep_congr {τ : Type _} (d : τ → List _root_.String) (ment : _root_.String → τ → Prop)
    (E E' : List _root_.String → Scope U → τ → List (Bool × _root_.String × Meaning U))
    {seen : List _root_.String} {base : Scope U} {out : List (Bool × _root_.String × Meaning U)} (g : List τ)
    (h : ∀ u ∈ g, ∀ s ρ, E s ρ u = E' s ρ u) :
    M.runStep d ment E seen base out g = M.runStep d ment E' seen base out g := by
  have mean : ∀ ρr : Scope U, g.foldl (fun acc u =>
        E (acc.map (·.2.1) ++ out.map (·.2.1) ++ seen) (ρr ++ acc.map (·.2) ++ out.map (·.2) ++ base) u ++ acc) []
      = g.foldl (fun acc u =>
        E' (acc.map (·.2.1) ++ out.map (·.2.1) ++ seen) (ρr ++ acc.map (·.2) ++ out.map (·.2) ++ base) u ++ acc) [] :=
    fun ρr => foldl_congr_mem _ _ fun u hu acc => by rw [h u hu]
  unfold runStep
  simp only [mean]

/-- Folding a module's units, and its definitions alone: what is exported,
and what each name outside `S` means, is the same. -/
theorem fold_prune {τ : Type _} (S : List _root_.String) (keep : τ → Bool)
    (F F' : List (Bool × _root_.String × Meaning U) → τ → List (Bool × _root_.String × Meaning U))
    (l : List τ)
    (hkeep : ∀ u ∈ l, keep u = true → ∀ out out', (∀ y, y ∉ S → (out'.map (·.2)).lookup y = (out.map (·.2)).lookup y) →
      ∃ e, F out u = e ++ out ∧ F' out' u = e ++ out')
    (hdrop : ∀ u ∈ l, keep u = false → ∀ out, ∃ e, F out u = e ++ out ∧ ∀ p ∈ e, p.1 = false ∧ p.2.1 ∈ S) :
    ((l.filter keep).foldl F' []).filter (·.1) = (l.foldl F []).filter (·.1) := by
  suffices ∀ out out', out'.filter (·.1) = out.filter (·.1) →
      (∀ y, y ∉ S → (out'.map (·.2)).lookup y = (out.map (·.2)).lookup y) →
      ((l.filter keep).foldl F' out').filter (·.1) = (l.foldl F out).filter (·.1) from
    this [] [] rfl (fun _ _ => rfl)
  induction l with
  | nil => intro out out' h _; exact h
  | cons u l ih =>
    intro out out' hf ha
    have ih := ih (fun v hv => hkeep v (List.mem_cons_of_mem _ hv)) (fun v hv => hdrop v (List.mem_cons_of_mem _ hv))
    cases hk : keep u with
    | true =>
      obtain ⟨e, h1, h2⟩ := hkeep u (List.mem_cons_self ..) hk out out' ha
      rw [List.filter_cons_of_pos hk, List.foldl_cons, List.foldl_cons, h1, h2]
      refine ih _ _ (by rw [List.filter_append, List.filter_append, hf]) fun y hy => ?_
      rw [List.map_append, List.map_append, List.lookup_append, List.lookup_append, ha y hy]
    | false =>
      obtain ⟨e, h1, h2⟩ := hdrop u (List.mem_cons_self ..) hk out
      rw [List.filter_cons_of_neg (by simp [hk]), List.foldl_cons, h1]
      refine ih _ _ ?_ fun y hy => ?_
      · have none : e.filter (·.1) = [] := List.filter_eq_nil_iff.2 fun p hp => by simp [(h2 p hp).1]
        rw [List.filter_append, none, List.nil_append, hf]
      · have : (e.map (·.2)).lookup y = none := by
          refine lookup_of_not_mem fun h => hy ?_
          rw [List.map_map] at h
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
          exact (h2 p hp).2
        rw [List.map_append, List.lookup_append, this, ha y hy, Option.none_or]

/-- Each module of `mods` pruned: one `ds` does not name means what it did,
and one it names exports what it did. -/
theorem defined_prune (ds : List _root_.String) (mods : List Module) :
    ∀ (n : _root_.Nat) (m : Module), prunes? mods ds n m = true → ∀ σ : Scope U,
      (ds.contains m.name = false → M.defined (mods.map (prune ds)) n m σ = M.defined mods n m σ) ∧
      (M.defined (mods.map (prune ds)) n (prune ds m) σ).filter (·.1) = (M.defined mods n m σ).filter (·.1)
  | 0, _, _, _ => by simp [defined]
  | n + 1, m, h, σ => by
    simp only [prunes?, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨he, hi⟩, hd⟩ := h
    have ext : ∀ m' : Module, m'.extends_ = m.extends_ →
        extWith (mods.map (prune ds)) (fun e => M.defined (mods.map (prune ds)) n e σ) m'
          = extWith mods (fun e => M.defined mods n e σ) m := by
      intro m' h'
      unfold extWith
      rw [h']
      refine foldl_congr_mem _ _ fun x hx ρ => ?_
      rw [find?_prune]
      cases hf : mods.find? (·.name == x) with
      | none => rfl
      | some e =>
        have := he x hx
        rw [hf] at this
        simp only [Option.map_some]
        rw [(defined_prune ds mods n e this σ).2]
    have inner : ∀ i ∈ m.instances, ∀ N, mods.find? (·.name == i.module) = some N → ∀ τ : Scope U,
        (M.defined (mods.map (prune ds)) n (twinMod (mods.map (prune ds)) n (prune ds N)) τ).filter (·.1)
          = (M.defined mods n (twinMod mods n N) τ).filter (·.1) := by
      intro i hm N hf τ
      have hp := hi i hm
      rw [hf] at hp
      have tw : ∀ K : Module, twinMod (mods.map (prune ds)) n K = twinMod mods n K := fun K => by
        unfold twinMod; rw [declaredVars_prune]
      cases n with
      | zero => rfl
      | succ k => ?_
      cases hc : ds.contains N.name with
      | false =>
        have e : prune ds N = N := by unfold prune; rw [hc]; rfl
        have name : (twinMod mods (k + 1) N).name = N.name := (twinOf_fields (declaredVars mods (k + 1) N) N).1
        have pr : prunes? mods ds (k + 1) (twinMod mods (k + 1) N) = true := by
          have f := twinOf_fields (declaredVars mods (k + 1) N) N
          simp only [prunes?, twinMod, f.1, f.2.1, f.2.2.2.2.2.1, hc, Bool.not_false, Bool.true_or,
            Bool.and_true] at hp ⊢
          exact hp
        rw [e, tw, (defined_prune ds mods (k + 1) _ pr τ).1 (by rw [name]; exact hc)]
      | true =>
        have hne : noEnabled? N = true := by
          simp only [prunes?, Bool.and_eq_true, hc, Bool.not_true, Bool.false_or, droppable?] at hp
          exact hp.2.1.1.1.2
        have hne' : noEnabled? (prune ds N) = true := by unfold prune; split <;> exact hne
        rw [noEnabled?_twin hne', noEnabled?_twin hne]
        exact (defined_prune ds mods (k + 1) N hp τ).2
    have same : ds.contains m.name = false →
        M.defined (mods.map (prune ds)) (n + 1) m σ = M.defined mods (n + 1) m σ := by
      intro _
      have ment : unitMentions (mods.map (prune ds)) n = unitMentions mods n := by
        funext y u
        cases u with
        | inl q => rfl
        | inr i =>
          simp only [unitMentions, find?_prune]
          cases mods.find? (·.name == i.module) with
          | none => rfl
          | some N => simp only [Option.map_some, declared_prune, declared_self]
      simp only [defined, ext m rfl, ment]
      congr 1
      unfold runFold
      refine foldl_congr_mem _ _ fun g hg out => ?_
      have sub : ∀ u ∈ g, u ∈ units m := fun u hu => by
        rw [← runsBy_flatten unitNames (unitMentions mods n) (units m)]; exact List.mem_flatten.2 ⟨g, hg, hu⟩
      refine M.runStep_congr _ _ _ _ g fun u hu s ρ => ?_
      cases u with
      | inl q => rfl
      | inr i =>
        simp only [find?_prune]
        cases hf : mods.find? (·.name == i.module) with
        | none => rfl
        | some N =>
          simp only [Option.map_some, declared_prune, declared_self, declaredArity_prune, declaredArity_self,
            inner i (units_inr (sub _ hu)) N hf]
    refine ⟨same, ?_⟩
    cases hc : ds.contains m.name with
    | false =>
      have e : prune ds m = m := by unfold prune; rw [hc]; rfl
      rw [e, same hc]
    | true =>
      have e : prune ds m = { m with instances := [] } := by unfold prune; rw [ite_eq_left hc]
      rw [hc] at hd
      simp only [Bool.not_true, Bool.false_or, droppable?, Bool.and_eq_true, List.all_eq_true] at hd
      obtain ⟨⟨⟨⟨hinst, -⟩, hself⟩, hlater⟩, hlater'⟩ := hd
      have hu : units (prune ds m) = (units m).filter Sum.isLeft := by
        rw [units_defs, e, units_plain (m := { m with instances := [] }) rfl]
      simp only [defined, ext (prune ds m) (prune_extends ds m)]
      have hloc : (prune ds m).locals = m.locals := by rw [e]
      rw [List.filter_append, List.filter_append]
      congr 1
      generalize extWith mods (fun e => M.defined mods n e σ) m = E
      have later : ∀ pre u post, units (prune ds m) = pre ++ u :: post → ∀ y ∈ post.flatMap unitNames,
          ¬ unitMentions (mods.map (prune ds)) n y u := by
        intro pre u post h y hy
        have h' : m.defs.map Sum.inl = pre ++ u :: post := by
          rw [← h, hu, units_defs]
        have := unitsLater?_sound hlater' pre u post h' y hy
        have hu' : u ∈ m.defs.map (Sum.inl (β := Instance)) := by rw [h']; simp
        obtain ⟨q, _, rfl⟩ := List.mem_map.1 hu'
        exact this
      rw [M.runFold_seq later, M.runFold_seq (unitsLater?_sound hlater), hu]
      refine fold_prune (m.instances.flatMap fun i => match mods.find? (·.name == i.module) with
        | some N => plainNames mods n N | none => []) Sum.isLeft _ _ (units m) (fun u hu hk out out' ha => ?_)
        (fun u hu hk out => ?_)
      · cases u with
        | inr i => cases hk
        | inl q =>
          obtain ⟨x, ps, d⟩ := q
          have hq : (x, ps, d) ∈ m.defs := units_inl hu
          have nself : ¬ Mentions x d := fun h => by
            have := hself _ hq
            simp [mentions?_complete h] at this
          have one : ∀ (md : List Module) (f : _root_.String → (_root_.String × List _root_.String × Expr) ⊕ Instance → Prop),
              f = unitMentions md n →
              ¬ ∃ u ∈ [(Sum.inl (x, ps, d) : (_root_.String × List _root_.String × Expr) ⊕ Instance)],
                ∃ y ∈ List.flatMap unitNames [Sum.inl (x, ps, d)], f y u := by
            rintro md f rfl ⟨u, hu, y, hy, hm⟩
            simp only [List.mem_singleton] at hu
            subst hu
            simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, unitNames, List.mem_singleton] at hy
            subst hy
            exact nself hm.1
          have agree : Agree (out.map (·.2) ++ (E ++ σ)) (out'.map (·.2) ++ (E ++ σ)) d := by
            intro y hy
            have : y ∉ m.instances.flatMap (fun i => match mods.find? (·.name == i.module) with
                | some N => plainNames mods n N | none => []) := by
              intro h
              obtain ⟨i, hi', h⟩ := List.mem_flatMap.1 h
              have := (hinst i hi')
              cases hf : mods.find? (·.name == i.module) with
              | none => rw [hf] at h; cases h
              | some N =>
                rw [hf] at h this
                simp only [Bool.and_eq_true, List.all_eq_true] at this
                have := this.2.2 y h _ hq
                simp [mentions?_complete hy] at this
            simp only [List.lookup_append, ha y this]
          refine ⟨[(!m.locals.contains x, x, M.plainMeaning (out.map (·.2) ++ (E ++ σ)) ps d)], ?_, ?_⟩
          · unfold runStep
            simp only [List.foldl_cons, List.foldl_nil, List.map_nil, List.append_nil, List.nil_append]
            rw [ite_eq_right (one mods _ rfl)]
          · unfold runStep
            simp only [List.foldl_cons, List.foldl_nil, List.map_nil, List.append_nil, List.nil_append]
            rw [ite_eq_right (one (mods.map (prune ds)) _ rfl), hloc, M.plainMeaning_congr agree]
      · cases u with
        | inl q => cases hk
        | inr i =>
          have hmi := units_inr hu
          have ni : ¬ ∃ u ∈ [(Sum.inr i : (_root_.String × List _root_.String × Expr) ⊕ Instance)],
              ∃ y ∈ List.flatMap unitNames [(Sum.inr i : (_root_.String × List _root_.String × Expr) ⊕ Instance)],
                unitMentions mods n y u := by
            simp [unitNames]
          unfold runStep
          simp only [List.foldl_cons, List.foldl_nil, List.map_nil, List.append_nil, List.nil_append]
          rw [ite_eq_right ni]
          refine ⟨_, rfl, fun p hp => ?_⟩
          have hdi := hinst i hmi
          cases hf : mods.find? (·.name == i.module) with
          | none => rw [hf] at hp; cases hp
          | some N =>
            rw [hf] at hp hdi
            simp only [Bool.and_eq_true] at hdi
            obtain ⟨⟨hloc', hname⟩, ⟨⟨hpl, htw⟩, ho⟩, _⟩ := hdi
            dsimp only at hp
            rw [noEnabled?_twin htw] at hp
            obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
            refine ⟨by simp [hloc'], List.mem_flatMap.2 ⟨i, hmi, ?_⟩⟩
            rw [hf]
            have hx' := List.mem_reverse.1 (List.mem_filter.1 hx).1
            rw [List.mem_eraseDups] at hx'
            obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx'
            simp only [hname, ite_true, String.empty_append]
            exact defined_names hpl ho _ q (List.mem_filter.1 hq).1

/-- A module means the same where the modules it may use drop the `LOCAL
INSTANCE`s `prunes?` allows. -/
theorem modSem_prune (ds : List _root_.String) (mods : List Module) (n : _root_.Nat) (m : Module)
    (h : prunes? mods ds n m = true) (hm : ds.contains m.name = false) (κ : Scope U) (e : Expr) :
    M.modSem (mods.map (prune ds)) n m κ e = M.modSem mods n m κ e := by
  unfold modSem
  rw [(M.defined_prune ds mods n m h _).1 hm]

end Manyanlib.Ref.Spec.Model
