import Manyanlib.Ref.Spec.FlatCheck
import Manyanlib.Ref.Spec.Sequential

/-! # Instances no one can see

A module whose instances are all `LOCAL` and give it nothing it mentions,
as TLAPS's `SequenceTheorems` with its lemmas, exports what it would export
without them. `unghost` drops them, so that the module is plain, and
`modSem_unghost` gives that a module extending it means the same. -/

namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref
variable {U : Type _} {M : Model U}

/-- Whether no definition mentions itself or one after it. -/
def straight? (defs : List (_root_.String × List _root_.String × Expr)) : Bool :=
  laterUses? defs && defs.all fun q => !mentions? q.1 q.2.2

/-- The names the modules `e` instances define. -/
def hiddenNames (mods : List Module) (e : Module) : List _root_.String :=
  e.instances.flatMap fun i => match mods.find? (·.name == i.module) with
    | some N => N.defs.map (·.1)
    | none => []

/-- Whether an instance comes first, is `LOCAL` and unnamed, and is of a
module of `mods` (not a built-in one, whose names the static checks need) that
only defines, each definition from those before it. -/
def quiet? (mods : List Module) (i : Instance) : Bool :=
  i.isLocal && i.after == 0 && i.name.isEmpty && match mods.find? (·.name == i.module) with
    | some N => N.consts.isEmpty && N.vars.isEmpty && N.instances.isEmpty &&
        N.extends_.all (fun x => (mods.find? (·.name == x)).isNone) && straight? N.defs && noEnabled? N
    | none => false

/-- Whether `e` has instances and nothing of them can be seen: they are
`quiet?`, and no definition of `e` mentions what they define. -/
def ghost (mods : List Module) (e : Module) : Bool :=
  !e.instances.isEmpty && noEnabled? e && e.instances.all (quiet? mods) && straight? e.defs &&
    (hiddenNames mods e).all fun h => e.defs.all fun q => !mentions? h q.2.2

/-- `e` without the instances no one can see. -/
def unghost (mods : List Module) (e : Module) : Module := bif ghost mods e then { e with instances := [] } else e
theorem unghost_name (K : List Module) (e : Module) : (unghost K e).name = e.name := by unfold unghost; cases ghost K e <;> rfl
theorem unghost_extends (K : List Module) (e : Module) : (unghost K e).extends_ = e.extends_ := by unfold unghost; cases ghost K e <;> rfl
theorem unghost_consts (K : List Module) (e : Module) : (unghost K e).consts = e.consts := by unfold unghost; cases ghost K e <;> rfl
theorem unghost_vars (K : List Module) (e : Module) : (unghost K e).vars = e.vars := by unfold unghost; cases ghost K e <;> rfl
theorem unghost_arities (K : List Module) (e : Module) : (unghost K e).arities = e.arities := by unfold unghost; cases ghost K e <;> rfl

theorem declaredVars_unghost (K mods : List Module) : ∀ n m,
    declaredVars (mods.map (unghost K)) n m = declaredVars mods n m
  | 0, _ => rfl
  | n + 1, m => by
    have e : ∀ N, declaredVars mods n (unghost K N) = declaredVars mods n N := fun N => by
      cases n with
      | zero => rfl
      | succ n => simp only [declaredVars, unghost_extends, unghost_vars]
    simp only [declaredVars]
    congr 2
    funext x
    rw [List.find?_map]
    have : ((fun x_1 : Module => x_1.name == x) ∘ unghost K) = fun x_1 => x_1.name == x := by
      funext N; simp [Function.comp, unghost_name]
    rw [this]
    cases mods.find? (·.name == x) with
    | none => rfl
    | some N => simp only [Option.map_some]; rw [declaredVars_unghost K mods n, e]

theorem find_unghost (K mods : List Module) (x : _root_.String) :
    (mods.map (unghost K)).find? (·.name == x) = (mods.find? (·.name == x)).map (unghost K) := by
  rw [List.find?_map]
  congr 2
  funext e
  simp [unghost_name]

theorem declared_unghost (K mods : List Module) : ∀ n m,
    declared (mods.map (unghost K)) n (unghost K m) = declared mods n m
  | 0, _ => rfl
  | n + 1, m => by
    simp only [declared, unghost_extends, unghost_consts, unghost_vars]
    congr 3
    funext x
    rw [find_unghost]
    cases mods.find? (·.name == x) <;> simp [declared_unghost K mods n]

theorem declaredArity_unghost (K mods : List Module) (c : _root_.String) : ∀ n m,
    declaredArity (mods.map (unghost K)) n (unghost K m) c = declaredArity mods n m c
  | 0, _ => rfl
  | n + 1, m => by
    simp only [declaredArity, unghost_extends, unghost_arities]
    congr 1
    funext k x
    rw [find_unghost]
    cases mods.find? (·.name == x) <;> simp [declaredArity_unghost K mods c n]

theorem unitMentions_unghost (K mods : List Module) (n : _root_.Nat) :
    unitMentions (mods.map (unghost K)) n = unitMentions mods n := by
  funext y u
  cases u with
  | inl q => rfl
  | inr i =>
    simp only [unitMentions, find_unghost]
    cases mods.find? (·.name == i.module) <;> simp [declared_unghost]

theorem units_first {m : Module} (h : ∀ i ∈ m.instances, i.after = 0) :
    units m = m.instances.map .inr ++ m.defs.map .inl := by
  have none : ∀ k, m.instances.filter (·.after == k + 1) = [] := fun k =>
    List.filter_eq_nil_iff.2 fun i hi => by simp [h i hi]
  have all : m.instances.filter (·.after == 0) = m.instances :=
    List.filter_eq_self.2 fun i hi => by simp [h i hi]
  unfold units
  rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, all]
  simp only [none, List.map_nil, List.nil_append]
  cases e : m.defs with
  | nil => simp
  | cons q defs =>
    rw [List.append_assoc]
    congr 1
    simp only [List.length_cons, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.map_some, Option.toList_some,
      List.map_cons, List.singleton_append]
    rw [range_flatMap, List.take_of_length_le (by simp)]

theorem straight?_later {defs : List (_root_.String × List _root_.String × Expr)} (h : straight? defs = true) :
    Later defs ∧ ∀ q ∈ defs, ¬ Mentions q.1 q.2.2 := by
  simp only [straight?, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
  refine ⟨laterUses?_sound h.1, fun q hq hm => ?_⟩
  have := h.2 q hq
  rw [mentions?_complete hm] at this
  cases this

theorem runStep_one {τ : Type _} {d : τ → List _root_.String} {ment : _root_.String → τ → Prop}
    {E : List _root_.String → Scope U → τ → List (Bool × _root_.String × Meaning U)} {s0 : List _root_.String}
    {base : Scope U} {out : List (Bool × _root_.String × Meaning U)} {u : τ}
    (h : ∀ y ∈ d u, ¬ ment y u) :
    M.runStep d ment E s0 base out [u] = E (out.map (·.2.1) ++ s0) (out.map (·.2) ++ base) u ++ out := by
  unfold runStep
  simp only [List.foldl_cons, List.foldl_nil, List.map_nil, List.append_nil, List.nil_append]
  rw [if_neg (fun ⟨v, hv, y, hy, hm⟩ => by
    cases List.mem_singleton.1 hv
    exact h y (by simpa using hy) hm)]

theorem agree_skip {A H B : Scope U} {d : Expr} (h : ∀ x ∈ H.map (·.1), ¬ Mentions x d) :
    Agree (A ++ (H ++ B)) (A ++ B) d := by
  induction A with
  | nil =>
    intro x hx
    have : H.lookup x = none := List.lookup_eq_none_iff.2 fun p hp => by
      have : x ≠ p.1 := fun e => h p.1 (List.mem_map_of_mem hp) (e ▸ hx)
      simpa using this
    rw [List.nil_append, List.nil_append, List.lookup_append, this, Option.none_or]
  | cons a A ih => exact ih.cons a.1 a.2

theorem plainMeaning_skip {A H B : Scope U} {ps : List _root_.String} {d : Expr}
    (h : ∀ x ∈ H.map (·.1), ¬ Mentions x d) :
    M.plainMeaning (A ++ (H ++ B)) ps d = M.plainMeaning (A ++ B) ps d := by
  unfold plainMeaning
  split
  · rw [M.den_agree d (agree_skip h)]
  · congr 1
    funext as
    have a := Agree.append (agree_skip (A := A) (B := B) h) (M.bindParams ps as)
    exact M.den_agree d a

omit M in
theorem flat_units {mods : List Module} {n : _root_.Nat} :
    ∀ (ins : List Instance), (∀ i ∈ ins, ∀ y, ¬ unitMentions mods n y (.inr i)) →
    ∀ (defs : List (_root_.String × List _root_.String × Expr)), Later defs → (∀ q ∈ defs, ¬ Mentions q.1 q.2.2) →
    ∀ pre u post, ins.map .inr ++ defs.map .inl = pre ++ u :: post →
      ∀ y ∈ post.flatMap unitNames, ¬ unitMentions mods n y u
  | i :: ins, hi, defs, hl, hs, pre, u, post, e => by
    cases pre with
    | nil => cases e; exact fun y _ => hi i (.head _) y
    | cons a pre =>
      injection e with _ e
      exact flat_units ins (fun j hj => hi j (.tail _ hj)) defs hl hs pre u post e
  | [], _, [], _, _, pre, u, post, e => by cases pre <;> cases e
  | [], hi, q :: defs, hl, hs, pre, u, post, e => by
    cases pre with
    | nil =>
      cases e
      intro y hy hm
      have hy' : y ∈ defs.map (·.1) := by
        obtain ⟨v, hv, hy⟩ := List.mem_flatMap.1 hy
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv
        rw [show y = p.1 from List.mem_singleton.1 hy]
        exact List.mem_map_of_mem hp
      exact (hl [] q defs rfl).1 y hy' hm
    | cons a pre =>
      injection e with _ e
      exact flat_units [] hi defs (Later.right (P := [q]) hl) (fun p hp => hs p (.tail _ hp)) pre u post e

/-- A module that only defines, from what came before, gives no name but its
definitions'. -/
theorem quiet_defined_names {mods : List Module} {N : Module} (hi : N.instances = [])
    (he : ∀ x ∈ N.extends_, mods.find? (·.name == x) = none) (hs : straight? N.defs = true) (σ : Scope U) :
    ∀ n, ∀ e ∈ M.defined mods n N σ, e.2.1 ∈ N.defs.map (·.1)
  | 0, e, h => by cases h
  | n + 1, e, h => by
    have ext : extWith mods (fun e => M.defined mods n e σ) N = [] := by
      unfold extWith
      have : ∀ (l : List _root_.String), (∀ x ∈ l, mods.find? (·.name == x) = none) → ∀ ρ : Scope U,
          l.foldl (fun ρ x => match mods.find? (·.name == x) with
            | some e => ρ ++ ((M.defined mods n e σ).filter (·.1)).map (·.2)
            | none => ρ) ρ = ρ := by
        intro l
        induction l with
        | nil => exact fun _ _ => rfl
        | cons x l ih =>
          intro h ρ
          rw [List.foldl_cons, h x (.head _)]
          exact ih (fun y hy => h y (.tail _ hy)) ρ
      exact this _ he []
    have ⟨hl, hself⟩ := straight?_later hs
    have flat := flat_units (mods := mods) (n := n) [] (by simp) N.defs hl hself
    rw [List.map_nil, List.nil_append] at flat
    simp only [defined, ext, units_plain hi, List.map_nil, List.append_nil] at h
    rw [M.runFold_seq flat] at h
    have inv : ∀ (l : List (_root_.String × List _root_.String × Expr)), (∀ q ∈ l, q ∈ N.defs) →
        ∀ out : List (Bool × _root_.String × Meaning U), (∀ e ∈ out, e.2.1 ∈ N.defs.map (·.1)) →
        ∀ E : List _root_.String → Scope U → ((_root_.String × List _root_.String × Expr) ⊕ Instance) →
          List (Bool × _root_.String × Meaning U),
        (∀ seen ρ (q : _root_.String × List _root_.String × Expr),
          E seen ρ (.inl q) = [(!N.locals.contains q.1, q.1, M.plainMeaning ρ q.2.1 q.2.2)]) →
        ∀ e ∈ (l.map (Sum.inl (β := Instance))).foldl
          (fun out u => M.runStep unitNames (unitMentions mods n) E [] σ out [u]) out, e.2.1 ∈ N.defs.map (·.1) := by
      intro l
      induction l with
      | nil => exact fun _ out ho _ _ => ho
      | cons q l ih =>
        intro hl' out ho E hE
        rw [List.map_cons, List.foldl_cons]
        refine ih (fun p hp => hl' p (.tail _ hp)) _ (fun e he => ?_) E hE
        rw [M.runStep_one (fun y hy hm => ?_), hE] at he
        · rcases List.mem_append.1 he with he | he
          · cases List.mem_singleton.1 he
            exact List.mem_map_of_mem (hl' q (.head _))
          · exact ho e he
        · cases List.mem_singleton.1 hy
          exact hself q (hl' q (.head _)) hm.1
    exact inv N.defs (fun _ h => h) [] (by simp) _ (fun _ _ _ => rfl) e h

/-- Definitions that mention no name of `H` add the same above it. -/
theorem fold_skip {mods mods' : List Module} {n : _root_.Nat} {m : Module}
    {E E' : List _root_.String → Scope U → ((_root_.String × List _root_.String × Expr) ⊕ Instance) →
      List (Bool × _root_.String × Meaning U)}
    (hE : ∀ seen ρ q, E seen ρ (.inl q) = [(!m.locals.contains q.1, q.1, M.plainMeaning ρ q.2.1 q.2.2)])
    (hE' : ∀ seen ρ q, E' seen ρ (.inl q) = [(!m.locals.contains q.1, q.1, M.plainMeaning ρ q.2.1 q.2.2)])
    {s0 s1 : List _root_.String} {base : Scope U} {H : List (Bool × _root_.String × Meaning U)} :
    ∀ (defs : List (_root_.String × List _root_.String × Expr)), (∀ q ∈ defs, ¬ Mentions q.1 q.2.2) →
    (∀ q ∈ defs, ∀ h ∈ H.map (·.2.1), ¬ Mentions h q.2.2) → ∀ out,
    (defs.map .inl).foldl (fun out u => M.runStep unitNames (unitMentions mods n) E s0 base out [u]) (out ++ H) =
      (defs.map .inl).foldl (fun out u => M.runStep unitNames (unitMentions mods' n) E' s1 base out [u]) out ++ H
  | [], _, _, _ => rfl
  | q :: defs, hs, hh, out => by
    have alone : ∀ K : List Module, ∀ y ∈ unitNames (.inl q), ¬ unitMentions K n y (.inl q) := fun K y hy h => by
      cases List.mem_singleton.1 hy
      exact hs q (.head _) h.1
    have same : M.plainMeaning ((out ++ H).map (·.2) ++ base) q.2.1 q.2.2 =
        M.plainMeaning (out.map (·.2) ++ base) q.2.1 q.2.2 := by
      rw [List.map_append, List.append_assoc]
      refine M.plainMeaning_skip fun x hx => hh q (.head _) x ?_
      rwa [List.map_map] at hx
    rw [List.map_cons, List.foldl_cons, List.foldl_cons, M.runStep_one (alone mods), M.runStep_one (alone mods'), hE, hE',
      same, ← List.append_assoc]
    exact fold_skip hE hE' defs (fun p hp => hs p (.tail _ hp)) (fun p hp => hh p (.tail _ hp)) _

theorem defined_unghost (mods : List Module) : ∀ n m (σ : Scope U),
    (M.defined (mods.map (unghost mods)) n (unghost mods m) σ).filter (·.1) = (M.defined mods n m σ).filter (·.1) ∧
    M.defined (mods.map (unghost mods)) n m σ = M.defined mods n m σ
  | 0, _, _ => ⟨rfl, rfl⟩
  | n + 1, m, σ => by
    have ih := fun m σ => (defined_unghost mods n m σ).1
    have ihs := fun m σ => (defined_unghost mods n m σ).2
    have inner : ∀ (N : Module) τ,
        (M.defined (mods.map (unghost mods)) n (twinMod (mods.map (unghost mods)) n (unghost mods N)) τ).filter (·.1)
          = (M.defined mods n (twinMod mods n N) τ).filter (·.1) := fun N τ => by
      have tw : ∀ K : Module, twinMod (mods.map (unghost mods)) n K = twinMod mods n K := fun K => by
        unfold twinMod; rw [declaredVars_unghost]
      cases hg : ghost mods N with
      | false => rw [show unghost mods N = N by simp [unghost, hg], tw, ihs]
      | true =>
        have hne : noEnabled? N = true := by
          simp only [ghost, Bool.and_eq_true] at hg; exact hg.1.1.1.2
        have hne' : noEnabled? (unghost mods N) = true := by
          unfold unghost; cases ghost mods N <;> exact hne
        rw [noEnabled?_twin hne', noEnabled?_twin hne, ih]
    have hext : extWith (mods.map (unghost mods)) (fun e => M.defined (mods.map (unghost mods)) n e σ) (unghost mods m)
        = extWith mods (fun e => M.defined mods n e σ) m := by
      unfold extWith
      rw [unghost_extends]
      congr 1
      funext ρ x
      rw [find_unghost]
      cases mods.find? (·.name == x) <;> simp [ih]
    have same : M.defined (mods.map (unghost mods)) (n + 1) m σ = M.defined mods (n + 1) m σ := by
      have hext : extWith (mods.map (unghost mods)) (fun e => M.defined (mods.map (unghost mods)) n e σ) m
          = extWith mods (fun e => M.defined mods n e σ) m := by
        unfold extWith
        congr 1
        funext ρ x
        rw [find_unghost]
        cases mods.find? (·.name == x) with
        | none => rfl
        | some N => simp only [Option.map_some, ih]
      simp only [defined, hext, unitMentions_unghost]
      congr 2
      funext seen ρ u
      cases u with
      | inl q => rfl
      | inr i =>
        simp only [find_unghost]
        cases mods.find? (·.name == i.module) with
        | none => rfl
        | some N => simp only [Option.map_some, declared_unghost, declaredArity_unghost, inner]
    refine ⟨?_, same⟩
    cases hm : ghost mods m with
    | false => rw [show unghost mods m = m by simp [unghost, hm], same]
    | true =>
      have hg := hm
      simp only [ghost, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hg
      obtain ⟨⟨⟨⟨-, -⟩, hq⟩, hs⟩, hh⟩ := hg
      have e : unghost mods m = { m with instances := [] } := by simp [unghost, hm]
      have ⟨hl, hself⟩ := straight?_later hs
      have first : ∀ i ∈ m.instances, i.after = 0 := fun i hi => by
        have := hq i hi
        simp only [quiet?, Bool.and_eq_true, beq_iff_eq] at this
        exact this.1.1.2
      have still : ∀ i ∈ m.instances, ∀ y, ¬ unitMentions mods n y (.inr i) := fun i hi y h => by
        have := hq i hi
        simp only [quiet?, Bool.and_eq_true] at this
        replace this := this.2
        simp only [unitMentions] at h
        cases hf : mods.find? (·.name == i.module) with
        | none => rw [hf] at h; exact h
        | some N =>
          rw [hf] at h this
          simp only [Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true, Option.isNone_iff_eq_none] at this
          obtain ⟨⟨⟨⟨⟨hc, hv⟩, -⟩, hx⟩, -⟩, -⟩ := this
          have : ∀ k, declared mods k N = [] := fun k => by
            cases k with
            | zero => rfl
            | succ k =>
              rw [declared, hc, hv, List.append_nil, List.append_nil, List.flatMap_eq_nil_iff]
              intro x hxm
              rw [hx x hxm]
          obtain ⟨c, hc', -⟩ := h
          rw [this] at hc'
          cases hc'
      have flat := flat_units (mods := mods) (n := n) m.instances still m.defs hl hself
      have flat' := flat_units (mods := mods.map (unghost mods)) (n := n) [] (by simp) m.defs hl hself
      rw [List.map_nil, List.nil_append] at flat'
      rw [← units_first first] at flat
      rw [e] at hext ⊢
      simp only [defined, hext, units_plain (m := { m with instances := [] }) rfl, List.filter_append]
      congr 1
      rw [M.runFold_seq flat, M.runFold_seq flat', units_first first, List.foldl_append]
      generalize extWith mods (fun e => M.defined mods n e σ) m = X
      generalize hH : List.foldl _ [] (m.instances.map Sum.inr) = H
      have gone : ∀ e ∈ H, e.1 = false ∧ e.2.1 ∈ hiddenNames mods m := by
        rw [← hH]
        refine List.foldlRecOn (motive := fun out : List (Bool × _root_.String × Meaning U) => ∀ e ∈ out, e.1 = false ∧ e.2.1 ∈ hiddenNames mods m)
          _ _ (by simp) fun out ho u hu e he => ?_
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hu
        rw [M.runStep_one (fun y hy => by cases hy)] at he
        rcases List.mem_append.1 he with he | he
        · have := hq i hi
          simp only [quiet?, Bool.and_eq_true, String.isEmpty_iff] at this
          obtain ⟨⟨⟨loc, -⟩, anon⟩, this⟩ := this
          dsimp only at he
          split at he
          · cases he
          · next N hf =>
            rw [hf] at this
            simp only [Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true, Option.isNone_iff_eq_none] at this
            obtain ⟨⟨⟨⟨-, hi'⟩, hx⟩, hs'⟩, htw⟩ := this
            rw [noEnabled?_twin htw] at he
            obtain ⟨x, hx', rfl⟩ := List.mem_map.1 he
            refine ⟨by simp [loc], ?_⟩
            have hx'' := List.mem_reverse.1 (List.mem_filter.1 hx').1
            rw [List.mem_eraseDups] at hx''
            obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx''
            have := M.quiet_defined_names hi' hx hs' _ n v (List.mem_filter.1 hv).1
            simp only [anon, ite_true, String.empty_append]
            exact List.mem_flatMap.2 ⟨i, hi, by rw [hf]; exact this⟩
        · exact ho e he
      have free : ∀ q ∈ m.defs, ∀ h ∈ H.map (·.2.1), ¬ Mentions h q.2.2 := fun q hq' h hmem hment => by
        obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hmem
        have := hh _ (gone v hv).2 q hq'
        rw [mentions?_complete hment] at this
        cases this
      have keep := fun E E' s0 s1 hE hE' => M.fold_skip (mods := mods) (mods' := mods.map (unghost mods)) (n := n) (m := m)
        (E := E) (E' := E') hE hE' (s0 := s0) (s1 := s1) (base := X ++ σ) (H := H) m.defs hself free []
      rw [List.nil_append] at keep
      have nothing : H.filter (·.1) = [] :=
        List.filter_eq_nil_iff.2 fun v hv => by rw [(gone v hv).1]; exact Bool.false_ne_true
      rw [keep _ _ _ _ ?_ ?_, List.filter_append, nothing, List.append_nil]
      all_goals (intro _ _ q; obtain ⟨x, ps, d⟩ := q; rfl)

/-- A module that is no ghost means the same without what no one can see. -/
theorem modSem_unghost {mods : List Module} {n : _root_.Nat} {m : Module} (hm : ghost mods m = false)
    (κ : Scope U) (e : Expr) : M.modSem (mods.map (unghost mods)) n m κ e = M.modSem mods n m κ e := by
  have h := (M.defined_unghost mods n m (κ ++ M.preludeScope)).2
  simp only [modSem, h]

end Manyanlib.Ref.Spec.Model
