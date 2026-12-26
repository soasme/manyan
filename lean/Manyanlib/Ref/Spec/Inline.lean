import Manyanlib.Ref.Spec.Diamond

/-! # A module without its `EXTENDS`

A module extended twice has its definitions twice where a module with
instances is flattened. `inline` writes a module's `EXTENDS` in its place:
what it extends, each definition once, then its own, and no `EXTENDS`.
`modSem_inline` gives that this means the same, where `inlines?` holds: what
is extended is `plain`, with no definition naming one of a module it does not
extend (`once?`), and nothing is `LOCAL`. -/

namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref
variable {U : Type _} {M : Model U}

/-- The modules `m` extends, each once, what a module extends before it. -/
def closureOf (mods : List Module) : _root_.Nat → Module → List Module → List Module
  | 0, _, acc => acc
  | n + 1, m, acc => m.extends_.foldl (fun acc x => match mods.find? (·.name == x) with
      | some e =>
          let acc := closureOf mods n e acc
          if acc.any (·.name == e.name) then acc else acc ++ [e]
      | none => acc) acc

/-- The definitions of what `m` extends, each name once. -/
def extDefs (mods : List Module) (k : _root_.Nat) (m : Module) : List (_root_.String × List _root_.String × Expr) :=
  ((closureOf mods k m []).flatMap (·.defs)).foldl
    (fun out q => if out.any (·.1 == q.1) then out else out ++ [q]) []

/-- `m` with what it extends written in the place of its `EXTENDS`. -/
def inline (mods : List Module) (k : _root_.Nat) (m : Module) : Module :=
  let cs := closureOf mods k m []
  let E := extDefs mods k m
  { m with
    -- those of no module of `mods` (`Naturals`), its closure's too
    extends_ := (m.extends_ ++ cs.flatMap (·.extends_)).eraseDups.filter fun x => (mods.find? (·.name == x)).isNone
    defs := E ++ m.defs
    instances := m.instances.map fun i => { i with after := i.after + E.length }
    consts := (cs.flatMap (·.consts) ++ m.consts).eraseDups
    vars := (cs.flatMap (·.vars) ++ m.vars).eraseDups
    arities := (cs.flatMap (·.arities) ++ m.arities).eraseDups }

/-- Whether module `m`, and each it instantiates, may be inlined. -/
def inlines? (mods : List Module) (k : _root_.Nat) : _root_.Nat → Module → Bool
  | 0, _ => false
  | n + 1, m =>
    let mods' := mods.map (inline mods k)
    let m' := inline mods k m
    let E := extDefs mods k m
    let flat := m.extends_.flatMap fun x => match mods.find? (·.name == x) with
      | some e => (flatPlain mods n e).map (·.1)
      | none => []
    m.locals.isEmpty && laterUses? E && decide (E.map (·.1)).Nodup &&
    E.all (fun q => flat.contains q.1) &&
    m.extends_.all (fun x => match mods.find? (·.name == x) with
      | some e => plain? mods n e && once? mods E n e
      | none => true) &&
    m.instances.all (fun i => match mods.find? (·.name == i.module) with
      | none => true
      | some N => !i.isLocal && untwinned? mods n N && untwinned? mods' n (inline mods k N) && inlines? mods k n N &&
          (declared mods n N).all (declared mods' n (inline mods k N)).contains &&
          (declared mods' n (inline mods k N)).all (declared mods n N).contains &&
          (declared mods n N).all fun c => declaredArity mods n N c == declaredArity mods' n (inline mods k N) c) &&
    unitsLater? mods n (units m) && laterUses? m.defs &&
    unitsLater? mods' n (units m') && laterUses? m'.defs

theorem find?_inline (mods : List Module) (k : _root_.Nat) (x : _root_.String) :
    (mods.map (inline mods k)).find? (·.name == x) = (mods.find? (·.name == x)).map (inline mods k) := by
  rw [List.find?_map]; rfl

/-! ## `inlines?` from its parts

One kernel check of `inlines?` holds what `untwinned?` needed while it
checks the rest: a generated file checks each part alone. -/

/-- `inlines?` without its `untwinned?`s. -/
def inlinesCore? (mods : List Module) (k : _root_.Nat) : _root_.Nat → Module → Bool
  | 0, _ => false
  | n + 1, m =>
    let mods' := mods.map (inline mods k)
    let m' := inline mods k m
    let E := extDefs mods k m
    let flat := m.extends_.flatMap fun x => match mods.find? (·.name == x) with
      | some e => (flatPlain mods n e).map (·.1)
      | none => []
    m.locals.isEmpty && laterUses? E && decide (E.map (·.1)).Nodup &&
    E.all (fun q => flat.contains q.1) &&
    m.extends_.all (fun x => match mods.find? (·.name == x) with
      | some e => plain? mods n e && once? mods E n e
      | none => true) &&
    m.instances.all (fun i => match mods.find? (·.name == i.module) with
      | none => true
      | some N => !i.isLocal && inlinesCore? mods k n N &&
          (declared mods n N).all (declared mods' n (inline mods k N)).contains &&
          (declared mods' n (inline mods k N)).all (declared mods n N).contains &&
          (declared mods n N).all fun c => declaredArity mods n N c == declaredArity mods' n (inline mods k N) c) &&
    unitsLater? mods n (units m) && laterUses? m.defs &&
    unitsLater? mods' n (units m') && laterUses? m'.defs

/-- The `untwinned?`s of `inlines?`. -/
def inlinesTw? (mods : List Module) (k : _root_.Nat) : _root_.Nat → Module → Bool
  | 0, _ => true
  | n + 1, m => m.instances.all (fun i => match mods.find? (·.name == i.module) with
      | none => true
      | some N => untwinned? mods n N && untwinned? (mods.map (inline mods k)) n (inline mods k N) && inlinesTw? mods k n N)

theorem inlines?_parts (mods : List Module) (k : _root_.Nat) :
    ∀ n m, inlinesCore? mods k n m = true → inlinesTw? mods k n m = true → inlines? mods k n m = true
  | 0, _, h, _ => by cases h
  | n + 1, m, h, ht => by
    simp only [inlines?, inlinesCore?, inlinesTw?, Bool.and_eq_true, List.all_eq_true, and_assoc] at h ht ⊢
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
    refine ⟨h1, h2, h3, h4, h5, fun i hi => ?_, h7⟩
    have hc := h6 i hi
    have hw := ht i hi
    split at hc
    · rfl
    · rename_i N hN
      simp only [hN, Bool.and_eq_true, List.all_eq_true, and_assoc] at hc hw ⊢
      obtain ⟨a, b, c⟩ := hc
      exact ⟨a, hw.1, hw.2.1, inlines?_parts mods k n N b hw.2.2, c⟩

/-- The units of an inlined module: what it extends, then its own. -/
theorem units_inline (mods : List Module) (k : _root_.Nat) (m : Module) :
    units (inline mods k m) = (extDefs mods k m).map .inl ++
      (units m).map (fun u => match u with
        | .inl q => .inl q
        | .inr i => .inr { i with after := i.after + (extDefs mods k m).length }) := by
  unfold units inline
  simp only
  generalize extDefs mods k m = E
  rw [show (E ++ m.defs).length + 1 = E.length + (m.defs.length + 1) by simp [Nat.add_assoc],
    List.range_add, List.flatMap_append, List.map_flatMap, List.flatMap_map]
  congr 1
  · have : ∀ j ∈ List.range E.length,
        ((m.instances.map fun i => { i with after := i.after + E.length }).filter (·.after == j)).map
            (Sum.inr (α := _root_.String × List _root_.String × Expr)) ++ ((E ++ m.defs)[j]?.map .inl).toList
          = (E[j]?.map .inl).toList := by
      intro j hj
      rw [List.mem_range] at hj
      have : (m.instances.map fun i => { i with after := i.after + E.length }).filter (·.after == j) = [] := by
        rw [List.filter_eq_nil_iff]
        intro i hi
        obtain ⟨i', _, rfl⟩ := List.mem_map.1 hi
        simp; omega
      rw [this, List.getElem?_append_left hj]; rfl
    rw [show (List.range E.length).flatMap _ = (List.range E.length).flatMap (fun j => (E[j]?.map .inl).toList) from
      congrArg List.flatten (List.map_congr_left this), range_flatMap, List.take_of_length_le (by simp)]
  · refine congrArg List.flatten (List.map_congr_left fun j _ => ?_)
    rw [List.getElem?_append_right (by omega), show E.length + j - E.length = j by omega, List.map_append,
      List.filter_map, List.map_map, List.map_map]
    congr 1
    · have e : ((fun x : Instance => x.after == E.length + j) ∘
          fun i : Instance => { i with after := i.after + E.length }) = fun i => i.after == j := by
        funext i
        rw [Bool.eq_iff_iff]
        simp; omega
      rw [e]; rfl
    · cases m.defs[j]? <;> rfl

/-- Scopes of entries that look up alike, each exported. -/
def Sim (A B : List (Bool × _root_.String × Meaning U)) : Prop :=
  (∀ y, (A.map (·.2)).lookup y = (B.map (·.2)).lookup y) ∧ (∀ q ∈ A, q.1 = true) ∧ ∀ q ∈ B, q.1 = true

omit M in
theorem mem_names_iff {α} {l r : List (_root_.String × α)} (h : ∀ y, l.lookup y = r.lookup y) (y : _root_.String) :
    y ∈ l.map (·.1) ↔ y ∈ r.map (·.1) := by
  have key : ∀ {l r : List (_root_.String × α)}, l.lookup y = r.lookup y → y ∈ l.map (·.1) → y ∈ r.map (·.1) := by
    intro l r h hy
    obtain ⟨v, hv⟩ := lookup_some_of_mem hy
    exact List.mem_map.2 ⟨_, mem_of_lookup (h ▸ hv), rfl⟩
  exact ⟨key (h y), key (h y).symm⟩

omit M in
theorem lookup_app_congr {α} {l l' r r' : List (_root_.String × α)} {y : _root_.String}
    (h : l.lookup y = l'.lookup y) (h' : r.lookup y = r'.lookup y) :
    (l ++ r).lookup y = (l' ++ r').lookup y := by
  rw [List.lookup_append, List.lookup_append, h, h']

omit M in
/-- Entries made of names, `pre` before each: they look up by the names
there are, not their order. -/
theorem lookup_prefixed {α} (pre : _root_.String) (f : _root_.String → α) {L L' : List _root_.String}
    (h : ∀ x, x ∈ L ↔ x ∈ L') (y : _root_.String) :
    (L.map fun x => (pre ++ x, f x)).lookup y = (L'.map fun x => (pre ++ x, f x)).lookup y := by
  have inj : ∀ {a b : _root_.String}, pre ++ a = pre ++ b → a = b := fun e => (String.append_right_inj pre).1 e
  have val : ∀ (L : List _root_.String) x, x ∈ L → (L.map fun x => (pre ++ x, f x)).lookup (pre ++ x) = some (f x) := by
    intro L x hx
    induction L with
    | nil => cases hx
    | cons a L ih =>
      rw [List.map_cons, List.lookup]
      split
      · next e => rw [inj (eq_of_beq e)]
      · next e =>
        rcases List.mem_cons.1 hx with rfl | hx
        · rw [beq_self_eq_true] at e; cases e
        · exact ih hx
  by_cases hy : ∃ x ∈ L, pre ++ x = y
  · obtain ⟨x, hx, rfl⟩ := hy
    rw [val L x hx, val L' x ((h x).1 hx)]
  · have none : ∀ L : List _root_.String, (∀ x ∈ L, pre ++ x ≠ y) → (L.map fun x => (pre ++ x, f x)).lookup y = none := by
      intro L hL
      rw [List.lookup_eq_none_iff]
      intro p hp
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
      simpa using (hL x hx).symm
    rw [none L fun x hx e => hy ⟨x, hx, e⟩, none L' fun x hx e => hy ⟨x, (h x).2 hx, e⟩]

/-- What `m` defines and what it inlined defines look up alike, in scopes
that do. -/
theorem definedSeq_inline {mods : List Module} {k : _root_.Nat} : ∀ {n m}, inlines? mods k n m = true →
    ∀ {σ σ' : Scope U}, (∀ y, σ.lookup y = σ'.lookup y) →
      Sim (M.definedSeq mods n m σ) (M.definedSeq (mods.map (inline mods k)) n (inline mods k m) σ')
  | 0, _, h, _, _, _ => by cases h
  | n + 1, m, h, σ, σ', hσ => by
    simp only [inlines?, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, and_assoc] at h
    obtain ⟨hloc, hlE, hnd, hflat, hext, hinst, -, -, -, -⟩ := h
    have hlE : Later (extDefs mods k m) := laterUses?_sound hlE
    have ext0 : extWith (mods.map (inline mods k))
        (fun e => M.definedSeq (mods.map (inline mods k)) n e σ') (inline mods k m) = [] := by
      unfold extWith
      have : ∀ (xs : List _root_.String) (acc : Scope U), (∀ x ∈ xs, mods.find? (·.name == x) = none) →
          xs.foldl (fun ρ x => match (mods.map (inline mods k)).find? (·.name == x) with
            | some e => ρ ++ ((M.definedSeq (mods.map (inline mods k)) n e σ').filter (·.1)).map (·.2)
            | none => ρ) acc = acc := by
        intro xs
        induction xs with
        | nil => intros; rfl
        | cons x xs ih =>
          intro acc hx
          rw [List.foldl_cons, find?_inline, hx x (.head _)]
          exact ih acc fun y hy => hx y (.tail _ hy)
      refine this _ [] fun x hx => ?_
      have := (List.mem_filter.1 hx).2
      simpa using this
    -- what the extended modules give, and what their definitions written here do
    have hE : ∀ y, (M.extOf mods n m σ).lookup y =
        (M.scopeOf σ (extDefs mods k m)).lookup y ∨
        y ∉ (extDefs mods k m).map (·.1) ∧ (M.extOf mods n m σ).lookup y = none := by
      intro y
      have mem : ∀ p ∈ M.extOf mods n m σ, p.1 ∈ (extDefs mods k m).map (·.1) ∧
          (M.scopeOf σ (extDefs mods k m)).lookup p.1 = some p.2 := by
        intro p hp
        unfold extOf extWith at hp
        rcases (mem_extFold _ _).1 hp with h | ⟨x, hx, e, hf, h⟩
        · cases h
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h
          have := hext x hx
          simp only [hf, Bool.and_eq_true] at this
          exact entries_once hlE hnd (plain?_sound this.1) this.2 _ (List.mem_map.2 ⟨q, (List.mem_filter.1 hq).1, rfl⟩)
      by_cases hy : y ∈ (extDefs mods k m).map (·.1)
      · have hyx : y ∈ (M.extOf mods n m σ).map (·.1) := by
          obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
          have := hflat q hq
          rw [List.contains_iff_mem, List.mem_flatMap] at this
          obtain ⟨x, hx, h⟩ := this
          cases hf : mods.find? (·.name == x) with
          | none => rw [hf] at h; cases h
          | some e =>
            rw [hf] at h
            have := hext x hx
            simp only [hf, Bool.and_eq_true] at this
            have dp := defined_plain (M := M) (σ := σ) (plain?_sound this.1)
            obtain ⟨p, hp, ep⟩ := List.mem_map.1 ((dp.2 q.1).2 h)
            refine List.mem_map.2 ⟨p.2, ?_, ep⟩
            unfold extOf extWith
            exact (mem_extFold _ _).2 (.inr ⟨x, hx, e, hf,
              List.mem_map.2 ⟨p, List.mem_filter.2 ⟨hp, dp.1 p hp⟩, rfl⟩⟩)
        obtain ⟨v, hv⟩ := lookup_some_of_mem hyx
        exact .inl (hv.trans (mem _ (mem_of_lookup hv)).2.symm)
      · refine .inr ⟨hy, ?_⟩
        rw [List.lookup_eq_none_iff]
        intro p hp
        refine bne_iff_ne.2 fun e => hy ?_
        exact e ▸ (mem p hp).1
    -- the definitions written here make the scope of them
    have hi' : ∀ i ∈ (inline mods k m).instances, True := fun _ _ => trivial
    let ext := M.extOf mods n m σ
    have hextW : extWith mods (fun e => M.definedSeq mods n e σ) m = ext := rfl
    unfold definedSeq
    simp only [ext0, List.map_nil, List.append_nil]
    rw [hextW, units_inline, List.foldl_append, List.foldl_map (l := units m)]
    generalize hB : ((extDefs mods k m).map Sum.inl).foldl _ [] = B
    have hBσ : B.map (·.2) ++ σ' = M.scopeOf σ' (extDefs mods k m) := by
      subst hB
      unfold scopeOf
      apply fold_inl σ' (G := fun ρ (x, ps, d) =>
        (x, if ps.isEmpty then .exp (M.den ρ d) else .op (M.opOf ρ x ps d)) :: ρ) ?_ (extDefs mods k m) []
      intro out q
      obtain ⟨x, ps, d⟩ := q
      simp
    have hBflag : ∀ q ∈ B, q.1 = true := by
      subst hB
      have : ∀ (l : List (_root_.String × List _root_.String × Expr)) (F : List (Bool × _root_.String × Meaning U) →
          ((_root_.String × List _root_.String × Expr) ⊕ Instance) → List (Bool × _root_.String × Meaning U)),
          (∀ out q, ∃ m', F out (.inl q) = (true, q.1, m') :: out) →
          ∀ out, (∀ q ∈ out, q.1 = true) → ∀ q ∈ (l.map .inl).foldl F out, q.1 = true := by
        intro l F hF
        induction l with
        | nil => exact fun _ h => h
        | cons a l ih =>
          intro out ho
          obtain ⟨m', e⟩ := hF out a
          refine ih _ fun q hq => ?_
          rw [e] at hq
          rcases List.mem_cons.1 hq with rfl | hq
          · rfl
          · exact ho q hq
      refine this _ _ (fun out q => ?_) [] (by simp)
      have : (inline mods k m).locals = [] := List.isEmpty_iff.1 hloc
      simp [this]
    -- the two look up alike beneath the module's own units
    have hbase : ∀ y, (ext ++ σ).lookup y = (B.map (·.2) ++ σ').lookup y := by
      intro y
      rw [hBσ]
      have hs : (M.scopeOf σ (extDefs mods k m)).lookup y = (M.scopeOf σ' (extDefs mods k m)).lookup y :=
        scopeOf_agree (fun _ => True) _ (fun y _ => hσ y) (fun _ _ _ _ => trivial) y trivial
      rw [← hs, List.lookup_append]
      rcases hE y with h | ⟨hy, h⟩
      · rw [show ext.lookup y = _ from h]
        cases e : (M.scopeOf σ (extDefs mods k m)).lookup y with
        | some v => rfl
        | none =>
          rw [Option.none_or]
          by_cases hy : y ∈ (extDefs mods k m).map (·.1)
          · have : y ∈ (M.scopeOf σ (extDefs mods k m)).map (·.1) := by
              rw [scopeOf_names]; exact List.mem_append_left _ (List.mem_reverse.2 hy)
            obtain ⟨v, hv⟩ := lookup_some_of_mem this
            rw [e] at hv; cases hv
          · rw [scopeOf_lookup hy] at e; exact e
      · rw [show ext.lookup y = none from h, Option.none_or, scopeOf_lookup hy]
    have hnames : ∀ y, y ∈ ext.map (·.1) ↔ y ∈ B.map (·.2.1) := by
      intro y
      have hB' : y ∈ B.map (·.2.1) ↔ y ∈ (extDefs mods k m).map (·.1) := by
        have e := congrArg (List.map (·.1)) hBσ
        rw [scopeOf_names, List.map_append] at e
        have := List.append_cancel_right e
        rw [List.map_map] at this
        rw [show B.map (·.2.1) = (extDefs mods k m).reverse.map (·.1) by
          simpa [Function.comp_def, List.map_reverse] using this, List.map_reverse, List.mem_reverse]
      rw [hB']
      constructor
      · intro hy
        obtain ⟨v, hv⟩ := lookup_some_of_mem hy
        rcases hE y with h | ⟨_, h⟩
        · apply Classical.byContradiction
          intro hn
          have this : (M.extOf mods n m σ).lookup y = some v := hv
          replace this := mem_of_lookup this
          unfold extOf extWith at this
          rcases (mem_extFold _ _).1 this with h' | ⟨x, hx, e, hf, h'⟩
          · cases h'
          · obtain ⟨q, hq, eq⟩ := List.mem_map.1 h'
            have := hext x hx
            simp only [hf, Bool.and_eq_true] at this
            have := (entries_once (M := M) (σ := σ) hlE hnd (plain?_sound this.1) this.2 q.2
              (List.mem_map.2 ⟨q, (List.mem_filter.1 hq).1, rfl⟩)).1
            rw [eq] at this; exact hn this
        · rw [show (M.extOf mods n m σ).lookup y = some v from hv] at h; cases h
      · intro hy
        rcases hE y with h | ⟨h, _⟩
        · have : y ∈ (M.scopeOf σ (extDefs mods k m)).map (·.1) := by
            rw [scopeOf_names]; exact List.mem_append_left _ (List.mem_reverse.2 hy)
          obtain ⟨v, hv⟩ := lookup_some_of_mem this
          exact List.mem_map.2 ⟨_, mem_of_lookup (h.trans hv), rfl⟩
        · exact absurd hy h
    -- the module's own units, one by one
    have own : ∀ (us : List ((_root_.String × List _root_.String × Expr) ⊕ Instance)), (∀ u ∈ us, u ∈ units m) →
        ∀ out out', Sim out out' →
        ∃ a a', Sim a a' ∧ us.foldl (fun out u =>
            let ρ := out.map (·.2) ++ ext ++ σ
            match u with
            | .inl (x, ps, d) =>
              (!m.locals.contains x, x, if ps.isEmpty then .exp (M.den ρ d) else .op (M.opOf ρ x ps d)) :: out
            | .inr i => match mods.find? (·.name == i.module) with
              | none => out
              | some N =>
                let σN (ρ : Scope U) : Scope U := (declared mods n N).map (fun c =>
                  (c, M.substMeaning (declaredArity mods n N c) ρ ((i.substs.lookup c).getD (.name c)))) ++ M.preludeScope
                let pre := if i.name.isEmpty then "" else i.name ++ "!"
                let names := (((M.definedSeq mods n (twinMod mods n N) (σN [])).filter (·.1)).map (·.2.1)).eraseDups
                let seen := out.map (·.2.1) ++ ext.map (·.1)
                (names.reverse.filter fun x => !seen.contains (pre ++ x)).map (fun x => (!i.isLocal, pre ++ x, M.withParams i.params ρ fun ρ' =>
                  (((M.definedSeq mods n (twinMod mods n N) (σN ρ')).filter (·.1)).map (·.2)).lookup x |>.getD (.exp fun _ => M.default))) ++ out) out = a ∧
          us.foldl (fun out'' u =>
            let u' : (_root_.String × List _root_.String × Expr) ⊕ Instance := match u with
              | .inl q => .inl q
              | .inr i => .inr { i with after := i.after + (extDefs mods k m).length }
            let ρ := out''.map (·.2) ++ σ'
            match u' with
            | .inl (x, ps, d) =>
              (!(inline mods k m).locals.contains x, x, if ps.isEmpty then .exp (M.den ρ d) else .op (M.opOf ρ x ps d)) :: out''
            | .inr i => match (mods.find? (·.name == i.module)).map (inline mods k) with
              | none => out''
              | some N =>
                let σN (ρ : Scope U) : Scope U := (declared (mods.map (inline mods k)) n N).map (fun c =>
                  (c, M.substMeaning (declaredArity (mods.map (inline mods k)) n N c) ρ ((i.substs.lookup c).getD (.name c)))) ++ M.preludeScope
                let pre := if i.name.isEmpty then "" else i.name ++ "!"
                let names := (((M.definedSeq (mods.map (inline mods k)) n (twinMod (mods.map (inline mods k)) n N) (σN [])).filter (·.1)).map (·.2.1)).eraseDups
                let seen := out''.map (·.2.1)
                (names.reverse.filter fun x => !seen.contains (pre ++ x)).map (fun x => (!i.isLocal, pre ++ x, M.withParams i.params ρ fun ρ' =>
                  (((M.definedSeq (mods.map (inline mods k)) n (twinMod (mods.map (inline mods k)) n N) (σN ρ')).filter (·.1)).map (·.2)).lookup x |>.getD (.exp fun _ => M.default))) ++ out'')
            (out' ++ B) = a' ++ B := by
      intro us
      induction us with
      | nil => exact fun _ out out' s => ⟨out, out', s, rfl, rfl⟩
      | cons u us ih =>
        intro hu out out' s
        have hu' := hu u (.head _)
        have ih := ih fun v hv => hu v (.tail _ hv)
        -- the scopes above which `u` is read look up alike
        have hρ : ∀ y, (out.map (·.2) ++ ext ++ σ).lookup y = ((out' ++ B).map (·.2) ++ σ').lookup y := by
          intro y
          rw [List.map_append, List.append_assoc, List.append_assoc]
          exact lookup_app_congr (s.1 y) (hbase y)
        have hseen : ∀ y, (out.map (·.2.1) ++ ext.map (·.1)).contains y = ((out' ++ B).map (·.2.1)).contains y := by
          intro y
          have h1 := mem_names_iff s.1 y
          rw [List.map_map, List.map_map] at h1
          rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, List.map_append, List.mem_append,
            List.mem_append]
          exact or_congr h1 (hnames y)
        simp only [List.foldl_cons]
        cases u with
        | inl q =>
          obtain ⟨x, ps, d⟩ := q
          have hx : m.locals.contains x = false := by rw [List.isEmpty_iff.1 hloc]; rfl
          have hx' : (inline mods k m).locals.contains x = false := hx
          have em : (if ps.isEmpty then Meaning.exp (M.den (out.map (·.2) ++ ext ++ σ) d)
                else .op (M.opOf (out.map (·.2) ++ ext ++ σ) x ps d))
              = (if ps.isEmpty then Meaning.exp (M.den ((out' ++ B).map (·.2) ++ σ') d)
                else .op (M.opOf ((out' ++ B).map (·.2) ++ σ') x ps d)) :=
            meaningOf_congr (M := M) (x := x) (ps := ps) fun y _ => hρ y
          simp only [hx, hx', Bool.not_false]
          rw [em, ← List.cons_append]
          refine ih _ _ ⟨fun y => ?_, fun q hq => ?_, fun q hq => ?_⟩
          · simp only [List.map_cons, List.lookup, s.1 y]
          · rcases List.mem_cons.1 hq with rfl | hq
            · rfl
            · exact s.2.1 q hq
          · rcases List.mem_cons.1 hq with rfl | hq
            · rfl
            · exact s.2.2 q hq
        | inr i =>
          have hi : i ∈ m.instances := units_inr hu'
          have hc := hinst i hi
          cases hf : mods.find? (·.name == i.module) with
          | none =>
            simp only [hf, Option.map_none]
            exact ih _ _ s
          | some N =>
            simp only [hf, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Bool.not_eq_true', and_assoc] at hc
            obtain ⟨hl, htw, htw', hN, hd1, hd2, har⟩ := hc
            simp only [hf, Option.map_some, untwinned?_sound htw, untwinned?_sound htw']
            -- what the instanced module reads its constants by
            have hσN : ∀ (ρ ρ' : Scope U), (∀ y, ρ.lookup y = ρ'.lookup y) → ∀ y,
                ((declared mods n N).map (fun c => (c, M.substMeaning (declaredArity mods n N c) ρ
                  ((i.substs.lookup c).getD (.name c)))) ++ M.preludeScope).lookup y =
                ((declared (mods.map (inline mods k)) n (inline mods k N)).map (fun c =>
                  (c, M.substMeaning (declaredArity (mods.map (inline mods k)) n (inline mods k N) c) ρ'
                    ((i.substs.lookup c).getD (.name c)))) ++ M.preludeScope).lookup y := by
              intro ρ ρ' hr y
              refine lookup_app_congr ?_ rfl
              have val : ∀ c ∈ declared mods n N, M.substMeaning (declaredArity mods n N c) ρ
                    ((i.substs.lookup c).getD (.name c))
                  = M.substMeaning (declaredArity (mods.map (inline mods k)) n (inline mods k N) c) ρ'
                    ((i.substs.lookup c).getD (.name c)) := fun c hc => by
                rw [← har c hc]
                exact M.substMeaning_congr (M.argMeaning_agree fun z _ => hr z)
              rw [List.map_congr_left (g := fun c => (c, M.substMeaning
                (declaredArity (mods.map (inline mods k)) n (inline mods k N) c) ρ'
                  ((i.substs.lookup c).getD (.name c)))) fun c hc => by rw [val c hc]]
              have := lookup_prefixed (α := Meaning U) "" (fun c => M.substMeaning
                (declaredArity (mods.map (inline mods k)) n (inline mods k N) c) ρ'
                  ((i.substs.lookup c).getD (.name c))) (L := declared mods n N)
                (L' := declared (mods.map (inline mods k)) n (inline mods k N)) (fun x =>
                  ⟨fun h => List.contains_iff_mem.1 (hd1 x h), fun h => List.contains_iff_mem.1 (hd2 x h)⟩) y
              simpa only [String.empty_append] using this
            have simAt := fun (ρ ρ' : Scope U) (hr : ∀ y, ρ.lookup y = ρ'.lookup y) =>
              definedSeq_inline (mods := mods) (k := k) (n := n) (m := N) hN (hσN ρ ρ' hr)
            have filt : ∀ {l : List (Bool × _root_.String × Meaning U)}, (∀ q ∈ l, q.1 = true) → l.filter (·.1) = l :=
              fun h => List.filter_eq_self.2 h
            have sim0 := simAt [] [] fun _ => rfl
            have hn : ∀ x, x ∈ (((M.definedSeq mods n N ((declared mods n N).map (fun c =>
                  (c, M.substMeaning (declaredArity mods n N c) [] ((i.substs.lookup c).getD (.name c)))) ++
                  M.preludeScope)).filter (·.1)).map (·.2.1)).eraseDups.reverse ↔
                x ∈ (((M.definedSeq (mods.map (inline mods k)) n (inline mods k N)
                  ((declared (mods.map (inline mods k)) n (inline mods k N)).map (fun c =>
                  (c, M.substMeaning (declaredArity (mods.map (inline mods k)) n (inline mods k N) c) []
                    ((i.substs.lookup c).getD (.name c)))) ++ M.preludeScope)).filter (·.1)).map (·.2.1)).eraseDups.reverse := by
              intro x
              rw [List.mem_reverse, List.mem_reverse, List.mem_eraseDups, List.mem_eraseDups, filt sim0.2.1,
                filt sim0.2.2]
              have := mem_names_iff sim0.1 x
              rwa [List.map_map, List.map_map] at this
            rw [← List.append_assoc]
            refine ih _ _ ⟨fun y => ?_, fun q hq => ?_, fun q hq => ?_⟩
            · rw [List.map_append, List.map_append]
              refine lookup_app_congr ?_ (s.1 y)
              rw [List.map_map, List.map_map]
              have wp : ∀ x, M.withParams i.params (out.map (·.2) ++ ext ++ σ) (fun ρ' =>
                    (((M.definedSeq mods n N ((declared mods n N).map (fun c => (c, M.substMeaning
                      (declaredArity mods n N c) ρ' ((i.substs.lookup c).getD (.name c)))) ++ M.preludeScope)).filter
                      (·.1)).map (·.2)).lookup x |>.getD (.exp fun _ => M.default))
                  = M.withParams i.params ((out' ++ B).map (·.2) ++ σ') (fun ρ' =>
                    (((M.definedSeq (mods.map (inline mods k)) n (inline mods k N)
                      ((declared (mods.map (inline mods k)) n (inline mods k N)).map (fun c => (c, M.substMeaning
                      (declaredArity (mods.map (inline mods k)) n (inline mods k N) c) ρ'
                        ((i.substs.lookup c).getD (.name c)))) ++ M.preludeScope)).filter
                      (·.1)).map (·.2)).lookup x |>.getD (.exp fun _ => M.default)) := by
                intro x
                have at_ : ∀ (ρ ρ' : Scope U), (∀ y, ρ.lookup y = ρ'.lookup y) → _ := fun ρ ρ' hr =>
                  show (((M.definedSeq mods n N _).filter (·.1)).map (·.2)).lookup x
                      = (((M.definedSeq (mods.map (inline mods k)) n (inline mods k N) _).filter (·.1)).map (·.2)).lookup x by
                    rw [filt (simAt ρ ρ' hr).2.1, filt (simAt ρ ρ' hr).2.2]; exact (simAt ρ ρ' hr).1 x
                unfold withParams
                split
                · exact congrArg (fun v : Option (Meaning U) => v.getD (.exp fun _ => M.default)) (at_ _ _ hρ)
                · congr 1
                  funext as
                  exact congrArg (fun v : Option (Meaning U) => match v.getD (.exp fun _ => M.default) with
                    | .op f => f (as.drop i.params.length)
                    | .exp e => e) (at_ _ _ fun y => lookup_app_congr rfl (hρ y))
              simp only [Function.comp_def]
              rw [List.map_congr_left fun x _ => by rw [wp x]]
              refine lookup_prefixed _ _ (fun x => ?_) y
              rw [List.mem_filter, List.mem_filter, hn x, hseen]
            · rcases List.mem_append.1 hq with hq | hq
              · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hq
                simp [hl]
              · exact s.2.1 q hq
            · rcases List.mem_append.1 hq with hq | hq
              · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hq
                simp [hl]
              · exact s.2.2 q hq
    obtain ⟨a, a', sa, ea, ea'⟩ := own (units m) (fun _ h => h) [] [] ⟨fun _ => rfl, by simp, by simp⟩
    rw [List.nil_append] at ea'
    simp only [find?_inline]
    have both : ∀ {x x' y y' : List (Bool × _root_.String × Meaning U)}, x = x' → y = y' →
        Sim (x' ++ ext.map ((true, ·))) y' → Sim (x ++ ext.map ((true, ·))) y := fun e e' s => e ▸ e' ▸ s
    refine both ea ea' ?_
    refine ⟨fun y => ?_, fun q hq => ?_, fun q hq => ?_⟩
    · rw [List.map_append, List.map_append, List.map_map]
      refine lookup_app_congr (sa.1 y) ?_
      rw [show (Prod.snd ∘ fun x : _root_.String × Meaning U => (true, x)) = id from rfl, List.map_id]
      by_cases hy : y ∈ ext.map (·.1)
      · have hy' : y ∈ (B.map (·.2)).map (·.1) := by
          rw [List.map_map]; exact (hnames y).1 hy
        have h1 := hbase y
        rwa [lookup_app_mem hy, lookup_app_mem hy'] at h1
      · have hy' : y ∉ (B.map (·.2)).map (·.1) := by
          rw [List.map_map]; exact fun h => hy ((hnames y).2 h)
        have n1 : ∀ {l : Scope U}, y ∉ l.map (·.1) → l.lookup y = none := fun h => by
          rw [List.lookup_eq_none_iff]
          intro p hp
          exact bne_iff_ne.2 fun e => h (List.mem_map.2 ⟨p, hp, e.symm⟩)
        rw [n1 hy, n1 hy']
    · rcases List.mem_append.1 hq with hq | hq
      · exact sa.2.1 q hq
      · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hq
        rfl
    · rcases List.mem_append.1 hq with hq | hq
      · exact sa.2.2 q hq
      · exact hBflag q hq

theorem unitsFlat_inline {mods : List Module} {k : _root_.Nat} : ∀ {n m}, inlines? mods k n m = true →
    UnitsFlat mods n m ∧ UnitsFlat (mods.map (inline mods k)) n (inline mods k m)
  | 0, _, h => by cases h
  | n + 1, m, h => by
    simp only [inlines?, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, and_assoc] at h
    obtain ⟨-, -, -, -, hext, hinst, hu, hd, hu', hd'⟩ := h
    have hd : Later m.defs := laterUses?_sound hd
    have hd' : Later (inline mods k m).defs := laterUses?_sound hd'
    have self : ∀ {m : Module}, Later m.defs → ∀ q, .inl q ∈ units m → q.2.1 = [] → ¬ Mentions q.1 q.2.2 := by
      intro m hd q hq
      obtain ⟨pre, post, e⟩ := List.mem_iff_append.1 (units_inl hq)
      exact (hd pre q post e).2
    have inst : ∀ i ∈ m.instances, ∀ N, mods.find? (·.name == i.module) = some N →
        UnitsFlat mods n (twinMod mods n N) ∧
          UnitsFlat (mods.map (inline mods k)) n (twinMod (mods.map (inline mods k)) n (inline mods k N)) := by
      intro i hi N hf
      have := hinst i hi
      simp only [hf, Bool.and_eq_true, and_assoc] at this
      obtain ⟨-, htw, htw', hin, -⟩ := this
      rw [untwinned?_sound htw, untwinned?_sound htw']
      exact unitsFlat_inline hin
    refine ⟨⟨unitsLater?_sound hu, self hd, fun x hx e hf => ?_, fun i hi N hf => (inst i (units_inr hi) N hf).1⟩,
      ⟨unitsLater?_sound hu', self hd', fun x hx e hf => ?_, fun i hi N hf => ?_⟩⟩
    · have := hext x hx
      simp only [hf, Bool.and_eq_true] at this
      exact unitsFlat_once (plain?_sound this.1) this.2
    · have := (List.mem_filter.1 hx).2
      rw [find?_inline, show mods.find? (·.name == x) = none by simpa using this] at hf
      cases hf
    · have hi := units_inr hi
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
      simp only [find?_inline] at hf
      cases hf' : mods.find? (·.name == j.module) with
      | none => rw [hf'] at hf; cases hf
      | some K =>
        rw [hf'] at hf
        cases hf
        exact (inst j hj K hf').2

/-- What a module means as written is what it means inlined. -/
theorem modSem_inline {mods : List Module} {k n : _root_.Nat} {m : Module} (h : inlines? mods k n m = true)
    (κ : Scope U) (e : Expr) :
    M.modSem mods n m κ e = M.modSem (mods.map (inline mods k)) n (inline mods k m) κ e := by
  unfold modSem
  have f := unitsFlat_inline h
  rw [M.defined_seq f.1, M.defined_seq f.2, List.append_assoc, List.append_assoc]
  exact den_agree e fun y _ =>
    lookup_app_congr ((definedSeq_inline h fun _ => rfl).1 y) rfl

end Manyanlib.Ref.Spec.Model
