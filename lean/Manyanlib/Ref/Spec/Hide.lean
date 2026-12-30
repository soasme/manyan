import Manyanlib.Ref.Spec.InstanceFlat

/-!
# Hiding `LOCAL` definitions

`ref` flattens a module it extends with its `LOCAL` definitions renamed
`N$x` (`hideLocals`), where the module as written keeps them out of what
it exports (`defined`). Renamed apart, each other name the flattening
defines means what it did (`hide_lookup`), so a module whose extended
modules have `LOCAL` definitions flattens to what it means
(`ext_lookupL`).
-/

namespace Manyanlib.Ref

/-- What `hideLocals` names a definition `x` of module `e`. -/
def hideName (e : Module) (x : String) : String := if e.locals.contains x then s!"{e.name}${x}" else x

/-- Definitions `D` of a flattening of `e`, its `LOCAL` names hidden. -/
def hideDefs (e : Module) (D : List (String × List String × Expr)) : List (String × List String × Expr) :=
  (hideLocals { e with defs := D }).defs

/-- The definitions a module with no instances flattens to: those of the
modules it extends, in turn, each with its `LOCAL` names hidden, then its
own. -/
def flatL (mods : List Module) : Nat → Module → List (String × List String × Expr)
  | 0, _ => []
  | n + 1, m => m.extends_.flatMap (fun x => match mods.find? (·.name == x) with
      | some e => hideDefs e (flatL mods n e)
      | none => []) ++ m.defs

/-- The names a module with no instances exports: its own but the
`LOCAL` ones, and those the modules it extends export. -/
def expL (mods : List Module) : Nat → Module → List String
  | 0, _ => []
  | n + 1, m => (m.defs.map (·.1)).filter (!m.locals.contains ·) ++ m.extends_.flatMap (fun x =>
      match mods.find? (·.name == x) with
      | some e => expL mods n e
      | none => [])

/-- What the modules `m` extends export. -/
def extVis (mods : List Module) (n : Nat) (m : Module) : List String :=
  m.extends_.flatMap fun x => match mods.find? (·.name == x) with
    | some e => expL mods n e
    | none => []

/-- What the modules `m` extends flatten to, each hidden. -/
def extPart (mods : List Module) (n : Nat) (m : Module) (x : String) : List (String × List String × Expr) :=
  match mods.find? (·.name == x) with
  | some e => hideDefs e (flatL mods n e)
  | none => []

/-- Whether each definition of each part `m`'s extended modules flatten
to mentions, of the names they define, only its part's. -/
def partsOk? (mods : List Module) (n : Nat) (m : Module) : Bool :=
  let N := (m.extends_.flatMap (extPart mods n m)).map (·.1)
  m.extends_.all fun x => (extPart mods n m x).all fun q =>
    N.all fun z => !mentions? z q.2.2 || ((extPart mods n m x).map (·.1)).contains z

/-- Whether each of `m`'s own definitions mentions, of the names the
modules it extends define, only those they export. -/
def ownOk? (mods : List Module) (n : Nat) (m : Module) : Bool :=
  let N := (m.extends_.flatMap (extPart mods n m)).map (·.1)
  m.defs.all fun q => N.all fun z => !mentions? z q.2.2 || (extVis mods n m).contains z

/-- Whether renaming `e`'s `LOCAL` names in `D` apart renames nothing a
definition binds, nor makes a name one already uses. -/
def hideOk? (e : Module) (D : List (String × List String × Expr)) : Bool :=
  let names := D.map (·.1)
  let images := D.map (hideName e ·.1)
  let clash (s : String) := names.contains s || images.contains s
  e.locals.isEmpty || (decide images.Nodup && ["@", "$self", "$any", "SelectSeq"].all (!clash ·) &&
    D.all (fun q => (q.2.2.binders ++ q.2.1).all (!clash ·)) &&
    images.all fun w => names.contains w || D.all fun q => !mentions? w q.2.2)

theorem hideDefs_eq (e : Module) (D : List (String × List String × Expr)) :
    hideDefs e D = D.map fun (d, ps, b) => (hideName e d, ps, b.rename (fun x =>
      if !e.locals.contains x then none else some fun
        | some args => .op s!"{e.name}${x}" args
        | none => .name s!"{e.name}${x}") ps) := rfl

theorem hideDefs_names (e : Module) (D : List (String × List String × Expr)) :
    (hideDefs e D).map (·.1) = D.map (hideName e ·.1) := by
  rw [hideDefs_eq, List.map_map]; rfl

theorem hideDefs_mem_names {e : Module} {D : List (String × List String × Expr)} {x : String}
    (h : x ∈ D.map (·.1)) (hl : x ∉ e.locals) : x ∈ (hideDefs e D).map (·.1) := by
  rw [hideDefs_names]
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h
  exact List.mem_map.2 ⟨q, hq, by simp [hideName, List.contains_iff_mem, hl]⟩

theorem hideDefs_nil {e : Module} (h : e.locals = []) (D : List (String × List String × Expr)) : hideDefs e D = D :=
  (hideLocals_plain (n := { e with defs := D }) h).1

end Manyanlib.Ref

namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref
variable {U : Type _} {M : Model U}

omit M in
theorem extAll_mem {g : _root_.String → _root_.String} {z : _root_.String} :
    ∀ {r} {l : List (_root_.String × List _root_.String × Expr)}, (l.map (·.1)).Nodup → z ∈ l.map (·.1) →
      (∀ q ∈ l, r q.1 = none) → extAll g r l z = some (g z)
  | _, [], _, hz, _ => by cases hz
  | r, (x, _, _) :: l, hn, hz, hr => by
    rw [extAll]
    have hn' := List.nodup_cons.1 hn
    by_cases hzx : z = x
    · subst hzx
      rw [extAll_not hn'.1]
      simp [extR]
    · refine extAll_mem hn'.2 (by simpa [hzx] using hz) fun q hq => ?_
      have hqx : q.1 ≠ x := fun e => hn'.1 (e ▸ List.mem_map.2 ⟨q, hq, rfl⟩)
      simp [extR, hqx, hr q (.tail _ hq)]

omit M in
/-- Each name of `D` renamed by `hideName`, the rest not. -/
theorem extAll_hide {e : Module} {D : List (_root_.String × List _root_.String × Expr)} (hn : (D.map (·.1)).Nodup)
    (z : _root_.String) :
    extAll (hideName e) (fun _ => none) D z = if z ∈ D.map (·.1) then some (hideName e z) else none := by
  split
  · exact extAll_mem hn (by assumption) fun _ _ => rfl
  · exact extAll_not (by assumption)

omit M in
theorem untouched_hide {e : Module} {D : List (_root_.String × List _root_.String × Expr)} (hn : (D.map (·.1)).Nodup)
    {S : List _root_.String} (hS : ∀ s ∈ S, s ∉ D.map (·.1) ∧ s ∉ D.map (hideName e ·.1)) :
    Untouched (extAll (hideName e) (fun _ => none) D) S := by
  refine ⟨fun y hy => ?_, fun x x' hr hm => ?_⟩
  · rw [extAll_hide hn, if_neg (hS y hy).1]
  · rw [extAll_hide hn] at hr
    split at hr
    · next hx =>
      cases hr
      exact (hS _ hm).2 (by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
        exact List.mem_map.2 ⟨q, hq, rfl⟩)
    · cases hr

omit M in
theorem nodup_map_inj {α β} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup → ∀ {a b}, a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, ha, _, _ => by cases ha
  | c :: l, h, a, b, ha, hb, e => by
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 ha with ha' | ha' <;> rcases List.mem_cons.1 hb with hb' | hb'
    · rw [ha', hb']
    · subst ha'; exact absurd (e ▸ List.mem_map_of_mem hb') h.1
    · subst hb'; exact absurd (e.symm ▸ List.mem_map_of_mem ha') h.1
    · exact nodup_map_inj h.2 ha' hb' e

omit M in
theorem hideOk?_sound {e : Module} {D : List (_root_.String × List _root_.String × Expr)} (h : hideOk? e D = true)
    (he : e.locals ≠ []) :
    (D.map (hideName e ·.1)).Nodup ∧
    (∀ s ∈ ["@", "$self", "$any", "SelectSeq"], ¬ (s ∈ D.map (·.1) ∨ s ∈ D.map (hideName e ·.1))) ∧
    (∀ q ∈ D, ∀ s ∈ q.2.2.binders ++ q.2.1, ¬ (s ∈ D.map (·.1) ∨ s ∈ D.map (hideName e ·.1))) ∧
    ∀ w ∈ D.map (hideName e ·.1), w ∈ D.map (·.1) ∨ ∀ q ∈ D, mentions? w q.2.2 = false := by
  unfold hideOk? at h
  have he' : e.locals.isEmpty = false := by simpa using he
  rw [he', Bool.false_or] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true', Bool.or_eq_true,
    Bool.or_eq_false_iff, List.contains_iff_mem] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, fun s hs => ?_, fun q hq s hs => ?_, fun w hw => ?_⟩
  · have := h2 s hs
    rintro (h | h)
    · exact absurd (List.contains_iff_mem.2 h) (by rw [this.1]; simp)
    · exact absurd (List.contains_iff_mem.2 h) (by rw [this.2]; simp)
  · have := h3 q hq s hs
    rintro (h | h)
    · exact absurd (List.contains_iff_mem.2 h) (by rw [this.1]; simp)
    · exact absurd (List.contains_iff_mem.2 h) (by rw [this.2]; simp)
  · rcases h4 w hw with h | h
    · exact .inl (by simpa using h)
    · exact .inr h

/-- Where `hideOk?` holds, `e`'s `LOCAL` names hidden in the definitions
`D`, each other name of them means what it did. -/
theorem hide_lookup {e : Module} {D : List (_root_.String × List _root_.String × Expr)} (hok : hideOk? e D = true)
    (hn : (D.map (·.1)).Nodup) (hl : Later D) (hloc : ∀ x ∈ e.locals, x ∈ D.map (·.1)) (ρ : Scope U)
    {y : _root_.String} (hy : y ∈ D.map (·.1)) (hyl : y ∉ e.locals) :
    (M.scopeOf ρ (hideDefs e D)).lookup y = (M.scopeOf ρ D).lookup y := by
  by_cases he : e.locals = []
  · rw [hideDefs_nil he]
  obtain ⟨hinj, hc, hb, him⟩ := hideOk?_sound hok he
  let R := extAll (hideName e) (fun _ => none) D
  have hS : ∀ S : List _root_.String, (∀ s ∈ S, ¬ (s ∈ D.map (·.1) ∨ s ∈ D.map (hideName e ·.1))) → Untouched R S :=
    fun S h => untouched_hide hn fun s hs => not_or.1 (h s hs)
  have hren := scopeOf_rename (M := M) (hideName e) D (fun _ => none) ρ ρ
    ⟨fun _ _ _ => rfl, fun _ _ h => by cases h⟩ hn (fun _ _ => rfl) (fun _ _ _ h => by cases h)
    (fun q hq q' hq' h => by
      rw [nodup_map_inj hinj hq hq' h])
    hl (hS _ fun s hs => by simpa using hc s hs)
    (fun q hq => ⟨hS _ fun s hs => by simpa using hb q hq s (List.mem_append_left _ hs),
      hS _ fun s hs => by simpa using hb q hq s (List.mem_append_right _ hs),
      fun z hz hzn w hw => by
        rw [extAll_hide hn] at hzn hw
        split at hzn
        · cases hzn
        · next hzD =>
          split at hw
          · next hwD =>
            cases hw
            have := him (hideName e w) (List.mem_map.2 (by
              obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hwD
              exact ⟨q', hq', rfl⟩))
            rcases this with h | h
            · exact hzD h
            · exact absurd (mentions?_complete hz) (by rw [h q hq]; simp)
          · cases hw⟩)
  have hyR : R y = some y := by
    show extAll _ _ _ _ = _
    rw [extAll_hide hn, if_pos hy]
    simp [hideName, List.contains_iff_mem, hyl]
  have key := (hren.2 y y hyR).1
  rw [← key]
  congr 2
  rw [hideDefs_eq]
  refine List.map_congr_left fun ⟨d, ps, b⟩ hq => ?_
  simp only
  congr 2
  refine rename_congr b ps fun z _ hz a => ?_
  simp only [renameAct, renamer, R]
  rw [extAll_hide hn]
  by_cases hzD : z ∈ D.map (·.1)
  · rw [if_pos hzD]
    by_cases hzl : z ∈ e.locals
    · have hc : e.locals.contains z = true := List.contains_iff_mem.2 hzl
      simp only [hideName, hc, if_true, Bool.not_true, Option.map_some]
      cases a <;> rfl
    · have hc : e.locals.contains z = false := by simpa [List.contains_iff_mem] using hzl
      simp only [hideName, hc, Bool.false_eq_true, if_false, Bool.not_false, if_true, Option.map_some]
      cases a <;> rfl
  · rw [if_neg hzD]
    have hzl : z ∉ e.locals := fun h => hzD (hloc z h)
    simp [List.contains_iff_mem, hzl]

omit M in
/-- A module with no instances and no `$capture`, nor any module it
extends, each flattening to definitions named once, none mentioning one
after it, the modules it extends as `partsOk?` and its own definitions
as `ownOk?` takes them, its `LOCAL` names its definitions', hidden as
`hideOk?` takes it, within `n` levels. -/
def PlainL (mods : List Module) : _root_.Nat → Module → Prop
  | 0, _ => False
  | n + 1, m => (∀ i ∈ m.instances, mods.find? (·.name == i.module) = none) ∧
      (∀ q ∈ m.defs, "$capture" ∉ q.2.2.uses) ∧
      ((flatL mods (n + 1) m).map (·.1)).Nodup ∧ Later (flatL mods (n + 1) m) ∧
      (∀ x ∈ m.locals, x ∈ m.defs.map (·.1)) ∧ partsOk? mods n m = true ∧ ownOk? mods n m = true ∧
      hideOk? m (flatL mods (n + 1) m) = true ∧
      ∀ x ∈ m.extends_, ∀ e, mods.find? (·.name == x) = some e → PlainL mods n e

omit M in
theorem forIn_defsN {ε} {xs : List _root_.String} {body : _root_.String → Module → Except ε (ForInStep Module)}
    {D : _root_.String → List (_root_.String × List _root_.String × Expr)}
    (hb : ∀ x ∈ xs, ∀ s r, body x s = .ok r → ∃ s', r = .yield s' ∧ s'.defs = s.defs ++ D x ∧ s'.locals = s.locals ∧
      s'.name = s.name) :
    ∀ {s out}, forIn xs s body = .ok out → out.defs = s.defs ++ xs.flatMap D ∧ out.locals = s.locals ∧
      out.name = s.name := by
  induction xs with
  | nil => intro s out h; cases h; simp
  | cons x xs ih =>
    intro s out h
    rw [List.forIn_cons] at h
    cases hx : body x s with
    | error => rw [hx] at h; cases h
    | ok r =>
      rw [hx] at h
      obtain ⟨s', rfl, hd, hl, hn⟩ := hb x (List.mem_cons_self) s r hx
      obtain ⟨hd', hl', hn'⟩ := ih (fun y hy => hb y (List.mem_cons_of_mem _ hy)) h
      rw [hd', hd, hl', hl, hn', hn, List.flatMap_cons, List.append_assoc]
      exact ⟨rfl, rfl, rfl⟩

omit M in
theorem flatten_plainL {mods : List Module} : ∀ {n m fm}, PlainL mods n m → flattenParts mods m [] n false = .ok fm →
    fm.defs = flatL mods n m ∧ fm.locals = m.locals ∧ fm.name = m.name
  | 0, _, _, h, _ => h.elim
  | n + 1, m, fm, ⟨hi, hc, _, _, _, _, _, _, he⟩, h => by
    unfold flattenParts at h
    simp only [List.forIn_nil, pure, Except.pure, ↓reduceIte, Bool.false_eq_true] at h
    obtain ⟨_, -, h⟩ := ok_bind h
    obtain ⟨out, hf, h⟩ := ok_bind h
    obtain ⟨sh, hsh, h⟩ := ok_bind h
    cases hsh
    simp only [Module.renameOwn_nil] at h
    obtain ⟨out', ho, h⟩ := ok_bind h
    cases forIn_keep (fun i hi' s r hr => by
      simp only [hi i hi'] at hr
      split at hr
      · cases hr; rfl
      · split at hr <;> cases hr) ho
    obtain ⟨_, -, h⟩ := ok_bind h
    obtain ⟨adds, hadds, h⟩ := ok_bind h
    cases h
    have hnone := mapM_ok_eq (g := fun _ => (0, [])) (fun i hi' r hr => by
      simp only [hi i hi'] at hr
      cases hr; rfl) hadds
    obtain ⟨hd, hl', hn'⟩ := forIn_defsN (D := fun x => match mods.find? (·.name == x) with
      | some e => hideDefs e (flatL mods n e)
      | none => []) (fun x hx s r hr => by
        split at hr
        · next e hfind =>
          obtain ⟨fe, hfe, hr⟩ := ok_bind hr
          cases hr
          obtain ⟨d1, l1, n1⟩ := flatten_plainL (he x hx e hfind) hfe
          refine ⟨_, rfl, ?_, rfl, rfl⟩
          simp only [hfind, hideDefs, hideLocals, d1, l1, n1]
        · next hnone =>
          cases hr
          refine ⟨_, rfl, ?_, rfl, rfl⟩
          split
          · next e hfind => exact absurd hfind (hnone e)
          · simp) hf
    refine ⟨?_, by simpa using hl', by simpa using hn'⟩
    simp only at hd ⊢
    rw [interleave_none (fun a ha => by rw [hnone] at ha; obtain ⟨_, _, rfl⟩ := List.mem_map.1 ha; rfl),
      hd, flatL, List.nil_append]
    congr 1
    rw [List.map_map]
    conv => rhs; rw [← List.map_id m.defs]
    apply List.map_congr_left
    intro ⟨d, ps, e⟩ hq
    dsimp only [Function.comp_apply, id]
    simp only [List.contains_nil, Bool.not_false, ↓reduceIte]
    congr 2
    exact Expr.rename_self _ e [] fun y hy _ => by
      have : y ≠ "$capture" := fun h => hc _ hq (h ▸ hy)
      simp [this]

omit M in
theorem flatL_succ (mods : List Module) (n : _root_.Nat) (m : Module) :
    flatL mods (n + 1) m = m.extends_.flatMap (extPart mods n m) ++ m.defs := rfl

omit M in
/-- What `hide_lookup` takes of a module `PlainL` holds of. -/
theorem PlainL.hide {mods : List Module} : ∀ {n m}, PlainL mods n m →
    hideOk? m (flatL mods n m) = true ∧ ((flatL mods n m).map (·.1)).Nodup ∧ Later (flatL mods n m) ∧
      ∀ x ∈ m.locals, x ∈ (flatL mods n m).map (·.1)
  | 0, _, h => h.elim
  | _ + 1, m, ⟨_, _, hn, hl, hloc, _, _, hok, _⟩ => ⟨hok, hn, hl, fun x hx => by
      rw [flatL_succ, List.map_append]; exact List.mem_append_right _ (hloc x hx)⟩

omit M in
/-- A module with no instances, nor any it extends, flattened. -/
theorem unitsFlat_plainL {mods : List Module} : ∀ {n : _root_.Nat} {m : Module}, PlainL mods n m → UnitsFlat mods n m
  | 0, _, h => h.elim
  | n + 1, m, ⟨hi, _, _, hl, _, _, _, _, he⟩ => by
    have hd : Later m.defs := Later.right (by rw [flatL_succ] at hl; exact hl)
    refine ⟨fun pre u post e => ?_, fun q hq => ?_, fun x hx e' hf => unitsFlat_plainL (he x hx e' hf), fun i hi' => ?_⟩
    · intro y hy
      rcases u with q | i
      · have e' := congrArg (List.filterMap Sum.getLeft?) e
        rw [units_getLeft, List.filterMap_append, List.filterMap_cons, Sum.getLeft?_inl] at e'
        rw [flatMap_unitNames] at hy
        exact (hd _ q _ e').1 y hy
      · simp [unitMentions, hi i (units_inr (by rw [e]; simp))]
    · obtain ⟨pre, post, e⟩ := List.mem_iff_append.1 (units_inl hq)
      exact (hd pre q post e).2
    · intro N hN
      rw [hi i (units_inr hi')] at hN
      cases hN

/-- The entries a module with no instances defines: its own, flagged
whether it exports them, then what the modules it extends export. -/
theorem definedSeq_own {mods : List Module} {n : _root_.Nat} {m : Module}
    (hi : ∀ i ∈ m.instances, mods.find? (·.name == i.module) = none) (σ : Scope U) :
    ∃ own : List (Bool × _root_.String × Meaning U), M.definedSeq mods (n + 1) m σ = own ++ (M.extOf mods n m σ).map ((true, ·)) ∧
      (∀ q ∈ own, q.1 = !m.locals.contains q.2.1) ∧ ∀ y, y ∈ own.map (·.2.1) ↔ y ∈ m.defs.map (·.1) := by
  have key : ∀ own : List (Bool × _root_.String × Meaning U),
      M.definedSeq mods (n + 1) m σ = own ++ (M.extOf mods n m σ).map ((true, ·)) →
      own.map (·.2.1) = (m.defs.map (·.1)).reverse := by
    intro own hown
    have e1 := congrArg (List.map (·.1)) (defined_succ_plain (M := M) (mods := mods) (n := n) hi σ)
    rw [hown] at e1
    have e2 : own.map (·.2.1) ++ ((M.extOf mods n m σ).map (·.1) ++ σ.map (·.1)) =
        (m.defs.map (·.1)).reverse ++ ((M.extOf mods n m σ).map (·.1) ++ σ.map (·.1)) := by
      simpa [Function.comp_def, List.append_assoc, scopeOf_names] using e1
    exact List.append_cancel_right e2
  refine ⟨_, definedSeq_units hi σ, ?_, fun y => by rw [key _ (definedSeq_units hi σ)]; simp⟩
  refine foldl_inv (fun q : Bool × _root_.String × Meaning U => q.1 = !m.locals.contains q.2.1) _ []
    (fun out u hu hout q hq => ?_) (by simp)
  obtain ⟨⟨x, ps, d⟩, -, rfl⟩ := List.mem_map.1 hu
  rcases List.mem_cons.1 hq with rfl | hq
  · rfl
  · exact hout q hq

/-- What a module with no instances, nor any it extends, exports. -/
theorem names_filter {mods : List Module} {σ : Scope U} : ∀ {n m}, PlainL mods n m →
    ∀ y, y ∈ ((M.definedSeq mods n m σ).filter (·.1)).map (·.2.1) ↔ y ∈ expL mods n m
  | 0, _, h => h.elim
  | n + 1, m, ⟨hi, _, _, _, _, _, _, _, he⟩ => fun y => by
    obtain ⟨own, hd, hfl, hnm⟩ := definedSeq_own (M := M) (n := n) hi σ
    have ht : ((M.extOf mods n m σ).map ((true, ·))).filter (·.1) = (M.extOf mods n m σ).map ((true, ·)) :=
      List.filter_eq_self.2 fun q hq => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 hq; rfl
    rw [hd, List.filter_append, ht, List.map_append, List.mem_append, expL, List.mem_append]
    refine or_congr ?_ ?_
    · rw [List.mem_filter]
      constructor
      · intro h
        obtain ⟨q, hq', rfl⟩ := List.mem_map.1 h
        obtain ⟨hq, h1⟩ := List.mem_filter.1 hq'
        refine ⟨(hnm q.2.1).1 (List.mem_map_of_mem hq), ?_⟩
        rw [hfl q hq] at h1; exact h1
      · rintro ⟨hy, h1⟩
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ((hnm y).2 hy)
        exact List.mem_map.2 ⟨q, List.mem_filter.2 ⟨hq, by rw [hfl q hq]; exact h1⟩, rfl⟩
    · rw [List.map_map]
      show y ∈ (M.extOf mods n m σ).map (·.1) ↔ _
      unfold extOf extWith
      rw [foldl_append (fun x => match mods.find? (·.name == x) with
        | some e => ((M.definedSeq mods n e σ).filter (·.1)).map (·.2)
        | none => []) (fun ρ x => by cases mods.find? (·.name == x) <;> simp) y]
      simp only [List.map_nil, List.not_mem_nil, false_or, List.mem_flatMap]
      refine exists_congr fun x => and_congr_right fun hx => ?_
      cases hf : mods.find? (·.name == x) with
      | none => simp
      | some e =>
        dsimp only
        rw [List.map_map]
        exact names_filter (he x hx e hf) y

omit M in
theorem expL_sub {mods : List Module} : ∀ {n m}, PlainL mods n m → ∀ y ∈ expL mods n m,
    y ∈ (flatL mods n m).map (·.1) ∧ y ∉ m.locals
  | 0, _, h => h.elim
  | n + 1, m, ⟨_, _, hn, _, hloc, _, _, _, he⟩ => fun y hy => by
    rw [flatL_succ, List.map_append] at hn ⊢
    have hdis := (List.nodup_append.1 hn).2.2
    rw [expL, List.mem_append] at hy
    rcases hy with hy | hy
    · obtain ⟨hy, hl⟩ := List.mem_filter.1 hy
      exact ⟨List.mem_append_right _ hy, by simpa [List.contains_iff_mem] using hl⟩
    · obtain ⟨x, hx, hy⟩ := List.mem_flatMap.1 hy
      cases hf : mods.find? (·.name == x) with
      | none => rw [hf] at hy; cases hy
      | some e =>
        rw [hf] at hy
        obtain ⟨h1, h2⟩ := expL_sub (he x hx e hf) y hy
        have hE : y ∈ (m.extends_.flatMap (extPart mods n m)).map (·.1) := by
          rw [List.map_flatMap]
          refine List.mem_flatMap.2 ⟨x, hx, ?_⟩
          rw [extPart, hf, hideDefs_names]
          obtain ⟨q, hq, e'⟩ := List.mem_map.1 h1
          exact List.mem_map.2 ⟨q, hq, by rw [e']; simp [hideName, List.contains_iff_mem, h2]⟩
        exact ⟨List.mem_append_left _ hE, fun hl => hdis y hE y (hloc y hl) rfl⟩

/-- Of a module with no instances, each entry of a name not `LOCAL` it exports. -/
theorem definedSeq_flag {mods : List Module} {σ : Scope U} {y : _root_.String} : ∀ {n m}, PlainL mods n m →
    y ∉ m.locals → ∀ q ∈ M.definedSeq mods n m σ, q.2.1 = y → q.1 = true
  | 0, _, h, _, q, hq, _ => by simp [definedSeq] at hq
  | n + 1, m, ⟨hi, _⟩, hy, q, hq, e => by
    obtain ⟨own, hd, hfl, -⟩ := definedSeq_own (M := M) (n := n) hi σ
    rw [hd, List.mem_append] at hq
    rcases hq with hq | hq
    · rw [hfl q hq, e]; simpa [List.contains_iff_mem] using hy
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hq; rfl

omit M in
theorem lookup_filter_true {α} {y : _root_.String} : ∀ {l : List (Bool × _root_.String × α)},
    (∀ q ∈ l, q.2.1 = y → q.1 = true) → ((l.filter (·.1)).map (·.2)).lookup y = (l.map (·.2)).lookup y
  | [], _ => rfl
  | q :: l, h => by
    by_cases hq : q.2.1 = y
    · rw [List.filter_cons_of_pos (by simpa using h q (.head _) hq)]
      simp [List.lookup, hq]
    · have ih := lookup_filter_true (l := l) fun q' hq' => h q' (.tail _ hq')
      by_cases hb : q.1 = true
      · rw [List.filter_cons_of_pos (by simpa using hb)]
        simp only [List.map_cons, List.lookup, beq_false_of_ne (Ne.symm hq)]
        exact ih
      · rw [List.filter_cons_of_neg (by simpa using hb)]
        simp only [List.map_cons, List.lookup, beq_false_of_ne (Ne.symm hq)]
        exact ih

omit M in
theorem foldl_append_eq {α γ : Type _} (G : α → List γ) : ∀ (xs : List α) (acc : List γ),
    xs.foldl (fun ρ x => ρ ++ G x) acc = acc ++ xs.flatMap G
  | [], acc => by simp
  | x :: xs, acc => by rw [List.foldl_cons, foldl_append_eq G xs, List.flatMap_cons, List.append_assoc]


/-- What the modules `m` extends flatten to, each with its `LOCAL` names
hidden, gives each name but those hidden the meaning the draft does,
where each of them flattens to what it means (`hFL`). -/
theorem ext_step {mods : List Module} {n : _root_.Nat} {m : Module} {σ : Scope U}
    (hp : ∀ x ∈ m.extends_, ∀ e, mods.find? (·.name == x) = some e → PlainL mods n e)
    (hparts : partsOk? mods n m = true) (hnd : ((m.extends_.flatMap (extPart mods n m)).map (·.1)).Nodup)
    (hFL : ∀ x ∈ m.extends_, ∀ e, mods.find? (·.name == x) = some e → ∀ y ∈ expL mods n e,
      (M.scopeOf σ (flatL mods n e)).lookup y = ((M.definedSeq mods n e σ).map (·.2) ++ σ).lookup y)
    (y : _root_.String) (hy : y ∈ extVis mods n m ∨ y ∉ (m.extends_.flatMap (extPart mods n m)).map (·.1)) :
    (M.scopeOf σ (m.extends_.flatMap (extPart mods n m))).lookup y = (M.extOf mods n m σ ++ σ).lookup y := by
  let G : _root_.String → Scope U := fun x => match mods.find? (·.name == x) with
    | some e => ((M.definedSeq mods n e σ).filter (·.1)).map (·.2)
    | none => []
  have hext : M.extOf mods n m σ = m.extends_.flatMap G := by
    unfold extOf extWith
    rw [show m.extends_.flatMap G = [] ++ m.extends_.flatMap G from rfl, ← foldl_append_eq G]
    congr 1; funext ρ x; cases hf : mods.find? (·.name == x) <;> simp [G, hf]
  -- each extended module exports names its part defines
  have hG : ∀ x ∈ m.extends_, ∀ z ∈ (G x).map (·.1), z ∈ (extPart mods n m x).map (·.1) := by
    intro x hx z hz
    simp only [G] at hz
    cases hf : mods.find? (·.name == x) with
    | none => rw [hf] at hz; cases hz
    | some e =>
      rw [hf, List.map_map] at hz
      have h1 := (names_filter (hp x hx e hf) z).1 (by simpa [Function.comp_def] using hz)
      obtain ⟨h2, h3⟩ := expL_sub (hp x hx e hf) z h1
      rw [extPart, hf, hideDefs_names]
      obtain ⟨q, hq, e'⟩ := List.mem_map.1 h2
      exact List.mem_map.2 ⟨q, hq, by rw [e']; simp [hideName, List.contains_iff_mem, h3]⟩
  rw [hext]
  rcases hy with hy | hy
  · obtain ⟨x, hx, hy⟩ := List.mem_flatMap.1 hy
    cases hf : mods.find? (·.name == x) with
    | none => rw [hf] at hy; cases hy
    | some e =>
      rw [hf] at hy
      have hpe := hp x hx e hf
      have hyG : y ∈ (G x).map (·.1) := by
        simp only [G, hf, List.map_map]
        simpa [Function.comp_def] using (names_filter (M := M) (σ := σ) hpe y).2 hy
      have hyP := hG x hx y hyG
      obtain ⟨A, B, hAB⟩ := List.append_of_mem hx
      rw [hAB, List.flatMap_append, List.flatMap_cons] at hnd ⊢
      rw [List.map_append, List.map_append] at hnd
      have h1 := List.nodup_append.1 hnd
      have h2 := List.nodup_append.1 h1.2.1
      -- the left side: `x`'s part, alone
      rw [← List.append_assoc, scopeOf_append, scopeOf_lookup (fun h => h2.2.2 y hyP y h rfl), scopeOf_append]
      have hagree := scopeOf_agree (M := M) (fun z => z ∉ (A.flatMap (extPart mods n m)).map (·.1))
        (extPart mods n m x) (ρa := M.scopeOf σ (A.flatMap (extPart mods n m))) (ρb := σ)
        (fun z hz => scopeOf_lookup hz) (fun q hq z hz hzA => by
          simp only [partsOk?, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hparts
          have hzN : z ∈ (m.extends_.flatMap (extPart mods n m)).map (·.1) := by
            rw [hAB, List.flatMap_append, List.map_append]; exact List.mem_append_left _ hzA
          rcases hparts x hx q hq z hzN with h | h
          · exact absurd (mentions?_complete hz) (by rw [h]; simp)
          · exact h1.2.2 z hzA z (List.mem_append_left _ h) rfl) y (fun h => h1.2.2 y h y (List.mem_append_left _ hyP) rfl)
      rw [hagree]
      have ⟨hok, hn, hl, hloc⟩ := hpe.hide
      obtain ⟨hyF, hyl⟩ := expL_sub hpe y hy
      rw [extPart, hf, hide_lookup hok hn hl hloc σ hyF hyl, hFL x hx e hf y hy]
      have hyD : y ∈ (M.definedSeq mods n e σ).map (·.2.1) := by
        have := (names_filter (M := M) (σ := σ) hpe y).2 hy
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 this
        exact List.mem_map_of_mem (List.mem_filter.1 hq).1
      rw [lookup_app_mem (by rw [List.map_map]; exact hyD), ← lookup_filter_true (definedSeq_flag hpe hyl)]
      -- the right side: `x`'s exports
      rw [List.flatMap_append, List.flatMap_cons, List.append_assoc, List.append_assoc,
        lookup_app_not (fun h => by
          rw [List.map_flatMap] at h
          obtain ⟨x', hx', h'⟩ := List.mem_flatMap.1 h
          have := hG x' (by rw [hAB]; exact List.mem_append_left _ hx') y h'
          exact h1.2.2 y (by rw [List.map_flatMap]; exact List.mem_flatMap.2 ⟨x', hx', this⟩) y
            (List.mem_append_left _ hyP) rfl),
        lookup_app_mem hyG]
      simp only [G, hf]
  · rw [scopeOf_lookup hy, lookup_app_not fun h => by
      rw [List.map_flatMap] at h
      obtain ⟨x, hx, h'⟩ := List.mem_flatMap.1 h
      exact hy (by rw [List.map_flatMap]; exact List.mem_flatMap.2 ⟨x, hx, hG x hx y h'⟩)]

/-- A module with no instances, nor any it extends, flattened with each
extended module's `LOCAL` names hidden: each name it exports means what
it does as written. -/
theorem flat_lookupL {mods : List Module} {σ : Scope U} : ∀ {n m}, PlainL mods n m → ∀ y ∈ expL mods n m,
    (M.scopeOf σ (flatL mods n m)).lookup y = ((M.definedSeq mods n m σ).map (·.2) ++ σ).lookup y
  | 0, _, h => h.elim
  | n + 1, m, hpm => by
    have ⟨hi, _, hn, _, _, hparts, hown, _, he⟩ := hpm
    intro y hy
    rw [flatL_succ] at hn ⊢
    rw [defined_succ_plain hi, scopeOf_append]
    have hdis := (List.nodup_append.1 (List.map_append ▸ hn)).2.2
    let S : _root_.String → Prop := fun z => z ∈ extVis mods n m ∨ z ∉ (m.extends_.flatMap (extPart mods n m)).map (·.1)
    refine scopeOf_agree (M := M) S m.defs (fun z hz => ext_step he hparts (List.nodup_append.1 (List.map_append ▸ hn)).1
      (fun x hx e hf => flat_lookupL (he x hx e hf)) z hz) (fun q hq z hz => ?_) y ?_
    · by_cases hzE : z ∈ (m.extends_.flatMap (extPart mods n m)).map (·.1)
      · simp only [ownOk?, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hown
        rcases hown q hq z hzE with h | h
        · exact absurd (mentions?_complete hz) (by rw [h]; simp)
        · exact .inl h
      · exact .inr hzE
    · rw [expL, List.mem_append] at hy
      rcases hy with hy | hy
      · exact .inr fun h => hdis y h y (List.mem_filter.1 hy).1 rfl
      · exact .inl hy

/-- And names only what its flattening does, none hidden. -/
theorem ext_namesL {mods : List Module} {n : _root_.Nat} {m : Module} {σ : Scope U}
    (hp : ∀ x ∈ m.extends_, ∀ e, mods.find? (·.name == x) = some e → PlainL mods n e) (y : _root_.String)
    (hy : y ∈ (M.extOf mods n m σ).map (·.1)) :
    y ∈ (m.extends_.flatMap (extPart mods n m)).map (·.1) ∧ y ∈ extVis mods n m := by
  unfold extOf extWith at hy
  rw [foldl_append (fun x => match mods.find? (·.name == x) with
    | some e => ((M.definedSeq mods n e σ).filter (·.1)).map (·.2)
    | none => []) (fun ρ x => by cases mods.find? (·.name == x) <;> simp) y] at hy
  simp only [List.map_nil, List.not_mem_nil, false_or] at hy
  obtain ⟨x, hx, hy⟩ := hy
  cases hf : mods.find? (·.name == x) with
  | none => rw [hf] at hy; cases hy
  | some e =>
    rw [hf, List.map_map] at hy
    have h1 := (names_filter (hp x hx e hf) y).1 (by simpa [Function.comp_def] using hy)
    obtain ⟨h2, h3⟩ := expL_sub (hp x hx e hf) y h1
    refine ⟨?_, List.mem_flatMap.2 ⟨x, hx, by rw [hf]; exact h1⟩⟩
    rw [List.map_flatMap]
    refine List.mem_flatMap.2 ⟨x, hx, ?_⟩
    rw [extPart, hf, hideDefs_names]
    obtain ⟨q, hq, e'⟩ := List.mem_map.1 h2
    exact List.mem_map.2 ⟨q, hq, by rw [e']; simp [hideName, List.contains_iff_mem, h3]⟩

/-- Where each module `m` extends is as `PlainL` takes it, the scope its
flattening makes and the draft's agree on each name but those hidden. -/
theorem ext_lookupL {mods : List Module} {n : _root_.Nat} {m : Module} {σ : Scope U}
    (hp : ∀ x ∈ m.extends_, ∀ e, mods.find? (·.name == x) = some e → PlainL mods n e)
    (hparts : partsOk? mods n m = true) (hnd : ((m.extends_.flatMap (extPart mods n m)).map (·.1)).Nodup)
    (y : _root_.String) (hy : y ∈ extVis mods n m ∨ y ∉ (m.extends_.flatMap (extPart mods n m)).map (·.1)) :
    (M.scopeOf σ (m.extends_.flatMap (extPart mods n m))).lookup y = (M.extOf mods n m σ ++ σ).lookup y :=
  ext_step hp hparts hnd (fun x hx e hf => flat_lookupL (hp x hx e hf)) y hy

end Manyanlib.Ref.Spec.Model
