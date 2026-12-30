import Manyanlib.Ref.Spec.Sequential

/-!
# Flattening, against what a module means

`ref` reads a module flattened (`flattenParts`): the definitions of the
modules it extends and instantiates written into one list, renamed
(`Expr.rename`). These are the steps to proving that list means what
the module does as written (`Manyanlib/Ref/Spec/Instance.lean`).
-/

namespace Manyanlib.Ref

/-! ## Without the static checks

The static checks of `flattenParts` reject a module and change no
definition: where it flattens a module, it flattens it so without them
(`flattenParts_unchecked`). The theorems below are of the flattening
without them, which the kernel can compute. -/

/-- `y` succeeds as `x` does, where `x` does. -/
def OkLe {ε α : Type} (x y : Except ε α) : Prop := ∀ a, x = .ok a → y = .ok a

theorem okLe_refl {ε α : Type} (x : Except ε α) : OkLe x x := fun _ h => h

theorem okLe_bind {ε α β : Type} {x y : Except ε α} {f g : α → Except ε β} (hx : OkLe x y)
    (hf : ∀ a, OkLe (f a) (g a)) : OkLe (x >>= f) (y >>= g) := fun b h => by
  cases hxa : x with
  | error e => rw [hxa] at h; cases h
  | ok a =>
    rw [hxa] at h
    rw [hx a hxa]
    exact hf a b h

/-- A check before: what it does not reject. -/
theorem okLe_bind_l {ε β : Type} {c : Except ε Unit} {f : Unit → Except ε β} {y : Except ε β}
    (h : OkLe (f ()) y) : OkLe (c >>= f) y := fun b hb => by
  cases hc : c with
  | error e => rw [hc] at hb; cases hb
  | ok u => rw [hc] at hb; exact h b hb

theorem okLe_forIn {ε σ γ : Type} {xs : List γ} {b1 b2 : γ → σ → Except ε (ForInStep σ)}
    (h : ∀ x s, OkLe (b1 x s) (b2 x s)) : ∀ s, OkLe (forIn xs s b1) (forIn xs s b2) := by
  induction xs with
  | nil => intro s; exact okLe_refl _
  | cons x xs ih =>
    intro s
    simp only [List.forIn_cons]
    refine okLe_bind (h x s) fun r => ?_
    cases r with
    | done s' => exact okLe_refl _
    | yield s' => exact ih s'

theorem okLe_mapM {ε α β : Type} {xs : List α} {f g : α → Except ε β}
    (h : ∀ x, OkLe (f x) (g x)) : OkLe (xs.mapM f) (xs.mapM g) := by
  induction xs with
  | nil => exact okLe_refl _
  | cons x xs ih =>
    simp only [List.mapM_cons]
    exact okLe_bind (h x) fun a => okLe_bind ih fun _ => okLe_refl _

theorem okLe_unchecked (mods : List Module) (over : List (String × String)) :
    ∀ fuel (m : Module), OkLe (flattenParts mods m over fuel true) (flattenParts mods m over fuel false)
  | 0, m => okLe_refl _
  | fuel + 1, m => by
    have ih := okLe_unchecked mods over fuel
    unfold flattenParts
    simp only [↓reduceIte, Bool.false_eq_true]
    refine okLe_bind_l (okLe_bind_l (okLe_bind_l ?_))
    repeat (first
      | exact ih _
      | exact okLe_refl _
      | (apply okLe_bind; rotate_left; intro)
      | (apply okLe_forIn; intro; intro)
      | (apply okLe_mapM; intro)
      | split
      | apply okLe_bind_l) -- `checkClashes`, which the unchecked side has not

/-- Where `flattenParts` flattens a module, it does so without its static checks. -/
theorem flattenParts_unchecked {mods : List Module} {m fm : Module} {over : List (String × String)} {n : Nat}
    (h : flattenParts mods m over n = .ok fm) : flattenParts mods m over n false = .ok fm :=
  okLe_unchecked mods over n m fm h

/-- `flattenParts_unchecked`, of either. -/
theorem flattenParts_unchecked' {mods : List Module} {m fm : Module} {over : List (String × String)} {n : Nat}
    {chk : Bool} (h : flattenParts mods m over n chk = .ok fm) : flattenParts mods m over n false = .ok fm := by
  cases chk
  · exact h
  · exact flattenParts_unchecked h

theorem flatMap_range_getElem? {α} : ∀ (xs : List α), (List.range xs.length).flatMap (fun j => xs[j]?.toList) = xs
  | [] => rfl
  | x :: xs => by
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    simp only [List.getElem?_cons_zero, Option.toList_some, List.singleton_append,
      List.getElem?_cons_succ]
    rw [flatMap_range_getElem? xs]

theorem interleave_none {α} {adds : List (Nat × List α)} (h : ∀ a ∈ adds, a.2 = []) (xs : List α) :
    interleave adds xs = xs := by
  have e : ∀ j, (adds.filter (·.1 == j)).flatMap (·.2) = [] := fun j =>
    List.flatMap_eq_nil_iff.2 fun a ha => h a ((List.mem_filter.1 ha).1)
  simp only [interleave, e, List.nil_append]
  rw [List.range_succ, List.flatMap_append, flatMap_range_getElem?]
  simp

theorem mem_interleave {α} {adds : List (Nat × List α)} {xs : List α} (h : ∀ a ∈ adds, a.1 ≤ xs.length) (y : α) :
    y ∈ interleave adds xs ↔ y ∈ xs ∨ ∃ a ∈ adds, y ∈ a.2 := by
  simp only [interleave, List.mem_flatMap, List.mem_range, List.mem_append, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨j, -, h' | h'⟩
    · obtain ⟨a, ⟨ha, -⟩, hy⟩ := h'
      exact .inr ⟨a, ha, hy⟩
    · exact .inl (List.mem_of_getElem? (Option.mem_toList.1 h'))
  · rintro (hy | ⟨a, ha, hy⟩)
    · obtain ⟨j, e⟩ := List.getElem?_of_mem hy
      exact ⟨j, by have := (List.getElem?_eq_some_iff.1 e).1; omega, .inr (Option.mem_toList.2 e)⟩
    · exact ⟨a.1, by have := h a ha; omega, .inl ⟨a, ⟨ha, rfl⟩, hy⟩⟩

theorem mapM_ok_eq {α β ε} {f : α → Except ε β} {g : α → β} :
    ∀ {xs : List α} {ys : List β}, (∀ x ∈ xs, ∀ r, f x = .ok r → r = g x) → xs.mapM f = .ok ys → ys = xs.map g
  | [], ys, _, h => by simp [List.mapM_nil, pure, Except.pure] at h; cases h; rfl
  | x :: xs, ys, hf, h => by
    rw [List.mapM_cons] at h
    cases hx : f x with
    | error e => rw [hx] at h; cases h
    | ok r =>
      rw [hx] at h
      cases hxs : xs.mapM f with
      | error e => simp [hxs, bind, Except.bind] at h
      | ok rs =>
        simp only [hxs, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
        subst h
        rw [hf x (.head _) r hx, mapM_ok_eq (fun y hy => hf y (.tail _ hy)) hxs, List.map_cons]

/-- A renaming that renames none of the free names `e` uses leaves it as it is. -/
theorem Expr.rename_self (f : String → Option (Option (List Expr) → Expr)) :
    ∀ (e : Expr) (bound : List String), (∀ x ∈ e.uses, x ∉ bound → f x = none) → e.rename f bound = e
  | .bool _, _, _ | .int _, _, _ | .str _, _, _ => by rw [Expr.rename] <;> simp
  | .name x, bound, h => by
    rw [Expr.rename]
    by_cases hb : x ∈ bound
    · simp [hb]
    · simp [hb, h x (by simp [Expr.uses]) hb]
  | .op o args, bound, h => by
    rw [Expr.rename]
    have ha : args.map (·.rename f bound) = args := by
      conv => rhs; rw [← List.map_id args]
      apply List.map_congr_left
      intro a ha'
      have := List.sizeOf_lt_of_mem ha'
      exact Expr.rename_self f a bound fun x hx => h x (by
        rw [Expr.uses]; exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨a, ha', hx⟩))
    rw [ha]
    by_cases hb : o ∈ bound
    · simp [hb]
    · simp [hb, h o (by rw [Expr.uses]; exact List.mem_cons_self) hb]
  | .bind b x s body, bound, h => by
    rw [Expr.rename, Expr.rename_self f s bound fun y hy => h y (by rw [Expr.uses]; exact List.mem_append_left _ hy),
      Expr.rename_self f body (x :: bound) fun y hy hn => h y (by
        rw [Expr.uses]; exact List.mem_append_right _ (List.mem_filter.2 ⟨hy, by simp at hn ⊢; exact hn.1⟩))
        (fun hb => hn (List.mem_cons_of_mem _ hb))]
  | .lambda ps body, bound, h => by
    rw [Expr.rename, Expr.rename_self f body (ps ++ bound) fun y hy hn => h y (by
        rw [Expr.uses]; exact List.mem_filter.2 ⟨hy, by simp at hn ⊢; exact hn.1⟩)
        (fun hb => hn (List.mem_append_right _ hb))]
  | .record fs, bound, h | .recordSet fs, bound, h => by
    rw [Expr.rename]
    congr 1
    conv => rhs; rw [← List.map_id fs]
    apply List.map_congr_left
    intro ⟨k, e⟩ hm
    have : sizeOf e < sizeOf (k, e) := by simp; omega
    have := List.sizeOf_lt_of_mem hm
    simp only [id]
    rw [Expr.rename_self f e bound fun y hy => h y (by rw [Expr.uses]; exact List.mem_flatMap.2 ⟨(k, e), hm, hy⟩)]
  | .except g us, bound, h => by
    rw [Expr.rename, Expr.rename_self f g bound fun y hy => h y (by rw [Expr.uses]; exact List.mem_append_left _ hy)]
    congr 1
    conv => rhs; rw [← List.map_id us]
    apply List.map_congr_left
    intro ⟨ks, e⟩ hm
    have : sizeOf e < sizeOf (ks, e) := by simp; omega
    have := List.sizeOf_lt_of_mem hm
    have hu : ∀ y, y ∈ ks.flatMap (fun k => k.uses) ++ e.uses → y ∉ bound → f y = none := fun y hy =>
      h y (by rw [Expr.uses]; exact List.mem_append_right _ (List.mem_flatMap.2 ⟨(ks, e), hm, hy⟩))
    simp only [id, Prod.mk.injEq]
    refine ⟨?_, Expr.rename_self f e bound fun y hy => hu y (List.mem_append_right _ hy)⟩
    conv => rhs; rw [← List.map_id ks]
    apply List.map_congr_left
    intro k hk
    have : sizeOf ks < sizeOf (ks, e) := by simp; omega
    have := List.sizeOf_lt_of_mem hk
    exact Expr.rename_self f k bound fun y hy => hu y (List.mem_append_left _ (List.mem_flatMap.2 ⟨k, hk, hy⟩))
  | .letIn x ps d body, bound, h => by
    rw [Expr.rename, Expr.rename_self f d (ps ++ bound) fun y hy hn => h y (by
        rw [Expr.uses]; exact List.mem_append_left _ (List.mem_filter.2 ⟨hy, by simp at hn ⊢; exact hn.1⟩))
        (fun hb => hn (List.mem_append_right _ hb)),
      Expr.rename_self f body (x :: bound) fun y hy hn => h y (by
        rw [Expr.uses]; exact List.mem_append_right _ (List.mem_filter.2 ⟨hy, by simp at hn ⊢; exact hn.1⟩))
        (fun hb => hn (List.mem_cons_of_mem _ hb))]
  | .case arms o, bound, h => by
    have harms : arms.map (fun pe => (pe.1.rename f bound, pe.2.rename f bound)) = arms := by
      conv => rhs; rw [← List.map_id arms]
      apply List.map_congr_left
      intro ⟨a, e⟩ hm
      have : sizeOf a < sizeOf (a, e) := by simp; omega
      have : sizeOf e < sizeOf (a, e) := by simp; omega
      have := List.sizeOf_lt_of_mem hm
      have hu : ∀ y, y ∈ a.uses ++ e.uses → y ∉ bound → f y = none := fun y hy =>
        h y (by rw [Expr.uses]; exact List.mem_append_left _ (List.mem_flatMap.2 ⟨(a, e), hm, hy⟩))
      simp only [id]
      rw [Expr.rename_self f a bound fun y hy => hu y (List.mem_append_left _ hy),
        Expr.rename_self f e bound fun y hy => hu y (List.mem_append_right _ hy)]
    have ho : o.attach.map (fun ⟨e, _⟩ => e.rename f bound) = o := by
      match o, h with
      | none, _ => rfl
      | some e, h =>
        have : sizeOf e < sizeOf (some e) := by simp
        simp only [Option.attach_some, Option.map_some, Option.some.injEq]
        exact Expr.rename_self f e bound fun y hy => h y (by
          rw [Expr.uses]; exact List.mem_append_right _ (by simp [hy]))
    rw [Expr.rename, harms, ho]
termination_by e => sizeOf e
decreasing_by all_goals (simp_wf; first | omega | (simp at *; omega))

/-- Renaming no name leaves a module as it is. -/
theorem Module.renameOwn_nil (k : Module) : k.renameOwn [] = k := by
  have hr : ∀ (e : Expr) (bound : List _root_.String), e.rename (userRen []) bound = e :=
    fun e bound => Expr.rename_self _ e bound fun x _ _ => by simp [userRen]
  cases k
  simp [Module.renameOwn, hr]

/-- A module that instantiates only modules not in `mods` (standard ones,
whose operators are the prelude's) and has no `LOCAL` definitions, nor
any module it extends, and uses `$capture` nowhere, within `n` levels. -/
def Plain (mods : List Module) : Nat → Module → Prop
  | 0, _ => False
  | n + 1, m => (∀ i ∈ m.instances, mods.find? (·.name == i.module) = none) ∧ m.locals = [] ∧ (∀ q ∈ m.defs, "$capture" ∉ q.2.2.uses) ∧
      ∀ x ∈ m.extends_, ∀ e, mods.find? (·.name == x) = some e → Plain mods n e

/-- The definitions a plain module flattens to: those of the modules it
extends, in turn, then its own. -/
def flatPlain (mods : List Module) : Nat → Module → List (String × List String × Expr)
  | 0, _ => []
  | n + 1, m => m.extends_.flatMap (fun x => match mods.find? (·.name == x) with
      | some e => flatPlain mods n e
      | none => []) ++ m.defs

theorem forIn_defs {ε} {xs : List String} {body : String → Module → Except ε (ForInStep Module)}
    {D : String → List (String × List String × Expr)}
    (hb : ∀ x ∈ xs, ∀ s r, body x s = .ok r → ∃ s', r = .yield s' ∧ s'.defs = s.defs ++ D x ∧ s'.locals = s.locals) :
    ∀ {s out}, forIn xs s body = .ok out → out.defs = s.defs ++ xs.flatMap D ∧ out.locals = s.locals := by
  induction xs with
  | nil => intro s out h; cases h; simp
  | cons x xs ih =>
    intro s out h
    rw [List.forIn_cons] at h
    cases hx : body x s with
    | error => rw [hx] at h; cases h
    | ok r =>
      rw [hx] at h
      obtain ⟨s', rfl, hd, hl⟩ := hb x (List.mem_cons_self) s r hx
      obtain ⟨hd', hl'⟩ := ih (fun y hy => hb y (List.mem_cons_of_mem _ hy)) h
      rw [hd', hd, hl', hl, List.flatMap_cons, List.append_assoc]
      exact ⟨rfl, rfl⟩

theorem forIn_keep {ε α σ : Type} {xs : List α} {body : α → σ → Except ε (ForInStep σ)}
    (hb : ∀ x ∈ xs, ∀ s r, body x s = .ok r → r = .yield s) : ∀ {s out}, forIn xs s body = .ok out → out = s := by
  induction xs with
  | nil => intro s out h; cases h; rfl
  | cons x xs ih =>
    intro s out h
    rw [List.forIn_cons] at h
    cases hx : body x s with
    | error => rw [hx] at h; cases h
    | ok r =>
      rw [hx] at h
      cases hb x (List.mem_cons_self) s r hx
      exact ih (fun y hy => hb y (List.mem_cons_of_mem _ hy)) h

theorem hideLocals_plain {n : Module} (h : n.locals = []) : (hideLocals n).defs = n.defs ∧ (hideLocals n).locals = [] := by
  unfold hideLocals
  simp only [h, List.contains_nil, Bool.false_eq_true, ite_false, and_true]
  conv => rhs; rw [← List.map_id n.defs]
  apply List.map_congr_left
  intro ⟨d, ps, e⟩ _
  simp only [id, Prod.mk.injEq, true_and]
  exact Expr.rename_self _ e ps fun x _ _ => by simp

theorem flatten_plain {mods : List Module} : ∀ {n m fm}, Plain mods n m → flattenParts mods m [] n false = .ok fm →
    fm.defs = flatPlain mods n m ∧ fm.locals = []
  | 0, _, _, h, _ => h.elim
  | n + 1, m, fm, ⟨hi, hl, hc, he⟩, h => by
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
    obtain ⟨hd, hl'⟩ := forIn_defs (D := fun x => match mods.find? (·.name == x) with
      | some e => flatPlain mods n e
      | none => []) (fun x hx s r hr => by
        split at hr
        · next e hfind =>
          obtain ⟨fe, hfe, hr⟩ := ok_bind hr
          cases hr
          obtain ⟨d1, l1⟩ := flatten_plain (he x hx e hfind) hfe
          obtain ⟨d2, l2⟩ := hideLocals_plain l1
          refine ⟨_, rfl, ?_, rfl⟩
          simp only [d2, d1, hfind]
        · next hnone =>
          cases hr
          refine ⟨_, rfl, ?_, rfl⟩
          split
          · next e hfind => exact absurd hfind (hnone e)
          · simp) hf
    refine ⟨?_, by simpa [hl] using hl'⟩
    simp only at hd ⊢
    rw [interleave_none (fun a ha => by rw [hnone] at ha; obtain ⟨_, _, rfl⟩ := List.mem_map.1 ha; rfl),
      hd, flatPlain, List.nil_append]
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

end Manyanlib.Ref

namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref
variable {U : Type _} {M : Model U}

/-- A definition means alike in scopes that look up alike the names it
mentions. -/
theorem meaningOf_congr {ρ ρ' : Scope U} {x : _root_.String} {ps : List _root_.String} {d : Expr}
    (h : Agree ρ ρ' d) : M.meaningOf ρ x ps d = M.meaningOf ρ' x ps d := by
  unfold meaningOf
  rw [M.opOf_congr fun l G => den_agree d ((h.cons x _).append l), den_agree d h]

variable (M) in
/-- What the modules `m` extends export, the first first: of a name two
give, the first's (SANY warns, and keeps it). -/
noncomputable def extOf (mods : List Module) (n : _root_.Nat) (m : Module) (σ : Scope U) : Scope U :=
  extWith mods (fun e => M.definedSeq mods n e σ) m

omit M in
theorem units_inr {m : Module} {i : Instance} (h : Sum.inr i ∈ units m) : i ∈ m.instances := by
  unfold units at h
  simp only [List.mem_flatMap, List.mem_append, List.mem_map, List.mem_filter, Option.mem_toList,
    Option.map_eq_some_iff] at h
  obtain ⟨_, _, ⟨_, ⟨hi, _⟩, e⟩ | ⟨_, _, e⟩⟩ := h
  · cases e; exact hi
  · cases e

omit M in
/-- A module's units that are definitions, in turn: its definitions. -/
theorem units_getLeft (m : Module) : (units m).filterMap Sum.getLeft? = m.defs := by
  unfold units
  rw [List.filterMap_flatMap]
  calc _ = (List.range (m.defs.length + 1)).flatMap (fun k => (m.defs[k]?.map id).toList) := by
        congr 1; funext k
        rw [List.filterMap_append, List.filterMap_map]
        cases m.defs[k]? <;> simp [Function.comp_def, Sum.getLeft?]
    _ = m.defs := by rw [range_flatMap m.defs id (m.defs.length + 1), List.take_of_length_le (by simp), List.map_id]

omit M in
theorem units_inl {m : Module} {q : _root_.String × List _root_.String × Expr} (h : Sum.inl q ∈ units m) :
    q ∈ m.defs := by
  rw [← units_getLeft m]; exact List.mem_filterMap.2 ⟨_, h, rfl⟩

omit M in
theorem flatMap_unitNames : ∀ l : List ((_root_.String × List _root_.String × Expr) ⊕ Instance),
    l.flatMap unitNames = (l.filterMap Sum.getLeft?).map (·.1)
  | [] => rfl
  | .inl q :: l => by simp [unitNames, flatMap_unitNames l, List.filterMap_cons, Sum.getLeft?]
  | .inr i :: l => by simp [unitNames, flatMap_unitNames l, List.filterMap_cons, Sum.getLeft?]

omit M in
/-- A fold that keeps what it has at each instance of `m` folds `m`'s
units as its definitions. -/
theorem foldl_units {β : Type _} {F : β → (_root_.String × List _root_.String × Expr) ⊕ Instance → β} {m : Module}
    (hF : ∀ i ∈ m.instances, ∀ b, F b (.inr i) = b) (b : β) :
    (units m).foldl F b = (m.defs.map Sum.inl).foldl F b := by
  rw [← units_getLeft m]
  have hi : ∀ i, Sum.inr i ∈ units m → i ∈ m.instances := fun _ => units_inr
  generalize units m = l at hi
  induction l generalizing b with
  | nil => rfl
  | cons u l ih =>
    rcases u with q | i
    · simp only [List.foldl_cons, List.filterMap_cons, Sum.getLeft?_inl, List.map_cons]
      exact ih _ fun i h => hi i (.tail _ h)
    · simp only [List.foldl_cons, List.filterMap_cons, Sum.getLeft?_inr, hF i (hi i (.head _))]
      exact ih _ fun i h => hi i (.tail _ h)

theorem definedSeq_units {mods : List Module} {n : _root_.Nat} {m : Module}
    (hi : ∀ i ∈ m.instances, mods.find? (·.name == i.module) = none) (σ : Scope U) :
    M.definedSeq mods (n + 1) m σ = (m.defs.map Sum.inl).foldl (fun (out : List (Bool × _root_.String × Meaning U))
      (u : (_root_.String × List _root_.String × Expr) ⊕ Instance) =>
      let ρ := out.map (·.2) ++ extWith mods (fun e => M.definedSeq mods n e σ) m ++ σ
      match u with
      | .inl (x, ps, d) =>
        (!m.locals.contains x, x, if ps.isEmpty then .exp (M.den ρ d) else .op (M.opOf ρ x ps d)) :: out
      | .inr _ => out) [] ++ (extWith mods (fun e => M.definedSeq mods n e σ) m).map ((true, ·)) := by
  rw [definedSeq]
  dsimp only
  rw [foldl_units]
  · congr 1
    refine foldl_congr_mem _ _ fun u hu out => ?_
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hu
    rfl
  · intro i hi' b
    simp only [hi i hi']

theorem defined_succ_plain {mods : List Module} {n : _root_.Nat} {m : Module}
    (hi : ∀ i ∈ m.instances, mods.find? (·.name == i.module) = none)
    (σ : Scope U) : (M.definedSeq mods (n + 1) m σ).map (·.2) ++ σ = M.scopeOf (M.extOf mods n m σ ++ σ) m.defs := by
  rw [definedSeq_units hi, List.map_append, List.map_map, List.append_assoc]
  unfold scopeOf extOf
  have e : ∀ l : Scope U, List.map ((fun x : Bool × _root_.String × Meaning U => x.2) ∘ (true, ·)) l = l := fun l => by
    simp [Function.comp_def]
  rw [e]
  refine fold_inl _ (fun out q => ?_) m.defs []
  obtain ⟨x, ps, d⟩ := q
  simp only [List.map_cons, List.append_assoc, List.cons_append]

theorem scopeOf_names : ∀ (ρ : Scope U) (defs : List (_root_.String × List _root_.String × Expr)),
    (M.scopeOf ρ defs).map (·.1) = (defs.map (·.1)).reverse ++ ρ.map (·.1)
  | _, [] => rfl
  | ρ, (x, ps, d) :: defs => by
    rw [scopeOf_cons, scopeOf_names]
    simp

omit M in
theorem foldl_inv {α β : Type _} {F : List α → β → List α} (P : α → Prop) :
    ∀ (l : List β) (out : List α), (∀ out u, u ∈ l → (∀ q ∈ out, P q) → ∀ q ∈ F out u, P q) →
      (∀ q ∈ out, P q) → ∀ q ∈ l.foldl F out, P q
  | [], _, _, h => h
  | u :: l, out, hF, h => foldl_inv P l (F out u) (fun o v hv => hF o v (.tail _ hv)) (hF out u (.head _) h)

omit M in
theorem foldl_prepend {α γ : Type _} {stp : List (_root_.String × γ) → α → List (_root_.String × γ)}
    (G : α → List (_root_.String × γ)) (h : ∀ ρ x, stp ρ x = G x ++ ρ) (y : _root_.String) :
    ∀ (xs : List α) (acc : List (_root_.String × γ)),
      y ∈ (xs.foldl stp acc).map (·.1) ↔ y ∈ acc.map (·.1) ∨ ∃ x ∈ xs, y ∈ (G x).map (·.1)
  | [], acc => by simp
  | x :: xs, acc => by
    rw [List.foldl_cons, foldl_prepend G h y xs, h]
    simp only [List.map_append, List.mem_append, List.mem_cons, exists_eq_or_imp]
    constructor
    · rintro ((h | h) | h)
      · exact .inr (.inl h)
      · exact .inl h
      · exact .inr (.inr h)
    · rintro (h | h | h)
      · exact .inl (.inr h)
      · exact .inl (.inl h)
      · exact .inr h

omit M in
theorem foldl_append {α γ : Type _} {stp : List (_root_.String × γ) → α → List (_root_.String × γ)}
    (G : α → List (_root_.String × γ)) (h : ∀ ρ x, stp ρ x = ρ ++ G x) (y : _root_.String) :
    ∀ (xs : List α) (acc : List (_root_.String × γ)),
      y ∈ (xs.foldl stp acc).map (·.1) ↔ y ∈ acc.map (·.1) ∨ ∃ x ∈ xs, y ∈ (G x).map (·.1)
  | [], acc => by simp
  | x :: xs, acc => by
    rw [List.foldl_cons, foldl_append G h y xs, h]
    simp only [List.map_append, List.mem_append, List.mem_cons, exists_eq_or_imp, or_assoc]

omit M in
theorem foldl_append_lookup {α γ : Type _} {stp : List (_root_.String × γ) → α → List (_root_.String × γ)}
    (G : α → List (_root_.String × γ)) (h : ∀ ρ x, stp ρ x = ρ ++ G x) (y : _root_.String) :
    ∀ (xs : List α) (acc : List (_root_.String × γ)), (∀ x ∈ xs, y ∉ (G x).map (·.1)) →
      (xs.foldl stp acc).lookup y = acc.lookup y
  | [], _, _ => rfl
  | x :: xs, acc, hy => by
    rw [List.foldl_cons, foldl_append_lookup G h y xs _ fun x hx => hy x (.tail _ hx), h, List.lookup_append,
      lookup_of_not_mem (hy x (.head _))]
    cases acc.lookup y <;> rfl

/-- In a plain module, every name the draft defines it exports, and it
defines the names its flattening does. -/
theorem defined_plain {mods : List Module} {σ : Scope U} : ∀ {n m}, Plain mods n m →
    (∀ q ∈ M.definedSeq mods n m σ, q.1 = true) ∧
    ∀ y, y ∈ (M.definedSeq mods n m σ).map (·.2.1) ↔ y ∈ (flatPlain mods n m).map (·.1)
  | 0, _, h => h.elim
  | n + 1, m, ⟨hi, hl, _, he⟩ => by
    have ih : ∀ x ∈ m.extends_, ∀ e, mods.find? (·.name == x) = some e →
        (∀ q ∈ M.definedSeq mods n e σ, q.1 = true) ∧
        ∀ y, y ∈ (M.definedSeq mods n e σ).map (·.2.1) ↔ y ∈ (flatPlain mods n e).map (·.1) :=
      fun x hx e hf => defined_plain (he x hx e hf)
    have flags : ∀ q ∈ M.definedSeq mods (n + 1) m σ, q.1 = true := by
      rw [definedSeq_units hi]
      intro q hq
      rcases List.mem_append.1 hq with hq | hq
      · refine foldl_inv (·.1 = true) _ [] (fun out u hu hout q hq => ?_) (by simp) q hq
        obtain ⟨⟨x, ps, d⟩, -, rfl⟩ := List.mem_map.1 hu
        rcases List.mem_cons.1 hq with rfl | hq
        · simp [hl]
        · exact hout q hq
      · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hq; rfl
    refine ⟨flags, fun y => ?_⟩
    have names := congrArg (List.map (·.1)) (defined_succ_plain (M := M) (mods := mods) (n := n) hi σ)
    rw [List.map_append, scopeOf_names, List.map_append, ← List.append_assoc] at names
    have names' := List.append_cancel_right names
    rw [show (M.definedSeq mods (n + 1) m σ).map (·.2.1) = ((M.definedSeq mods (n + 1) m σ).map (·.2)).map (·.1) by
      rw [List.map_map]; rfl, names']
    unfold extOf extWith
    rw [List.mem_append, foldl_append (fun x => match mods.find? (·.name == x) with
      | some e => ((M.definedSeq mods n e σ).filter (·.1)).map (·.2)
      | none => []) (fun ρ x => by cases mods.find? (·.name == x) <;> simp) y]
    simp only [List.mem_append, List.mem_reverse, List.map_nil, List.not_mem_nil, false_or, flatPlain,
      List.map_append, List.map_flatMap, List.mem_flatMap]
    constructor
    · rintro (h | ⟨x, hx, h⟩)
      · exact .inr h
      · refine .inl ⟨x, hx, ?_⟩
        cases hf : mods.find? (·.name == x) with
        | none => rw [hf] at h; cases h
        | some e =>
          rw [hf] at h
          dsimp only at h ⊢
          rw [List.filter_eq_self.2 fun q hq => by simpa using (ih x hx e hf).1 q hq, List.map_map] at h
          exact ((ih x hx e hf).2 y).1 h
    · rintro (⟨x, hx, h⟩ | h)
      · cases hf : mods.find? (·.name == x) with
        | none => rw [hf] at h; cases h
        | some e =>
          rw [hf] at h
          refine .inr ⟨x, hx, ?_⟩
          rw [hf]
          dsimp only
          rw [List.filter_eq_self.2 fun q hq => by simpa using (ih x hx e hf).1 q hq, List.map_map]
          exact ((ih x hx e hf).2 y).2 h
      · exact .inl h

/-- Definitions made over scopes that look up alike the names `S` holds,
their own among them, each mentioning only those, look up those alike. -/
theorem scopeOf_agree (S : _root_.String → Prop) :
    ∀ (defs : List (_root_.String × List _root_.String × Expr)) {ρa ρb : Scope U},
      (∀ y, S y → ρa.lookup y = ρb.lookup y) → (∀ q ∈ defs, ∀ y, Mentions y q.2.2 → S y) →
      ∀ y, S y → (M.scopeOf ρa defs).lookup y = (M.scopeOf ρb defs).lookup y
  | [], _, _, h, _ => h
  | (x, ps, d) :: defs, ρa, ρb, h, hm => by
    rw [scopeOf_cons, scopeOf_cons]
    have hmean : M.meaningOf ρa x ps d = M.meaningOf ρb x ps d :=
      meaningOf_congr fun y hy => h y (hm _ (.head _) y hy)
    refine scopeOf_agree S defs (fun y hy => ?_) (fun q hq => hm q (.tail _ hq))
    simp only [List.lookup]
    split
    · rw [hmean]
    · exact h y hy

omit M in
theorem foldl_prepend_lookup {α γ : Type _} {stp : List (_root_.String × γ) → α → List (_root_.String × γ)}
    (G : α → List (_root_.String × γ)) (h : ∀ ρ x, stp ρ x = G x ++ ρ) (y : _root_.String) :
    ∀ (xs : List α) (acc : List (_root_.String × γ)), (∀ x ∈ xs, y ∉ (G x).map (·.1)) →
      (xs.foldl stp acc).lookup y = acc.lookup y
  | [], _, _ => rfl
  | x :: xs, acc, hy => by
    rw [List.foldl_cons, foldl_prepend_lookup G h y xs _ fun x hx => hy x (.tail _ hx), h,
      lookup_app_not (hy x (.head _))]

/-- Of a plain module, each definition mentions of the names `N` holds
only those its own flattening has: none a module it does not extend
defines. -/
def Scoped (mods : List Module) (N : List _root_.String) : _root_.Nat → Module → Prop
  | 0, _ => False
  | n + 1, m => (∀ q ∈ m.defs, ∀ y, Mentions y q.2.2 → y ∈ N → y ∈ (flatPlain mods (n + 1) m).map (·.1)) ∧
      ∀ x ∈ m.extends_, ∀ e, mods.find? (·.name == x) = some e → Scoped mods N n e

theorem flat_lookup {mods : List Module} {σ : Scope U} {N : List _root_.String} : ∀ {n m}, Plain mods n m →
    Scoped mods N n m → ((flatPlain mods n m).map (·.1)).Nodup → (∀ y ∈ (flatPlain mods n m).map (·.1), y ∈ N) →
    ∀ {ρ0 : Scope U}, (∀ y, y ∉ N → ρ0.lookup y = σ.lookup y) →
      (∀ y ∈ (flatPlain mods n m).map (·.1), ρ0.lookup y = σ.lookup y) →
      ∀ y ∈ (flatPlain mods n m).map (·.1),
        (M.scopeOf ρ0 (flatPlain mods n m)).lookup y = ((M.definedSeq mods n m σ).map (·.2)).lookup y
  | 0, _, h, _, _, _, _, _, _, _, _ => h.elim
  | n + 1, m, hp, hs, hnd, hN, ρ0, h1, h2, y, hy => by
    have ⟨hi, hl, hc, he⟩ := hp
    obtain ⟨hsc, hse⟩ := hs
    -- what `m` extends, flattened, and what the draft makes of it
    let f : _root_.String → List (_root_.String × List _root_.String × Expr) := fun x =>
      match mods.find? (·.name == x) with
      | some e => flatPlain mods n e
      | none => []
    let G : _root_.String → Scope U := fun x => match mods.find? (·.name == x) with
      | some e => ((M.definedSeq mods n e σ).filter (·.1)).map (·.2)
      | none => []
    have hF : flatPlain mods (n + 1) m = m.extends_.flatMap f ++ m.defs := rfl
    have hG : ∀ x ∈ m.extends_, ∀ y, y ∈ (G x).map (·.1) ↔ y ∈ (f x).map (·.1) := by
      intro x hx y
      simp only [G, f]
      split
      · next e hfe =>
        have dp := defined_plain (M := M) (σ := σ) (he x hx e hfe)
        rw [List.filter_eq_self.2 fun q hq => by simpa using dp.1 q hq, List.map_map]
        exact dp.2 y
      · simp
    have hstp : ∀ (ρ : Scope U) x, (match mods.find? (·.name == x) with
        | some e => ρ ++ ((M.definedSeq mods n e σ).filter (·.1)).map (·.2)
        | none => ρ) = ρ ++ G x := fun ρ x => by simp only [G]; split <;> simp
    have A : ∀ xs : List _root_.String, (∀ x ∈ xs, x ∈ m.extends_) → ((xs.flatMap f).map (·.1)).Nodup →
        (∀ y ∈ (xs.flatMap f).map (·.1), y ∈ N) → ∀ (acc ρ : Scope U),
        (∀ y ∈ (xs.flatMap f).map (·.1), y ∉ acc.map (·.1)) → (∀ y, y ∉ N → ρ.lookup y = σ.lookup y) →
        (∀ y ∈ (xs.flatMap f).map (·.1), ρ.lookup y = σ.lookup y) →
        ∀ y ∈ (xs.flatMap f).map (·.1), (M.scopeOf ρ (xs.flatMap f)).lookup y =
          (xs.foldl (fun ρ x => ρ ++ G x) acc).lookup y := by
      intro xs
      induction xs with
      | nil => intro _ _ _ _ _ _ _ _ y hy; simp at hy
      | cons x xs ih =>
        intro hxs hnd' hN' acc ρ hacc c1 c2 y hy
        rw [List.flatMap_cons, List.map_append] at hacc
        rw [List.flatMap_cons, List.map_append] at hnd' hN' c2 hy
        rw [List.flatMap_cons, scopeOf_append, List.foldl_cons]
        have hdis := (List.nodup_append.1 hnd').2.2
        have c1' : ∀ y, y ∉ N → (M.scopeOf ρ (f x)).lookup y = σ.lookup y := fun y hy' => by
          rw [scopeOf_lookup fun h => hy' (hN' y (List.mem_append_left _ h))]; exact c1 y hy'
        have c2' : ∀ y ∈ (xs.flatMap f).map (·.1), (M.scopeOf ρ (f x)).lookup y = σ.lookup y := fun y hy' => by
          rw [scopeOf_lookup fun h => hdis y h y hy' rfl]; exact c2 y (List.mem_append_right _ hy')
        rcases List.mem_append.1 hy with hy | hy
        · -- `y` is one of `x`'s
          have hny : y ∉ (xs.flatMap f).map (·.1) := fun h => hdis y hy y h rfl
          rw [scopeOf_lookup hny, foldl_append_lookup G (fun _ _ => rfl) y xs _ fun x' hx' h =>
            hny (by
              rw [List.map_flatMap]
              exact List.mem_flatMap.2 ⟨x', hx', (hG x' (hxs x' (.tail _ hx')) y).1 h⟩),
            lookup_app_not (hacc y (List.mem_append_left _ hy))]
          simp only [f, G] at hy ⊢
          split
          · next e hfe =>
            rw [hfe] at hy
            have dp := defined_plain (M := M) (σ := σ) (he x (hxs x (.head _)) e hfe)
            rw [List.filter_eq_self.2 fun q hq => by simpa using dp.1 q hq]
            have hf' : f x = flatPlain mods n e := by simp only [f, hfe]
            rw [hf'] at hnd' hN' c2
            exact flat_lookup (he x (hxs x (.head _)) e hfe) (hse x (hxs x (.head _)) e hfe)
              (List.nodup_append.1 hnd').1 (fun y h => hN' y (List.mem_append_left _ h)) c1
              (fun y h => c2 y (List.mem_append_left _ h)) y hy
          · next hnone =>
            rw [hnone] at hy; simp at hy
        · refine ih (fun x' hx' => hxs x' (.tail _ hx')) (List.nodup_append.1 hnd').2.1
            (fun y h => hN' y (List.mem_append_right _ h)) _ _ (fun z hz => ?_) c1' c2' y hy
          rw [List.map_append, List.mem_append, not_or]
          exact ⟨hacc z (List.mem_append_right _ hz),
            fun h => hdis z ((hG x (hxs x (.head _)) z).1 h) z hz rfl⟩
    have hext : M.extOf mods n m σ = m.extends_.foldl (fun ρ x => ρ ++ G x) [] := by
      unfold extOf extWith; congr 1; funext ρ x; exact hstp ρ x
    have hextN : ∀ y, y ∈ (M.extOf mods n m σ).map (·.1) ↔ y ∈ (m.extends_.flatMap f).map (·.1) := by
      intro y
      rw [hext, foldl_append G (fun _ _ => rfl) y, List.map_flatMap, List.mem_flatMap]
      simp only [List.map_nil, List.not_mem_nil, false_or]
      exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, (hG x hx y).1 h⟩, fun ⟨x, hx, h⟩ => ⟨x, hx, (hG x hx y).2 h⟩⟩
    rw [hF] at hnd hN h2 hy
    rw [hF, scopeOf_append]
    have base : ∀ y, (y ∉ N ∨ y ∈ (m.extends_.flatMap f ++ m.defs).map (·.1)) →
        (M.scopeOf ρ0 (m.extends_.flatMap f)).lookup y = (M.extOf mods n m σ ++ σ).lookup y := by
      intro y hy'
      by_cases hE : y ∈ (m.extends_.flatMap f).map (·.1)
      · rw [A m.extends_ (fun _ h => h) (List.nodup_append.1 (by simpa using hnd)).1
          (fun y h => hN y (by simpa using Or.inl h)) [] ρ0 (fun _ _ => by simp) h1
          (fun y h => h2 y (by simpa using Or.inl h)) y hE,
          lookup_app_mem ((hextN y).2 hE), hext]
      · rw [scopeOf_lookup hE, lookup_app_not fun h => hE ((hextN y).1 h)]
        rcases hy' with hy' | hy'
        · exact h1 y hy'
        · exact h2 y hy'
    rw [scopeOf_agree (M := M) (fun y => y ∉ N ∨ y ∈ (m.extends_.flatMap f ++ m.defs).map (·.1)) m.defs base
      (fun q hq y hm => by
        by_cases hyN : y ∈ N
        · exact .inr (by have := hsc q hq y hm hyN; rwa [hF] at this)
        · exact .inl hyN) y (.inr hy),
      ← defined_succ_plain hi σ]
    refine lookup_app_mem ?_
    rw [List.map_map]
    exact ((defined_plain (M := M) (σ := σ) hp).2 y).2 (by rw [hF]; exact hy)

/-- A module with no instances, nor any it extends, whose flattening has
no definition mention one after it. -/
theorem unitsFlat_plain {mods : List Module} : ∀ {n : _root_.Nat} {m : Module}, Plain mods n m →
    Later (flatPlain mods n m) → UnitsFlat mods n m
  | 0, _, h, _ => h.elim
  | n + 1, m, ⟨hi, _, _, he⟩, hl => by
    have hd : Later m.defs := Later.right (by simpa [flatPlain] using hl)
    refine ⟨fun pre u post e => ?_, fun q hq => ?_, fun x hx e' hf => ?_, fun i hi' => ?_⟩
    · intro y hy
      rcases u with q | i
      · have e' := congrArg (List.filterMap Sum.getLeft?) e
        rw [units_getLeft, List.filterMap_append, List.filterMap_cons, Sum.getLeft?_inl] at e'
        rw [flatMap_unitNames] at hy
        exact (hd _ q _ e').1 y hy
      · simp [unitMentions, hi i (units_inr (by rw [e]; simp))]
    · obtain ⟨pre, post, e⟩ := List.mem_iff_append.1 (units_inl hq)
      exact (hd pre q post e).2
    · obtain ⟨A, B, hAB⟩ := List.mem_iff_append.1 hx
      have hl' : Later (A.flatMap (fun x => match mods.find? (·.name == x) with
          | some e => flatPlain mods n e
          | none => []) ++ flatPlain mods n e' ++ (B.flatMap (fun x => match mods.find? (·.name == x) with
          | some e => flatPlain mods n e
          | none => []) ++ m.defs)) := by
        have := hl
        simp only [flatPlain, hAB, List.flatMap_append, List.flatMap_cons, hf] at this
        simpa [List.append_assoc] using this
      exact unitsFlat_plain (he x hx e' hf) (Later.mid hl')
    · intro N hN
      rw [hi i (units_inr hi')] at hN
      cases hN

/-- Of a module that, with each it extends, has no instances, no `LOCAL`
definitions and no `$capture`, its definitions and those of the modules
it extends (`flatPlain`) naming each once and none mentioning a name of
a module it does not extend: what it means as written (`modSem`) is what
it means in those definitions, of every expression. -/
theorem modSem_flat {mods : List Module} {n : _root_.Nat} {m : Module} (hp : Plain mods n m)
    (hnd : ((flatPlain mods n m).map (·.1)).Nodup) (hs : Scoped mods ((flatPlain mods n m).map (·.1)) n m)
    (hl : Later (flatPlain mods n m)) (κ : Scope U) (e : Expr) :
    M.modSem mods n m κ e = M.sem κ (flatPlain mods n m) e := by
  unfold modSem sem
  rw [M.defined_seq (unitsFlat_plain hp hl), scopeRec_flat hl, List.append_assoc]
  refine den_agree e fun x _ => ?_
  by_cases hx : x ∈ (flatPlain mods n m).map (·.1)
  · have hA : x ∈ ((M.definedSeq mods n m (κ ++ M.preludeScope)).map (·.2)).map (·.1) := by
      rw [List.map_map]; exact ((defined_plain hp).2 x).2 hx
    rw [lookup_app_mem hA, flat_lookup hp hs hnd (fun _ h => h) (fun _ _ => rfl) (fun _ _ => rfl) x hx]
  · have hA : x ∉ ((M.definedSeq mods n m (κ ++ M.preludeScope)).map (·.2)).map (·.1) := by
      rw [List.map_map]; exact fun h => hx (((defined_plain hp).2 x).1 h)
    rw [lookup_app_not hA, scopeOf_lookup hx]

/-- `modSem_flat` of what `ref` flattens `m` to (`flattenParts`, then
`sem`). -/
theorem flatten_extends {mods : List Module} {n : _root_.Nat} {m fm : Module} {chk : Bool} (hp : Plain mods n m)
    (hfl : flattenParts mods m [] n chk = .ok fm) (hnd : (fm.defs.map (·.1)).Nodup)
    (hs : Scoped mods (fm.defs.map (·.1)) n m) (hl : Later fm.defs) (κ : Scope U) (e : Expr) :
    M.modSem mods n m κ e = M.sem κ fm.defs e := by
  rw [(flatten_plain hp (flattenParts_unchecked' hfl)).1] at hnd hs hl ⊢
  exact modSem_flat hp hnd hs hl κ e

end Manyanlib.Ref.Spec.Model
