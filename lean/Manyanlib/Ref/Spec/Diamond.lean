import Manyanlib.Ref.Spec.ProveFlat

/-! # A module reached twice

SANY loads a module once, however many modules extend it. `flatPlain`
lists its definitions once for each, so that they name some twice.
`modSem_once` gives `modSem` as the meaning in `D`, each definition once:
every entry a module makes of a name means what `D` makes that name mean,
so a second copy changes nothing. -/

namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref
variable {U : Type _} {M : Model U}

/-- Of a definition: it is in `D`. -/
def onceB? (D : List (_root_.String × List _root_.String × Expr)) (q : _root_.String × List _root_.String × Expr) : Bool :=
  hasDef? D q

/-- Of a definition: each name of `D` it mentions, `own` has, or a parameter hides. -/
def onceC? (D : List (_root_.String × List _root_.String × Expr)) (own : List _root_.String)
    (q : _root_.String × List _root_.String × Expr) : Bool :=
  (allNames q.2.2).all fun y => own.contains y || !(D.map (·.1)).contains y || !mentions? y q.2.2 || q.2.1.contains y

/-- What `once?` checks of `m` alone, not of what it extends. -/
def onceHere? (mods : List Module) (D : List (_root_.String × List _root_.String × Expr)) (n : _root_.Nat) (m : Module) : Bool :=
  laterUses? m.defs && m.defs.all (onceB? D) && m.defs.all (onceC? D ((flatPlain mods n m).map (·.1)))

/-- Whether module `m` and each it extends have their definitions in `D`,
none using one after it, and none naming a definition of `D` from a module
it does not extend. A parameter may be named as one: it hides it. -/
def once? (mods : List Module) (D : List (_root_.String × List _root_.String × Expr)) : _root_.Nat → Module → Bool
  | 0, _ => false
  | n + 1, m =>
      onceHere? mods D (n + 1) m &&
      m.extends_.all fun x => match mods.find? (·.name == x) with
        | some e => once? mods D n e
        | none => true

/-- Each module `m` extends that `mods` has is in `L` at depth `n`. -/
def onceKids? (mods : List Module) (L : List (_root_.Nat × _root_.String)) (n : _root_.Nat) (m : Module) : Bool :=
  m.extends_.all fun y => (mods.find? (·.name == y)).isNone || L.contains (n, y)

/-- `once?` holds of every module `mods` has under a name, at a depth, of `L`. -/
def OnceIn (mods : List Module) (D : List (_root_.String × List _root_.String × Expr)) (L : List (_root_.Nat × _root_.String)) : Prop :=
  ∀ p ∈ L, ∀ e, mods.find? (·.name == p.2) = some e → once? mods D p.1 e = true

theorem once?_of_kids {mods : List Module} {D : List (_root_.String × List _root_.String × Expr)} {L : List (_root_.Nat × _root_.String)}
    {n : _root_.Nat} {m : Module} (hh : onceHere? mods D (n + 1) m = true) (hk : onceKids? mods L n m = true)
    (hL : OnceIn mods D L) : once? mods D (n + 1) m = true := by
  simp only [once?, onceHere?, onceKids?, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hh hk ⊢
  refine ⟨hh, fun x hx => ?_⟩
  split
  · next e hf =>
    rcases hk x hx with h | h
    · simp [hf] at h
    · exact hL _ h e hf
  · rfl

/-- The definitions of the module `mods` has under the name `x`. -/
def modDefs (mods : List Module) (x : _root_.String) : List (_root_.String × List _root_.String × Expr) :=
  ((mods.find? (·.name == x)).map (·.defs)).getD []

/-- The names its definitions flatten to, at depth `n`. -/
def modOwn (mods : List Module) (n : _root_.Nat) (x : _root_.String) : List _root_.String :=
  match mods.find? (·.name == x) with
  | some e => (flatPlain mods n e).map (·.1)
  | none => []

/-- Each module the one named `x` extends that `mods` has is in `L` at depth `n`. -/
def onceKidsOf? (mods : List Module) (L : List (_root_.Nat × _root_.String)) (n : _root_.Nat) (x : _root_.String) : Bool :=
  match mods.find? (·.name == x) with
  | some e => onceKids? mods L n e
  | none => false

/-- `P` of each of `l` from the `i`th: one at a time, each a kernel check of its own. -/
theorem all_at {α : Type _} {P : α → Bool} {l : List α} {i : _root_.Nat} (h : (l[i]?).all P = true)
    (h' : (l.drop (i + 1)).all P = true) : (l.drop i).all P = true := by
  by_cases hi : i < l.length
  · rw [List.drop_eq_getElem_cons hi]
    rw [List.getElem?_eq_getElem hi] at h
    rw [List.all_cons, Bool.and_eq_true]
    exact ⟨h, h'⟩
  · rw [List.drop_of_length_le (by omega)]; rfl

theorem onceIn_drop {mods : List Module} {D : List (_root_.String × List _root_.String × Expr)} {L : List (_root_.Nat × _root_.String)}
    {k : _root_.Nat} (h : L.length ≤ k) : OnceIn mods D (L.drop k) := by
  rw [List.drop_of_length_le h]
  intro p hp; cases hp

/-- `once?` of the module named `x`, at place `i` of `L`, a check of each definition at a time:
one check of every definition of a module takes some gigabytes. -/
theorem onceIn_at {mods : List Module} {D : List (_root_.String × List _root_.String × Expr)} {L : List (_root_.Nat × _root_.String)}
    {i n : _root_.Nat} {x : _root_.String} (hi : L[i]? = some (n + 1, x))
    (hA : laterUses? (modDefs mods x) = true) (hB : (modDefs mods x).all (onceB? D) = true)
    (hC : (modDefs mods x).all (onceC? D (modOwn mods (n + 1) x)) = true)
    (hK : onceKidsOf? mods (L.drop (i + 1)) n x = true) (h' : OnceIn mods D (L.drop (i + 1))) : OnceIn mods D (L.drop i) := by
  have hlt := (List.getElem?_eq_some_iff.1 hi).1
  rw [List.drop_eq_getElem_cons hlt, (List.getElem?_eq_some_iff.1 hi).2]
  intro p hp e hf
  rcases List.mem_cons.1 hp with rfl | hp
  · simp only [modDefs, modOwn, onceKidsOf?, hf, Option.map_some, Option.getD_some] at hA hB hC hK
    exact once?_of_kids (by simp only [onceHere?, Bool.and_eq_true]; exact ⟨⟨hA, hB⟩, hC⟩) hK h'
  · exact h' p hp e hf

/-- `scopedFast?` holds of every module `mods` has under a name, at a depth, of `L`. -/
def ScopedIn (mods : List Module) (N : List _root_.String) (L : List (_root_.Nat × _root_.String)) : Prop :=
  ∀ p ∈ L, ∀ e, mods.find? (·.name == p.2) = some e → scopedFast? mods N p.1 e = true

theorem scopedFast?_of_kids {mods : List Module} {N : List _root_.String} {L : List (_root_.Nat × _root_.String)}
    {n : _root_.Nat} {m : Module} (hh : scopedHere? mods N (n + 1) m = true) (hk : onceKids? mods L n m = true)
    (hL : ScopedIn mods N L) : scopedFast? mods N (n + 1) m = true := by
  simp only [scopedFast?, onceKids?, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hk ⊢
  refine ⟨hh, fun x hx => ?_⟩
  split
  · next e hf =>
    rcases hk x hx with h | h
    · simp [hf] at h
    · exact hL _ h e hf
  · rfl

theorem scopedIn_drop {mods : List Module} {N : List _root_.String} {L : List (_root_.Nat × _root_.String)}
    {k : _root_.Nat} (h : L.length ≤ k) : ScopedIn mods N (L.drop k) := by
  rw [List.drop_of_length_le h]
  intro p hp; cases hp

/-- `scopedFast?` of the module named `x`, at place `i` of `L`, a check of each definition at a time
(`scopedDef?` of each, against the names `F` it lacks): one check of every definition of a module takes
some gigabytes. -/
theorem scopedIn_at {mods : List Module} {N F : List _root_.String} {L : List (_root_.Nat × _root_.String)}
    {i n : _root_.Nat} {x : _root_.String} (hi : L[i]? = some (n + 1, x))
    (hF : scopedFresh N (modOwn mods (n + 1) x) = F) (hD : (modDefs mods x).all (scopedDef? F) = true)
    (hK : onceKidsOf? mods (L.drop (i + 1)) n x = true) (h' : ScopedIn mods N (L.drop (i + 1))) :
    ScopedIn mods N (L.drop i) := by
  have hlt := (List.getElem?_eq_some_iff.1 hi).1
  rw [List.drop_eq_getElem_cons hlt, (List.getElem?_eq_some_iff.1 hi).2]
  intro p hp e hf
  rcases List.mem_cons.1 hp with rfl | hp
  · simp only [modDefs, modOwn, onceKidsOf?, hf, Option.map_some, Option.getD_some] at hF hD hK
    exact scopedFast?_of_kids (by simp only [scopedHere?, hF]; exact hD) hK h'
  · exact h' p hp e hf

/-- `scopedDef?` of the `i`th definition, from `F`'s names a chunk at a time. -/
theorem scopedDef?_of {F : List _root_.String} {l : List (_root_.String × List _root_.String × Expr)} {i : _root_.Nat}
    (h : F.all (fun y => (l[i]?).all fun q => !mentions? y q.2.2) = true) : (l[i]?).all (scopedDef? F) = true := by
  cases hq : l[i]? with
  | none => rfl
  | some q =>
    rw [hq] at h
    simpa only [Option.all_some, scopedDef?] using h

omit M in
theorem lookup_of_mem_names {α} {y : _root_.String} :
    ∀ {l : List (_root_.String × α)}, y ∈ l.map (·.1) → ∃ v, l.lookup y = some v
  | (k, w) :: l, h => by
    by_cases e : y = k
    · subst e; exact ⟨w, by simp⟩
    · simp only [List.lookup, beq_false_of_ne e]
      exact lookup_of_mem_names ((List.mem_cons.1 h).resolve_left e)

omit M in
/-- What `extWith` gathers: what each module extended exports. -/
theorem mem_extFold {mods : List Module} {g : Module → List (Bool × _root_.String × Meaning U)}
    {p : _root_.String × Meaning U} : ∀ (xs : List _root_.String) (acc : Scope U),
    p ∈ xs.foldl (fun ρ x => match mods.find? (·.name == x) with
        | some e => ρ ++ ((g e).filter (·.1)).map (·.2)
        | none => ρ) acc ↔
      p ∈ acc ∨ ∃ x ∈ xs, ∃ e, mods.find? (·.name == x) = some e ∧ p ∈ ((g e).filter (·.1)).map (·.2)
  | [], acc => by simp
  | x :: xs, acc => by
    rw [List.foldl_cons, mem_extFold xs]
    cases h : mods.find? (·.name == x) with
    | none => simp [h]
    | some e => simp only [List.mem_append, List.mem_cons, exists_eq_or_imp, h, Option.some.injEq,
        exists_eq_left', or_assoc]

/-- Each entry a module makes means what `D` makes its name mean, and is a
name of `D`. -/
theorem entries_once {mods : List Module} {D : List (_root_.String × List _root_.String × Expr)} {σ : Scope U}
    (hl : Later D) (hnd : (D.map (·.1)).Nodup) : ∀ {n m}, Plain mods n m → once? mods D n m = true →
    ∀ p ∈ (M.definedSeq mods n m σ).map (·.2), p.1 ∈ D.map (·.1) ∧ (M.scopeOf σ D).lookup p.1 = some p.2
  | 0, _, h, _ => h.elim
  | n + 1, m, hp, h => by
    have ⟨hi, _, _, he⟩ := hp
    simp only [once?, onceHere?, onceB?, onceC?, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨hm, hq⟩, hout⟩, hx⟩ := h
    have hm : Later m.defs := laterUses?_sound hm
    have sub : ∀ x ∈ m.extends_, ∀ e, mods.find? (·.name == x) = some e →
        ∀ p ∈ (M.definedSeq mods n e σ).map (·.2), p.1 ∈ D.map (·.1) ∧ (M.scopeOf σ D).lookup p.1 = some p.2 :=
      fun x hxm e hf => entries_once hl hnd (he x hxm e hf) (by have := hx x hxm; simpa only [hf] using this)
    have hext : ∀ p ∈ M.extOf mods n m σ, p.1 ∈ D.map (·.1) ∧ (M.scopeOf σ D).lookup p.1 = some p.2 := by
      intro p hpe
      unfold extOf extWith at hpe
      rcases (mem_extFold _ _).1 hpe with h | ⟨x, hxm, e, hf, h⟩
      · cases h
      · obtain ⟨q, hq', rfl⟩ := List.mem_map.1 h
        exact sub x hxm e hf _ (List.mem_map.2 ⟨q, (List.mem_filter.1 hq').1, rfl⟩)
    -- the names the extended modules flatten to are those they make
    have hextN : ∀ y x, x ∈ m.extends_ → ∀ e, mods.find? (·.name == x) = some e →
        y ∈ (flatPlain mods n e).map (·.1) → y ∈ (M.extOf mods n m σ).map (·.1) := by
      intro y x hxm e hf hy
      have dp := defined_plain (M := M) (σ := σ) (he x hxm e hf)
      obtain ⟨q, hq', rfl⟩ := List.mem_map.1 ((dp.2 y).2 hy)
      refine List.mem_map.2 ⟨q.2, ?_, rfl⟩
      unfold extOf extWith
      exact (mem_extFold _ _).2 (.inr ⟨x, hxm, e, hf,
        List.mem_map.2 ⟨q, List.mem_filter.2 ⟨hq', dp.1 q hq'⟩, rfl⟩⟩)
    have own : ∀ (post pre : List (_root_.String × List _root_.String × Expr)) (l : Scope U), m.defs = pre ++ post →
        (∀ p ∈ l, p.1 ∈ D.map (·.1) ∧ (M.scopeOf σ D).lookup p.1 = some p.2) →
        (∀ y, y ∈ (M.extOf mods n m σ).map (·.1) ∨ y ∈ pre.map (·.1) → y ∈ l.map (·.1)) →
        ∃ l', M.scopeOf (l ++ σ) post = l' ++ σ ∧
          ∀ p ∈ l', p.1 ∈ D.map (·.1) ∧ (M.scopeOf σ D).lookup p.1 = some p.2 := by
      intro post
      induction post with
      | nil => intro _ l _ hc _; exact ⟨l, rfl, hc⟩
      | cons q post ih =>
        intro pre l e hc hn
        obtain ⟨x, ps, d⟩ := q
        have hqm : (x, ps, d) ∈ m.defs := by rw [e]; simp
        have hD := hq _ hqm
        obtain ⟨A, B, hAB⟩ := List.mem_iff_append.1 (hasDef?_sound hD)
        have hxD : x ∈ D.map (·.1) := by rw [hAB]; simp
        have hxB : x ∉ B.map (·.1) := by
          rw [hAB, List.map_append, List.map_cons] at hnd
          exact (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1
        have hmean : M.meaningOf (M.scopeOf σ A) x ps d = M.meaningOf (l ++ σ) x ps d := by
          have hself : ps = [] → ¬ Mentions x d := (hm pre (x, ps, d) post e).2
          have ag : ∀ y, Mentions y d → y ≠ x → y ∉ ps → (M.scopeOf σ A).lookup y = (l ++ σ).lookup y := by
            intro y hy hyx hyps
            by_cases hyD : y ∈ D.map (·.1)
            · have huse : Uses y (x, ps, d) := ⟨hy, hyps⟩
              have hyB : y ∉ B.map (·.1) := fun h => (hl A (x, ps, d) B hAB).1 y h huse
              have hyl : y ∈ l.map (·.1) := by
                have hown : y ∈ (flatPlain mods (n + 1) m).map (·.1) := by
                  apply Classical.byContradiction
                  intro hno
                  rcases hout _ hqm y (mentions_allNames hy) with ((h | h) | h) | h
                  · exact hno (List.contains_iff_mem.1 h)
                  · exact Bool.false_ne_true (h.symm.trans (List.contains_iff_mem.2 hyD))
                  · rw [mentions?_complete hy] at h; cases h
                  · exact hyps (List.contains_iff_mem.1 h)
                rw [flatPlain, List.map_append, List.mem_append] at hown
                refine hn y ?_
                rcases hown with h | h
                · rw [List.map_flatMap, List.mem_flatMap] at h
                  obtain ⟨z, hz, h⟩ := h
                  cases hf : mods.find? (·.name == z) with
                  | none => rw [hf] at h; cases h
                  | some e' => rw [hf] at h; exact .inl (hextN y z hz e' hf h)
                · rw [e, List.map_append, List.mem_append, List.map_cons, List.mem_cons] at h
                  rcases h with h | h | h
                  · exact .inr h
                  · exact absurd h hyx
                  · exact absurd huse ((hm pre (x, ps, d) post e).1 y h)
              obtain ⟨v, hv⟩ := lookup_of_mem_names hyl
              rw [lookup_app_mem hyl, hv, ← (hc _ (mem_of_lookup hv)).2, hAB, scopeOf_append,
                scopeOf_lookup (defs := (x, ps, d) :: B)]
              rw [List.map_cons, List.mem_cons, not_or]
              exact ⟨hyx, hyB⟩
            · have hyA : y ∉ A.map (·.1) := fun h => hyD (by
                rw [hAB, List.map_append]; exact List.mem_append_left _ h)
              have hyl : y ∉ l.map (·.1) := fun h => by
                obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
                exact hyD (hc p hp).1
              rw [scopeOf_lookup hyA, lookup_app_not hyl]
          unfold meaningOf
          cases hps' : ps.isEmpty with
          | true =>
            have hnx : ¬ Mentions x d := hself (List.isEmpty_iff.1 hps')
            simp only [if_true]
            rw [den_agree d fun y hy => ag y hy (fun h => hnx (h ▸ hy)) (by rw [List.isEmpty_iff.1 hps']; simp)]
          | false =>
            simp only [Bool.false_eq_true, if_false]
            rw [M.opOf_ext fun G as => den_agree d fun y hy => ?_]
            simp only [List.append_assoc, List.singleton_append, List.lookup_append]
            by_cases hyps : y ∈ ps
            · obtain ⟨v, hv⟩ := lookup_of_mem_names (y := y) (l := M.bindParams ps as)
                (by rw [bindParams_keys]; exact hyps)
              rw [hv]; rfl
            · congr 1
              by_cases hyx : y = x
              · subst hyx; simp
              · simp only [List.lookup, beq_false_of_ne hyx]; exact ag y hy hyx hyps
        have hcorrect : (M.scopeOf σ D).lookup x = some (M.meaningOf (l ++ σ) x ps d) := by
          rw [← hmean, hAB, scopeOf_append, scopeOf_cons, scopeOf_lookup hxB]
          simp
        rw [scopeOf_cons, ← List.cons_append]
        refine ih (pre ++ [(x, ps, d)]) _ (by simp [e]) (fun p hp => ?_) (fun y hy => ?_)
        · rcases List.mem_cons.1 hp with rfl | hp
          · exact ⟨hxD, hcorrect⟩
          · exact hc p hp
        · rw [List.map_cons, List.mem_cons]
          rcases hy with h | h
          · exact .inr (hn y (.inl h))
          · rw [List.map_append, List.mem_append] at h
            rcases h with h | h
            · exact .inr (hn y (.inr h))
            · exact .inl (by simpa using h)
    obtain ⟨l', hl', hc'⟩ := own m.defs [] (M.extOf mods n m σ) rfl hext (fun y h => h.elim id (by simp))
    have eq : (M.definedSeq mods (n + 1) m σ).map (·.2) = l' :=
      List.append_cancel_right ((defined_succ_plain hi σ).trans hl')
    rw [eq]; exact hc'

theorem unitsFlat_once {mods : List Module} {D : List (_root_.String × List _root_.String × Expr)} :
    ∀ {n : _root_.Nat} {m : Module}, Plain mods n m → once? mods D n m = true → UnitsFlat mods n m
  | 0, _, h, _ => h.elim
  | n + 1, m, ⟨hi, _, _, he⟩, h => by
    simp only [once?, onceHere?, onceB?, onceC?, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨⟨hm, _⟩, _⟩, hx⟩ := h
    have hd : Later m.defs := laterUses?_sound hm
    refine ⟨fun pre u post e => ?_, fun q hq => ?_, fun x hxm e' hf => ?_, fun i hi' => ?_⟩
    · intro y hy
      rcases u with q | i
      · have e' := congrArg (List.filterMap Sum.getLeft?) e
        rw [units_getLeft, List.filterMap_append, List.filterMap_cons, Sum.getLeft?_inl] at e'
        rw [flatMap_unitNames] at hy
        exact (hd _ q _ e').1 y hy
      · simp [unitMentions, hi i (units_inr (by rw [e]; simp))]
    · obtain ⟨pre, post, e⟩ := List.mem_iff_append.1 (units_inl hq)
      exact (hd pre q post e).2
    · exact unitsFlat_once (D := D) (he x hxm e' hf) (by have := hx x hxm; simpa only [hf] using this)
    · intro N hN
      rw [hi i (units_inr hi')] at hN
      cases hN

/-- Of a plain module, some modules reached twice: what it means as written
is what `D`, each definition once, means. -/
theorem modSem_once {mods : List Module} {n : _root_.Nat} {m : Module}
    {D : List (_root_.String × List _root_.String × Expr)} (hp : Plain mods n m) (hl : Later D)
    (hnd : (D.map (·.1)).Nodup) (ho : once? mods D n m = true)
    (hD : D.all (fun q => ((flatPlain mods n m).map (·.1)).contains q.1) = true) (κ : Scope U) (e : Expr) :
    M.modSem mods n m κ e = M.sem κ D e := by
  unfold modSem sem
  rw [M.defined_seq (unitsFlat_once hp ho), scopeRec_flat hl, List.append_assoc]
  refine den_agree e fun y _ => ?_
  have dp := defined_plain (M := M) (σ := κ ++ M.preludeScope) hp
  by_cases hy : y ∈ (flatPlain mods n m).map (·.1)
  · have hA : y ∈ ((M.definedSeq mods n m (κ ++ M.preludeScope)).map (·.2)).map (·.1) := by
      rw [List.map_map]; exact (dp.2 y).2 hy
    obtain ⟨v, hv⟩ := lookup_of_mem_names hA
    rw [lookup_app_mem hA, hv, (entries_once hl hnd hp ho _ (mem_of_lookup hv)).2]
  · have hA : y ∉ ((M.definedSeq mods n m (κ ++ M.preludeScope)).map (·.2)).map (·.1) := by
      rw [List.map_map]; exact fun h => hy ((dp.2 y).1 h)
    have hyD : y ∉ D.map (·.1) := fun h => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h
      exact hy (List.contains_iff_mem.1 (List.all_eq_true.1 hD q hq))
    rw [lookup_app_not hA, scopeOf_lookup hyD]

end Manyanlib.Ref.Spec.Model
