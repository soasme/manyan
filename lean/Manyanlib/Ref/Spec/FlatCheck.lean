import Manyanlib.Ref.Spec.Instances
import Manyanlib.Ref.Spec.Free
import Manyanlib.Ref.Spec.Decide
import Manyanlib.Ref.Spec.TwinDen

/-!
# Flattening, checked

`flatOk?` decides, of a module and what `ref` flattens it to, the
premises `flatten_instances` takes, at the scope a model gives: the
configuration's constants `Γ` and the prelude. Where it holds, the
meaning of an expression in the module as written (`modSem`) is its
meaning in the flattened definitions (`flatOk?_sound`): each premise
about meanings comes down to which names the definitions before an
instance, the constants and the prelude have, and which are operators
(`isExp?`, `bare?`).
-/

namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref

/-- Whether no definition uses one after it, nor one without parameters
itself: `Later`. -/
def laterUses? : List (_root_.String × List _root_.String × Expr) → Bool
  | [] => true
  | q :: post => (post.map (·.1)).all (fun y => !mentions? y q.2.2 || q.2.1.contains y) &&
      (!q.2.1.isEmpty || !mentions? q.1 q.2.2) && laterUses? post

theorem laterUses?_sound : ∀ {defs : List (_root_.String × List _root_.String × Expr)}, laterUses? defs = true →
    Later defs
  | [], _, pre, q, post, e => by cases pre <;> cases e
  | d :: defs, h, pre, q, post, e => by
    simp only [laterUses?, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
    cases pre with
    | nil =>
      cases e
      refine ⟨fun y hy hm => ?_, fun hps hm => ?_⟩
      · rcases h.1.1 y hy with h' | h'
        · rw [mentions?_complete hm.1] at h'; cases h'
        · exact hm.2 (List.contains_iff_mem.1 h')
      rcases h.1.2 with h' | h'
      · rw [hps] at h'; cases h'
      · rw [mentions?_complete hm] at h'; cases h'
    | cons d' pre => cases e; exact laterUses?_sound h.2 pre q post rfl

/-- `laterUses?`'s checks of definition `i` alone. -/
def laterAt? (l : List (_root_.String × List _root_.String × Expr)) (i : _root_.Nat) : Bool :=
  match l.drop i with
  | [] => true
  | q :: post => (post.map (·.1)).all (fun y => !mentions? y q.2.2 || q.2.1.contains y) &&
      (!q.2.1.isEmpty || !mentions? q.1 q.2.2)

/-- `P` of each of `l` from the `j`th: `c` of them, then the rest. -/
theorem all_take {α : Type _} {P : α → Bool} {l : List α} {j c : _root_.Nat} (h : ((l.drop j).take c).all P = true)
    (h' : (l.drop (j + c)).all P = true) : (l.drop j).all P = true := by
  have := List.take_append_drop c (l.drop j)
  rw [List.drop_drop] at this
  rw [← this, List.all_append, Bool.and_eq_true]
  exact ⟨h, h'⟩

/-- `laterAt?`'s check of definition `i` against the name `y` of one after it. -/
def laterName? (l : List (_root_.String × List _root_.String × Expr)) (i : _root_.Nat) (y : _root_.String) : Bool :=
  ((l.drop i).head?).all fun q => !mentions? y q.2.2 || q.2.1.contains y

/-- `laterAt?`'s check of definition `i` against its own name. -/
def laterSelf? (l : List (_root_.String × List _root_.String × Expr)) (i : _root_.Nat) : Bool :=
  ((l.drop i).head?).all fun q => !q.2.1.isEmpty || !mentions? q.1 q.2.2

/-- The names of the definitions after `i`. -/
def laterNames (l : List (_root_.String × List _root_.String × Expr)) (i : _root_.Nat) : List _root_.String :=
  (l.drop (i + 1)).map (·.1)

/-- `laterAt?` from its parts, so that the names after a definition as long as a kernel check
can hold (`all_take`) are each a check of their own. -/
theorem laterAt?_of {l : List (_root_.String × List _root_.String × Expr)} {i : _root_.Nat}
    (hs : laterSelf? l i = true) (hn : (laterNames l i).all (laterName? l i) = true) : laterAt? l i = true := by
  unfold laterSelf? at hs
  unfold laterNames laterName? at hn
  rw [← List.tail_drop] at hn
  unfold laterAt?
  cases e : l.drop i with
  | nil => rfl
  | cons q post =>
    rw [e] at hs hn
    simp only [List.tail_cons, List.head?_cons, Option.all_some] at hs hn
    simp only [hn, hs, Bool.and_self]

/-- `laterUses?` a definition at a time, each a kernel check of its own: one
check of every pair runs out of memory past some two hundred definitions. -/
theorem laterUses?_at {l : List (_root_.String × List _root_.String × Expr)} {i : _root_.Nat} (h : laterAt? l i = true)
    (h' : laterUses? (l.drop (i + 1)) = true) : laterUses? (l.drop i) = true := by
  rw [← List.tail_drop] at h'
  unfold laterAt? at h
  cases e : l.drop i with
  | nil => rfl
  | cons q post =>
    rw [e] at h h'
    simp only [laterUses?, h, Bool.true_and]
    exact h'

/-- Whether a module is `Plain`. -/
def plain? (mods : List Module) : _root_.Nat → Module → Bool
  | 0, _ => false
  | n + 1, m => m.instances.all (fun i => (mods.find? (·.name == i.module)).isNone) && m.locals.isEmpty && m.defs.all (fun q => !decide ("$capture" ∈ q.2.2.uses)) &&
      m.extends_.all fun x => match mods.find? (·.name == x) with
        | some e => plain? mods n e
        | none => true

theorem plain?_sound {mods : List Module} : ∀ {n m}, plain? mods n m = true → Plain mods n m
  | 0, _, h => by cases h
  | n + 1, m, h => by
    simp only [plain?, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, Option.isNone_iff_eq_none] at h
    obtain ⟨⟨⟨hi, hl⟩, hc⟩, he⟩ := h
    refine ⟨hi, hl, hc, fun x hx e hf => plain?_sound ?_⟩
    have := he x hx
    simp only [hf] at this
    exact this

/-- Whether a module is `PlainL`. -/
def plainL? (mods : List Module) : _root_.Nat → Module → Bool
  | 0, _ => false
  | n + 1, m => m.instances.all (fun i => (mods.find? (·.name == i.module)).isNone) &&
      m.defs.all (fun q => !decide ("$capture" ∈ q.2.2.uses)) &&
      decide ((flatL mods (n + 1) m).map (·.1)).Nodup && laterUses? (flatL mods (n + 1) m) &&
      m.locals.all (fun x => (m.defs.map (·.1)).contains x) && partsOk? mods n m && ownOk? mods n m &&
      hideOk? m (flatL mods (n + 1) m) &&
      m.extends_.all fun x => match mods.find? (·.name == x) with
        | some e => plainL? mods n e
        | none => true

theorem plainL?_sound {mods : List Module} : ∀ {n m}, plainL? mods n m = true → PlainL mods n m
  | 0, _, h => by cases h
  | n + 1, m, h => by
    simp only [plainL?, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not, Option.isNone_iff_eq_none, List.contains_iff_mem] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hi, hc⟩, hn⟩, hl⟩, hloc⟩, hp⟩, ho⟩, hh⟩, he⟩ := h
    refine ⟨hi, hc, hn, laterUses?_sound hl, hloc, hp, ho, hh, fun x hx e hf => plainL?_sound ?_⟩
    have := he x hx
    simp only [hf] at this
    exact this

/-- The names the flattening of the modules `m` extends hides. -/
def hidExt (mods : List Module) (k : _root_.Nat) (m : Module) : List _root_.String :=
  ((extFlat mods k m).map (·.1)).filter fun y => !(extVis mods k m).contains y

theorem hidExt_mem {mods : List Module} {k : _root_.Nat} {m : Module} {B : List _root_.String} :
    ∀ y ∈ (extFlat mods k m).map (·.1), y ∉ extVis mods k m → (B ++ hidExt mods k m).contains y = true :=
  fun y hy hv => by
    simp only [List.contains_iff_mem, List.mem_append, hidExt, List.mem_filter]
    exact .inr ⟨hy, by simpa [List.contains_iff_mem] using hv⟩

/-- Whether a module is `Scoped` in `N`. -/
def scoped? (mods : List Module) (N : List _root_.String) : _root_.Nat → Module → Bool
  | 0, _ => false
  | n + 1, m => m.defs.all (fun q => N.all fun y => !mentions? y q.2.2 || decide (y ∈ (flatPlain mods (n + 1) m).map (·.1))) &&
      m.extends_.all fun x => match mods.find? (·.name == x) with
        | some e => scoped? mods N n e
        | none => true

theorem scoped?_sound {mods : List Module} {N : List _root_.String} : ∀ {n m}, scoped? mods N n m = true → Scoped mods N n m
  | 0, _, h => by cases h
  | n + 1, m, h => by
    simp only [scoped?, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    obtain ⟨hd, he⟩ := h
    refine ⟨fun q hq y hm hy => ?_, fun x hx e hf => scoped?_sound ?_⟩
    · rcases hd q hq y hy with h | h
      · rw [mentions?_complete hm] at h; cases h
      · exact h
    · have := he x hx
      simp only [hf] at this
      exact this

/-- The names of `N` a module with the names `own` lacks, and none where it lacks none, as a
root module. -/
def scopedFresh (N own : List _root_.String) : List _root_.String :=
  if N == own then [] else N.filter (!own.contains ·)

/-- Of a definition: it mentions none of the names `F`. -/
def scopedDef? (F : List _root_.String) (q : _root_.String × List _root_.String × Expr) : Bool :=
  F.all fun y => !mentions? y q.2.2

/-- What `scopedFast?` checks of `m` alone, not of what it extends. -/
def scopedHere? (mods : List Module) (N : List _root_.String) (n : _root_.Nat) (m : Module) : Bool :=
  m.defs.all (scopedDef? (scopedFresh N ((flatPlain mods n m).map (·.1))))

/-- `scoped?` as the kernel can run it: only the names of `N` the module
lacks are looked for, and where it lacks none, as a root module, no body is
read. -/
def scopedFast? (mods : List Module) (N : List _root_.String) : _root_.Nat → Module → Bool
  | 0, _ => false
  | n + 1, m =>
      scopedHere? mods N (n + 1) m &&
      m.extends_.all fun x => match mods.find? (·.name == x) with
        | some e => scopedFast? mods N n e
        | none => true

theorem scoped?_fast (mods : List Module) (N : List _root_.String) : ∀ n m, scoped? mods N n m = scopedFast? mods N n m
  | 0, _ => rfl
  | n + 1, m => by
    simp only [scoped?, scopedFast?, scoped?_fast mods N n]
    congr 1
    unfold scopedHere? scopedDef? scopedFresh
    generalize (flatPlain mods (n + 1) m).map (·.1) = own
    have e : (if N == own then [] else N.filter (!own.contains ·)) = N.filter (!own.contains ·) := by
      split
      · next h =>
        cases eq_of_beq h
        exact (List.filter_eq_nil_iff.2 fun y hy => by simpa using hy).symm
      · rfl
    rw [e, Bool.eq_iff_iff]
    simp only [List.all_eq_true, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      List.contains_eq_mem, decide_eq_false_iff_not]
    constructor
    · intro h q hq y ⟨hy, hn⟩
      exact (h q hq y hy).resolve_right hn
    · intro h q hq y hy
      by_cases ho : y ∈ own
      · exact .inr ho
      · exact .inl (h q hq y ⟨hy, ho⟩)

/-- Whether instance `i` of `n` renames none of `S` and makes no name of it. -/
def untouched? (i : Instance) (n : Module) (S : List _root_.String) : Bool :=
  let own := n.vars ++ n.consts ++ n.defs.map (·.1)
  S.all (fun y => !own.contains y) && own.all fun x => !S.contains (instInner i n x)

theorem untouched?_sound {i : Instance} {n : Module} {S : List _root_.String} (h : untouched? i n S = true) :
    Untouched (instR i n) S := by
  simp only [untouched?, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun y hy => ?_, fun x x' hr hm => ?_⟩
  · simp only [instR, h1 y hy]; rfl
  · unfold instR at hr
    split at hr
    · next hc =>
      cases hr
      have := h2 x (List.contains_iff_mem.1 hc)
      rw [List.contains_iff_mem.2 hm] at this
      cases this
    · cases hr

/-- Every name `e` has: each it mentions is one (`mentions_allNames`). -/
def allNames : Expr → List _root_.String
  | .bool _ | .int _ | .str _ => []
  | .lambda ps e => ps ++ allNames e
  | .name y => [y]
  | .op o args => o :: args.attach.flatMap fun ⟨a, _⟩ => allNames a
  | .bind _ _ s body => "SelectSeq" :: allNames s ++ allNames body
  | .letIn _ ps d body => ps ++ allNames d ++ allNames body
  | .record fs => fs.attach.flatMap fun ⟨fe, _⟩ => allNames fe.2
  | .recordSet fs => fs.attach.flatMap fun ⟨fe, _⟩ => allNames fe.2
  | .except f us => allNames f ++
      us.attach.flatMap fun ⟨q, _⟩ => (q.1.attach.flatMap fun ⟨k, _⟩ => allNames k) ++ allNames q.2
  | .case arms other => (arms.attach.flatMap fun ⟨a, _⟩ => allNames a.1 ++ allNames a.2) ++
      match other with
      | some o => allNames o
      | none => []
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ args›; omega)
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ fs›; cases fe; simp at *; omega)
    | (have h1 := List.sizeOf_lt_of_mem ‹_ ∈ us›; have h2 := List.sizeOf_lt_of_mem ‹_ ∈ q.1›; cases q;
       simp at *; omega)
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ us›; cases q; simp at *; omega)
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ arms›; cases a; simp at *; omega)

theorem mentions_allNames {x : _root_.String} {e : Expr} (h : Mentions x e) : x ∈ allNames e := by
  induction h with
  | name => unfold allNames; simp
  | op => unfold allNames; simp
  | arg ha _ ih => unfold allNames; simp only [List.mem_cons, List.mem_flatMap]; exact .inr ⟨⟨_, ha⟩, by simp, ih⟩
  | bindSet _ ih => unfold allNames; simp [ih]
  | bindBody _ _ ih => unfold allNames; simp [ih]
  | select hx => unfold allNames; simp [hx]
  | param hx => unfold allNames; simp [hx]
  | letDef _ ih => unfold allNames; simp [ih]
  | letBody _ _ ih => unfold allNames; simp [ih]
  | field hm _ ih => unfold allNames; simp only [List.mem_flatMap]; exact ⟨⟨_, hm⟩, by simp, ih⟩
  | fieldSet hm _ ih => unfold allNames; simp only [List.mem_flatMap]; exact ⟨⟨_, hm⟩, by simp, ih⟩
  | exceptFcn _ ih => unfold allNames; simp [ih]
  | exceptKey hq hk _ ih =>
    unfold allNames; simp only [List.mem_append, List.mem_flatMap]
    exact .inr ⟨⟨_, hq⟩, by simp, .inl ⟨⟨_, hk⟩, by simp, ih⟩⟩
  | exceptVal hq _ ih =>
    unfold allNames; simp only [List.mem_append, List.mem_flatMap]; exact .inr ⟨⟨_, hq⟩, by simp, .inr ih⟩
  | @guard arms other a ha _ ih =>
    have hA : x ∈ arms.attach.flatMap fun ⟨a, _⟩ => allNames a.1 ++ allNames a.2 := by
      simp only [List.mem_flatMap]; exact ⟨⟨_, ha⟩, by simp, by simp [ih]⟩
    cases other <;> (unfold allNames; exact List.mem_append_left _ hA)
  | @arm arms other a ha _ ih =>
    have hA : x ∈ arms.attach.flatMap fun ⟨a, _⟩ => allNames a.1 ++ allNames a.2 := by
      simp only [List.mem_flatMap]; exact ⟨⟨_, ha⟩, by simp, by simp [ih]⟩
    cases other <;> (unfold allNames; exact List.mem_append_left _ hA)
  | other _ ih => unfold allNames; simp [ih]
  | lamParam hx => unfold allNames; simp [hx]
  | lamBody _ ih => unfold allNames; simp [ih]

variable {U : Type _} {M : Model U}

theorem constScope_lookup {ι : _root_.String → U} {Γ : List (_root_.String × Val)} {y : _root_.String} :
    (∃ d, (M.constScope ι Γ).lookup y = some (.exp d)) ∨ (y ∉ Γ.map (·.1) ∧ (M.constScope ι Γ).lookup y = none) := by
  unfold constScope
  induction Γ with
  | nil => exact .inr ⟨by simp, rfl⟩
  | cons p Γ ih =>
    simp only [List.map_cons, List.lookup]
    by_cases e : y = p.1
    · subst e; exact .inl ⟨fun _ => M.ofVal ι p.2, by simp⟩
    · have : (y == p.1) = false := by simpa using e
      simp only [this]
      rcases ih with h | ⟨h1, h2⟩
      · exact .inl h
      · exact .inr ⟨by simp [e, h1], h2⟩

omit M in
theorem not_mem_iff_contains {l : List _root_.String} {y : _root_.String} : l.contains y = false ↔ y ∉ l := by
  constructor
  · intro h hm; rw [List.contains_iff_mem.2 hm] at h; cases h
  · intro h; cases hc : l.contains y
    · rfl
    · exact absurd (List.contains_iff_mem.1 hc) h

theorem constScope_none {ι : _root_.String → U} {Γ : List (_root_.String × Val)} {y : _root_.String}
    (h : y ∉ Γ.map (·.1)) : (M.constScope ι Γ).lookup y = none := by
  rcases constScope_lookup (M := M) (ι := ι) (Γ := Γ) (y := y) with ⟨d, hd⟩ | ⟨_, hn⟩
  · unfold constScope at hd
    obtain ⟨p, hp, e⟩ : ∃ p ∈ Γ, p.1 = y := by
      induction Γ with
      | nil => cases hd
      | cons p Γ ih =>
        simp only [List.map_cons, List.lookup] at hd
        by_cases e : y = p.1
        · exact ⟨p, .head _, e.symm⟩
        · have : (y == p.1) = false := by simpa using e
          simp only [this] at hd
          obtain ⟨q, hq, e'⟩ := ih (fun h' => h (by simp [h'])) hd
          exact ⟨q, .tail _ hq, e'⟩
    exact absurd (List.mem_map.2 ⟨p, hp, e⟩) h
  · exact hn

/-- A scope that binds each name of `Γ` to a value, each name of `Θ` (the
operator constants) to a meaning, and no other name: as `constScope` binds
the constants, and `constsScope` the operator constants. -/
def ValScope {U : Type _} (κ : Scope U) (Γ Θ : List _root_.String) : Prop :=
  ∀ y, (y ∈ Γ ∧ ∃ d, κ.lookup y = some (.exp d)) ∨ (y ∈ Θ ∧ y ∉ Γ ∧ ∃ m, κ.lookup y = some m) ∨
    (y ∉ Γ ∧ y ∉ Θ ∧ κ.lookup y = none)

theorem ValScope.none {κ : Scope U} {Γ Θ : List _root_.String} (h : ValScope κ Γ Θ) {y : _root_.String}
    (hy : y ∉ Γ) (hy' : y ∉ Θ) : κ.lookup y = none :=
  (h y).elim (fun h' => absurd h'.1 hy) fun h' => h'.elim (fun h'' => absurd h''.1 hy') (·.2.2)

/-- The operator constants `Θ` are bound. -/
theorem ValScope.op {κ : Scope U} {Γ Θ : List _root_.String} (h : ValScope κ Γ Θ) {y : _root_.String}
    (hy : y ∈ Θ) : ∃ m, κ.lookup y = some m :=
  (h y).elim (fun ⟨_, d, hd⟩ => ⟨_, hd⟩) fun h' => h'.elim (fun ⟨_, _, m, hm⟩ => ⟨m, hm⟩) fun h'' => absurd hy h''.2.1

theorem constScope_val {ι : _root_.String → U} {Γ : List (_root_.String × Val)} :
    ValScope (M.constScope ι Γ) (Γ.map (·.1)) [] := fun y => by
  by_cases hy : y ∈ Γ.map (·.1)
  · rcases constScope_lookup (M := M) (ι := ι) (Γ := Γ) (y := y) with h | h
    · exact .inl ⟨hy, h⟩
    · exact absurd hy h.1
  · exact .inr (.inr ⟨hy, List.not_mem_nil, constScope_none hy⟩)

/-- Of the names of `D` over constants `Γ` and the prelude: `y` a value. -/
def isExp? (D : List (_root_.String × List _root_.String × Expr)) (Γ : List _root_.String) (y : _root_.String) : Bool :=
  D.any (fun q => q.1 == y && q.2.1.isEmpty) || (!(D.map (·.1)).contains y && Γ.contains y)

/-- `y` only the prelude's, if anything. -/
def bare? (D : List (_root_.String × List _root_.String × Expr)) (Γ : List _root_.String) (y : _root_.String) : Bool :=
  !(D.map (·.1)).contains y && !Γ.contains y

theorem lookup_def {σ : Scope U} {D : List (_root_.String × List _root_.String × Expr)} {q}
    (hnd : (D.map (·.1)).Nodup) (hq : q ∈ D) :
    ∃ pre, (M.scopeOf σ D).lookup q.1 = some (M.meaningOf (M.scopeOf σ pre) q.1 q.2.1 q.2.2) := by
  obtain ⟨pre, post, e⟩ := List.append_of_mem hq
  refine ⟨pre, scopeOf_at (ps := q.2.1) (d := q.2.2) e ?_⟩
  rw [e, List.map_append, List.map_cons] at hnd
  exact ((List.nodup_append.1 hnd).2.1 |> fun h => (List.nodup_cons.1 h).1)

theorem isExp?_val {κ : Scope U} {Γ Θ : List _root_.String}
    {D : List (_root_.String × List _root_.String × Expr)} {y : _root_.String}
    (hκ : ValScope κ Γ Θ) (hnd : (D.map (·.1)).Nodup) (h : isExp? D Γ y = true) :
    ∃ d, (M.scopeOf (κ ++ M.preludeScope) D).lookup y = some (.exp d) := by
  simp only [isExp?, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff,
    Bool.not_eq_true', not_mem_iff_contains, List.contains_iff_mem] at h
  rcases h with ⟨q, hq, rfl, hp⟩ | ⟨hD, hΓ⟩
  · obtain ⟨pre, e⟩ := lookup_def (M := M) (σ := κ ++ M.preludeScope) hnd hq
    rw [e]; unfold meaningOf; simp [hp]
  · rw [scopeOf_lookup hD, List.lookup_append]
    rcases hκ y with ⟨-, d, hd⟩ | ⟨_, h1, _⟩ | ⟨h1, _⟩
    · exact ⟨d, by rw [hd]; rfl⟩
    · exact absurd hΓ h1
    · exact absurd hΓ h1

theorem isExp?_sound {ι : _root_.String → U} {Γ : List (_root_.String × Val)}
    {D : List (_root_.String × List _root_.String × Expr)} {y : _root_.String}
    (hnd : (D.map (·.1)).Nodup) (h : isExp? D (Γ.map (·.1)) y = true) :
    ∃ d, (M.scopeOf (M.constScope ι Γ ++ M.preludeScope) D).lookup y = some (.exp d) :=
  isExp?_val (M := M) constScope_val hnd h

theorem bare?_val {κ : Scope U} {Γ Θ : List _root_.String}
    {D : List (_root_.String × List _root_.String × Expr)} {y : _root_.String}
    (hκ : ValScope κ Γ Θ) (h : bare? D (Γ ++ Θ) y = true) :
    (M.scopeOf (κ ++ M.preludeScope) D).lookup y = M.preludeScope.lookup y := by
  simp only [bare?, Bool.and_eq_true, Bool.not_eq_true', not_mem_iff_contains, List.contains_append,
    Bool.or_eq_false_iff] at h
  rw [scopeOf_lookup h.1, List.lookup_append]
  rw [hκ.none h.2.1 h.2.2]; rfl

theorem bare?_sound {ι : _root_.String → U} {Γ : List (_root_.String × Val)}
    {D : List (_root_.String × List _root_.String × Expr)} {y : _root_.String}
    (h : bare? D (Γ.map (·.1) ++ []) y = true) :
    (M.scopeOf (M.constScope ι Γ ++ M.preludeScope) D).lookup y = M.preludeScope.lookup y :=
  bare?_val (M := M) constScope_val h

omit M in
/-- Whether each definition of `defs` mentions only names `ok` takes,
or those before it (`pre` and earlier ones of `defs`). -/
def freeAll (ok : _root_.String → Bool) (pre : List _root_.String) :
    List (_root_.String × List _root_.String × Expr) → Bool
  | [] => true
  | q :: post => (allNames q.2.2).all (fun y => !mentions? y q.2.2 || ok y || pre.contains y) &&
      freeAll ok (pre ++ [q.1]) post

omit M in
theorem freeAll_sound {ok : _root_.String → Bool} :
    ∀ {defs : List (_root_.String × List _root_.String × Expr)} {pre0 : List _root_.String},
    freeAll ok pre0 defs = true → ∀ pre q post, defs = pre ++ q :: post → ∀ y, Mentions y q.2.2 →
      ok y = true ∨ y ∈ pre0 ∨ y ∈ pre.map (·.1)
  | [], _, _, pre, q, post, e, _, _ => by cases pre <;> cases e
  | d :: defs, pre0, h, pre, q, post, e, y, hy => by
    simp only [freeAll, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hd, hr⟩ := h
    cases pre with
    | nil =>
      cases e
      rcases hd y (mentions_allNames hy) with (h | h) | h
      · rw [mentions?_complete hy] at h; cases h
      · exact .inl h
      · exact .inr (.inl (List.contains_iff_mem.1 h))
    | cons p pre =>
      cases e
      rcases freeAll_sound hr pre q post rfl y hy with h | h | h
      · exact .inl h
      · rcases List.mem_append.1 h with h | h
        · exact .inr (.inl h)
        · simp at h; subst h; exact .inr (.inr (by simp))
      · exact .inr (.inr (by simp [h]))

/-- What an expression neither `LAMBDA` nor a name of an operator in
scope means, passed to an instance: its value. -/
theorem argMeaning_exp {ρ : Scope U} {e : Expr} (hl : ∀ qs b, e ≠ .lambda qs b)
    (hn : ∀ g f, e = .name g → ρ.lookup g ≠ some (.op f)) : M.argMeaning ρ e = .exp (M.den ρ e) := by
  unfold argMeaning
  cases e with
  | lambda qs b => exact absurd rfl (hl qs b)
  | name g =>
    simp only [denArgs]
    cases h : ρ.lookup g with
    | none => rfl
    | some m => cases m with
      | exp d => rfl
      | op f => exact absurd h (hn g f rfl)
  | _ => rfl

/-- A constant an instance keeps (`WITH c <- c`) is kept where `ρ` gives
it a value. -/
theorem kept_of_exp {ρ : Scope U} {c : _root_.String} {d : Exp U} (h : ρ.lookup c = some (.exp d)) :
    ρ.lookup c = some (M.substMeaning 0 ρ (.name c)) := by
  unfold substMeaning; rw [if_pos rfl]; simp [den, h]

omit M in
theorem instEs_kept {i : Instance} {c : _root_.String} (h : instKept i c = true) : instEs i c = .name c := by
  unfold instKept at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨-, h⟩ := h
  split at h
  · next y e => rw [e]; simp at h; rw [h]
  · cases h

omit M in
/-- Whether nothing binds `y` at the scope `D` and the constants `Γ` make,
nor the prelude. -/
def unbound? (D : List (_root_.String × List _root_.String × Expr)) (Γ : List _root_.String) (y : _root_.String) : Bool :=
  bare? D Γ y && !(prelude.map (·.1)).contains y

theorem unbound?_val {κ : Scope U} {Γ Θ : List _root_.String}
    {D : List (_root_.String × List _root_.String × Expr)} {y : _root_.String}
    (hκ : ValScope κ Γ Θ) (h : unbound? D (Γ ++ Θ) y = true) :
    (M.scopeOf (κ ++ M.preludeScope) D).lookup y = none := by
  simp only [unbound?, Bool.and_eq_true, Bool.not_eq_true'] at h
  rw [bare?_val hκ h.1, preludeScope_none (not_mem_iff_contains.1 h.2)]

theorem unbound?_sound {ι : _root_.String → U} {Γ : List (_root_.String × Val)}
    {D : List (_root_.String × List _root_.String × Expr)} {y : _root_.String}
    (h : unbound? D (Γ.map (·.1) ++ []) y = true) :
    (M.scopeOf (M.constScope ι Γ ++ M.preludeScope) D).lookup y = none :=
  unbound?_val (M := M) constScope_val h

omit M in
/-- Whether a name `c` an instance of `n'` keeps, which nothing binds, is
applied nowhere it is read: then it means its free reading. -/
def keptFree? (i : Instance) (n' : Module) (c : _root_.String) : Bool :=
  c != "SelectSeq" && (instanceDefs i n').all (fun q => !(opNames q.2.2).contains c) &&
    ((n'.vars ++ n'.consts).all fun c' => !(opNames (instEs i c')).contains c) &&
    ((n'.vars ++ n'.consts).filter (!instKept i ·)).all fun c' => !(opNames (instSub i n' c').2).contains c

/-- A name `D` defines is bound in its scope. -/
theorem scopeOf_bound {ρ : Scope U} {D : List (_root_.String × List _root_.String × Expr)} {y : _root_.String}
    (h : D.any (·.1 == y) = true) : ∃ m, (M.scopeOf ρ D).lookup y = some m := by
  obtain ⟨q, hq, e⟩ := List.any_eq_true.1 h
  refine lookup_some_of_mem ?_
  rw [scopeOf_names, List.mem_append, List.mem_reverse]
  exact .inl (List.mem_map.2 ⟨q, hq, by simpa using e⟩)

omit M in
theorem opParams_length (k : _root_.Nat) : (opParams k).length = k := by simp [opParams]

/-- The prelude's operators are bound where the definitions are. -/
theorem scopeOf_prelude {κ : Scope U} {D : List (_root_.String × List _root_.String × Expr)} {y : _root_.String}
    (h : prelude.any (·.1 == y) = true) : ∃ m, (M.scopeOf (κ ++ M.preludeScope) D).lookup y = some m := by
  have keys : ∀ (l : List (_root_.String × List _root_.String × Expr)) (ρ : Scope U),
      (l.foldl (fun ρ (x, ps, d) =>
        (x, if ps.isEmpty then .exp (M.den ρ d) else .op fun as => M.den (M.bindParams ps as ++ ρ) d) :: ρ) ρ).map (·.1)
        = (l.map (·.1)).reverse ++ ρ.map (·.1) := by
    intro l; induction l with
    | nil => simp
    | cons q l ih => intro ρ; rw [List.foldl_cons, ih]; simp
  obtain ⟨q, hq, e⟩ := List.any_eq_true.1 h
  refine lookup_some_of_mem ?_
  rw [scopeOf_names, List.mem_append, List.map_append, List.mem_append, preludeScope, keys]
  exact .inr (.inr (List.mem_append_left _ (List.mem_reverse.2 (List.mem_map.2 ⟨q, hq, by simpa using e⟩))))

/-- The operator constants are bound where the definitions are. -/
theorem scopeOf_op {κ : Scope U} {Γ Θ : List _root_.String} {D : List (_root_.String × List _root_.String × Expr)}
    {y : _root_.String} (hκ : ValScope κ Γ Θ) (h : Θ.contains y = true) :
    ∃ m, (M.scopeOf (κ ++ M.preludeScope) D).lookup y = some m := by
  by_cases hD : y ∈ D.map (·.1)
  · exact scopeOf_bound (List.any_eq_true.2 (by
      obtain ⟨q, hq, e⟩ := List.mem_map.1 hD
      exact ⟨q, hq, by simpa using e⟩))
  · obtain ⟨m, hm⟩ := hκ.op (List.contains_iff_mem.1 h)
    exact ⟨m, by rw [scopeOf_lookup hD, List.lookup_append, hm]; rfl⟩

omit M in
/-- Whether what the flattening defines for `c` (`instSub`) means what
`c` does in the module: for a constant declared with `k > 0` arguments,
a `LAMBDA` of `k` parameters or a name bound here (to a definition, to
an operator of the prelude, to an operator constant `Θ` or to an instance's parameter); else any expression, its value. -/
def subOk? (mods : List Module) (n : _root_.Nat) (N : Module) (i : Instance) (n' : Module)
    (D : List (_root_.String × List _root_.String × Expr)) (Θ : List _root_.String) (c : _root_.String) : Bool :=
  declaredArity mods n N c == (n'.arities.lookup c).getD 0 &&
  match instEs i c, (n'.arities.lookup c).getD 0 with
  | .lambda qs b, k@(_ + 1) => qs.length == k && decide (opParams k).Nodup &&
      (opParams k).all fun p => !qs.contains p && !mentions? p b
  | .name y, k@(_ + 1) => !(opParams k).contains y && decide (opParams k).Nodup &&
      (i.params.contains y || D.any (·.1 == y) || prelude.any (·.1 == y) || Θ.contains y)
  | .lambda _ _, 0 => false
  | _, 0 => true
  | _, _ + 1 => false

theorem subOk?_val {mods : List Module} {n : _root_.Nat} {N : Module} {i : Instance} {n' : Module}
    {D : List (_root_.String × List _root_.String × Expr)} {Θ : List _root_.String} {ρ : Scope U}
    (hb : ∀ y, (i.params.contains y || D.any (·.1 == y) || prelude.any (·.1 == y) || Θ.contains y) = true →
      ∃ m, ρ.lookup y = some m)
    {c : _root_.String} (h : subOk? mods n N i n' D Θ c = true) :
    M.plainMeaning ρ (instSub i n' c).1 (instSub i n' c).2 = M.substMeaning (declaredArity mods n N c) ρ (instEs i c) := by
  unfold subOk? at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hk, h⟩ := h
  rw [hk]
  unfold instSub substDef
  revert h
  generalize instEs i c = e
  generalize (n'.arities.lookup c).getD 0 = k
  intro h
  cases e
  case lambda qs b =>
    cases k with
    | zero => cases h
    | succ k =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true'] at h
      obtain ⟨⟨hq, hpn⟩, hps⟩ := h
      simp only [Nat.succ_eq_add_one] at hq hpn hps
      dsimp only
      rw [show k + 1 = qs.length from hq.symm] at hpn hps ⊢
      have e := subst_of_plain (M := M) (ρ := ρ) (e := .lambda qs b) (body := letsOf (qs.zip (opParams qs.length)) b)
        (fun e => by simp [opParams] at e; simp [e] at hq) (lambdaEntry_meaning (opParams_length _) (fun e => by simp [e] at hq) hpn
          (fun p hp hq' => by have := (hps p hp).1; rw [List.contains_iff_mem.2 hq'] at this; cases this)
          fun z hz hzp => by have := (hps z hzp).2; rw [mentions?_complete hz] at this; cases this)
      rwa [opParams_length] at e
  case name y =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
      obtain ⟨⟨hy, hpn⟩, hbd⟩ := h
      obtain ⟨m, hm⟩ := hb y hbd
      have e := nameEntry_meaning (M := M) (ps := opParams (k + 1)) (by simp [opParams]) hpn
        (fun hm => by rw [List.contains_iff_mem.2 hm] at hy; cases hy) hm
      rwa [opParams_length] at e
  all_goals cases k <;> first | rfl | cases h

omit M in
theorem twinOf_eta (xs : List _root_.String) (N : Module) : twinOf xs N = { N with defs := (twinOf xs N).defs } := by
  dsimp only [twinOf]; split <;> rfl

/-- Whether two lists of definitions are the same, in order. -/
def sameDefs? : List (_root_.String × List _root_.String × Expr) → List (_root_.String × List _root_.String × Expr) → Bool
  | [], [] => true
  | p :: a, q :: b => p.1 == q.1 && p.2.1 == q.2.1 && p.2.2.same q.2.2 && sameDefs? a b
  | _, _ => false

omit M in
theorem sameDefs?_sound : ∀ {a b}, sameDefs? a b = true → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | (x, ps, d) :: a, (y, qs, e) :: b, h => by
    simp only [sameDefs?, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    rw [h1, h2, Expr.eq_of_same _ h3, sameDefs?_sound h4]

/-- Whether the twin of `N` (§17.8) is `N`: it has no `ENABLED`, or is a
twin already (`modSem_twin`). -/
def untwinned? (mods : List Module) (n : _root_.Nat) (N : Module) : Bool :=
  sameDefs? (twinMod mods n N).defs N.defs

omit M in
theorem untwinned?_sound {mods : List Module} {n : _root_.Nat} {N : Module} (h : untwinned? mods n N = true) :
    twinMod mods n N = N := by
  have e : twinMod mods n N = { N with defs := (twinMod mods n N).defs } := by
    exact (twinOf_eta _ N :)
  rw [e, sameDefs?_sound h]

omit M in
/-- Whether the twin of `N` (§17.8) reads as `N` written (`FlatOf.plainTw`): `N` extends no module of
`mods` and is plain, so is its twin, which runs as a sequence and defines each as `N` does but for
`WF_v(A)` written `[](...)` (`twDefs?`), and none of them, nor what `N` declares, is `WF_` or `[]`. -/
def twinReads? (mods : List Module) (n : _root_.Nat) (N : Module) : Bool :=
  plain? mods n (twinMod mods n N) && laterUses? (flatPlain mods n (twinMod mods n N)) &&
  N.extends_.all (fun x => (mods.find? (·.name == x)).isNone) &&
  twDefs? N.defs (twinMod mods n N).defs && twApart? N.defs && (declared mods n N).all (!twNames.contains ·)

omit M in
/-- Whether instance `i` of `N` (`n'` flattened) is as `InstOk` takes it,
where definitions `D` are in scope over constants `Γ` and operator constants `Θ`. -/
def instOk? (mods : List Module) (n : _root_.Nat) (nt : Bool) (i : Instance) (N n' : Module)
    (D : List (_root_.String × List _root_.String × Expr)) (Γ Θ : List _root_.String) : Bool :=
  let decl := n'.vars ++ n'.consts
  let dn := n'.defs.map (·.1)
  let own := decl ++ dn
  let rest := decl.filter (!instKept i ·)
  i.params.isEmpty && (plain? mods n N && scoped? mods ((flatPlain mods n N).map (·.1)) n N && (untwinned? mods n N || twinReads? mods n N) || plainL? mods n N && untwinned? mods n N || nt) &&
  sameDefs? (instEnabledAll i.module (instXs i n') n'.defs n'.defs) n'.defs && decide decl.Nodup &&
  decide dn.Nodup &&
  decl.all (fun c => !dn.contains c) && decl.all (fun c => dn.all fun x => instInner i n' c != instPre i ++ x) &&
  decl.all (fun c => !instKept i c || (!(substNames i n').contains c &&
    (isExp? D Γ c || unbound? D (Γ ++ Θ) c && keptFree? i n' c))) &&
  decl.all (fun c => !instKept i c || declaredArity mods n N c == 0) &&
  rest.all (fun c => (substNames i n').all fun z => (instSub i n' c).1.contains z || !mentions? z (instSub i n' c).2) &&
  rest.all (subOk? mods n N i n' D Θ) &&
  laterUses? n'.defs &&
  freeAll (fun y => decl.contains y || (!(decl.map (instInner i n')).contains y && bare? D (Γ ++ Θ) y)) [] n'.defs &&
  untouched? i n' ["@", "$self", "$any", "SelectSeq"] &&
  n'.defs.all fun q => untouched? i n' q.2.2.binders && untouched? i n' q.2.1 &&
    (allNames q.2.2).all fun z => !mentions? z q.2.2 || own.contains z || own.all fun y => instInner i n' y != z

theorem twinReads?_flatOf {mods : List Module} {n : _root_.Nat} {i : Instance} {N n' : Module}
    (hp : plain? mods n N = true) (hs : scoped? mods ((flatPlain mods n N).map (·.1)) n N = true)
    (hnd : (n'.defs.map (·.1)).Nodup) (h : twinReads? mods n N = true) : M.FlatOf mods n i N n' := by
  simp only [twinReads?, Bool.and_eq_true, List.all_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨hK, hl⟩, hx⟩, hd⟩, ha⟩, hc⟩ := h
  exact FlatOf.plainTw (plain?_sound hp) (scoped?_sound hs) hnd (plain?_sound hK) (laterUses?_sound hl)
    (fun x hx' => by simpa using hx x hx') hd ha fun c hc' => not_mem_iff_contains.1 (hc c hc')

theorem instOk?_val {mods : List Module} {n : _root_.Nat} {i : Instance} {N n' : Module}
    {D : List (_root_.String × List _root_.String × Expr)} {κ : Scope U} {Γ Θ : List _root_.String}
    {nt : Bool} (hnt : nt = true → M.FlatOf mods n i N n')
    (hκ : ValScope κ Γ Θ) (hnd : (D.map (·.1)).Nodup) (h : instOk? mods n nt i N n' D Γ Θ = true) :
    M.InstOk mods n i N n' (M.scopeOf (κ ++ M.preludeScope) D) := by
  simp only [instOk?, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq, List.isEmpty_iff,
    Bool.not_eq_true', bne_iff_ne, ne_eq, and_assoc] at h
  obtain ⟨hp, hsrc, hen, hdn, hdfn, hdis, hap, hkp, hka, hsub, hval, hlat, hfree, hspec, hbind⟩ := h
  have hflat : M.FlatOf mods n i N n' := by
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hsrc
    rcases hsrc with (⟨⟨hp', hs'⟩, htw | htw⟩ | ⟨h, htw⟩) | h
    · exact FlatOf.plain (plain?_sound hp') (scoped?_sound hs') hdfn (laterUses?_sound hlat) (untwinned?_sound htw)
    · exact twinReads?_flatOf hp' hs' hdfn htw
    · exact FlatOf.plainL (plainL?_sound h) hdfn (laterUses?_sound hlat) (untwinned?_sound htw)
    · exact hnt h
  refine ⟨hp, hflat,
    sameDefs?_sound hen, hdn, hdfn,
    fun c hc hm => ?_, hap, fun c hc hk => ?_, fun c hc hk => by simpa [hk] using hka c hc,
    fun c hc hk hnone => ?_, fun c hc hk hnone c' hc' => ?_,
    fun c hc z hz hp hm => ?_, fun c hc => subOk?_val (fun y hy => by
      simp only [hp, List.contains_nil, Bool.false_or, Bool.or_eq_true] at hy
      rcases hy with (hy | hy) | hy
      · exact scopeOf_bound hy
      · exact scopeOf_prelude hy
      · exact scopeOf_op hκ hy) (hval c hc),
    laterUses?_sound hlat, fun pre q post e y hy => ?_, untouched?_sound hspec, fun q hq => ?_⟩
  · have := hdis c hc; rw [List.contains_iff_mem.2 hm] at this; cases this
  · have := hkp c hc
    rw [hk] at this
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at this
    refine ⟨not_mem_iff_contains.1 this.1, this.2.imp (fun he => ?_) fun hu => unbound?_val hκ hu.1⟩
    obtain ⟨d, hd⟩ := isExp?_val hκ hnd he
    have h0 : declaredArity mods n N c = 0 := by simpa [hk] using hka c hc
    rw [instEs_kept hk, h0]; exact kept_of_exp hd
  · have := hkp c hc
    rw [hk] at this
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at this
    rcases this.2 with he | ⟨-, hf⟩
    · obtain ⟨d, hd⟩ := isExp?_val hκ hnd he
      rw [hnone] at hd; cases hd
    · simp only [keptFree?, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, Bool.not_eq_true'] at hf
      refine ⟨hf.1.1.1, fun q hq ha => ?_, fun c' hc' ha => ?_⟩
      · have := hf.1.1.2 q hq; rw [List.contains_iff_mem.2 (applies_opNames ha)] at this; cases this
      · have := hf.1.2 c' hc'; rw [List.contains_iff_mem.2 (applies_opNames ha)] at this; cases this
  · intro ha
    have := hkp c hc
    rw [hk] at this
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at this
    rcases this.2 with he | ⟨-, hf⟩
    · obtain ⟨d, hd⟩ := isExp?_val hκ hnd he
      rw [hnone] at hd; cases hd
    · simp only [keptFree?, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hf
      have := hf.2 c' hc'; rw [List.contains_iff_mem.2 (applies_opNames ha)] at this; cases this
  · have := hsub c hc z hm
    simp only [Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at this
    rcases this with h | h
    · exact hp h
    · rw [mentions?_complete hz] at h; cases h
  · rcases freeAll_sound hfree pre q post e y hy with h | h | h
    · simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem] at h
      rcases h with h | ⟨h1, h2⟩
      · exact .inl (.inl h)
      · exact .inl (.inr ⟨not_mem_iff_contains.1 h1, bare?_val hκ h2⟩)
    · cases h
    · exact .inr h
  · obtain ⟨h1, h2, h3⟩ := hbind q hq
    refine ⟨untouched?_sound h1, untouched?_sound h2, fun z hz hr y hy => ?_⟩
    have h := h3 z (mentions_allNames hz)
    rw [mentions?_complete hz] at h
    unfold instR at hr hy
    split at hr
    · cases hr
    · next hz' =>
      split at hy
      · next hy' =>
        cases hy
        simp only [Bool.not_true, Bool.false_or, Bool.not_eq_true] at hz'
        simp only [hz', Bool.not_true, Bool.false_or, List.all_eq_true] at h
        have := h y (List.contains_iff_mem.1 hy')
        simp at this
      · cases hy

omit M in
/-- Whether what the flattening of an instance with parameters defines
for `c` (`instSub`) means what `c` does, under any values of the
parameters: as `subOk?`, its parameters named apart from the instance's;
a constant of arity 0 not declared to take arguments. -/
def subOkP? (mods : List Module) (n : _root_.Nat) (N : Module) (i : Instance) (n' : Module)
    (D : List (_root_.String × List _root_.String × Expr)) (Θ : List _root_.String) (c : _root_.String) : Bool :=
  (instSub i n' c).1.all (fun x => !i.params.contains x && x != instInner i n' c) &&
  instK n' c == (instSub i n' c).1.length && subOk? mods n N i n' D Θ c

omit M in
theorem subOkP?_kinds {mods : List Module} {n : _root_.Nat} {N : Module} {i : Instance} {n' : Module}
    {D : List (_root_.String × List _root_.String × Expr)} {Θ : List _root_.String} {c : _root_.String}
    (h : subOkP? mods n N i n' D Θ c = true) : instK n' c = (instSub i n' c).1.length := by
  unfold subOkP? at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.2

omit M in
theorem subOkP?_apart {mods : List Module} {n : _root_.Nat} {N : Module} {i : Instance} {n' : Module}
    {D : List (_root_.String × List _root_.String × Expr)} {Θ : List _root_.String} {c : _root_.String}
    (h : subOkP? mods n N i n' D Θ c = true) : ∀ x ∈ (instSub i n' c).1, x ∉ i.params ∧ x ≠ instInner i n' c := by
  unfold subOkP? at h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at h
  intro x hx
  have := h.1.1 x hx
  exact ⟨not_mem_iff_contains.1 this.1, this.2⟩

theorem subOkP?_val {mods : List Module} {n : _root_.Nat} {N : Module} {i : Instance} {n' : Module}
    {D : List (_root_.String × List _root_.String × Expr)} {κ : Scope U} {Γ Θ : List _root_.String}
    {c : _root_.String} (hκ : ValScope κ Γ Θ) (h : subOkP? mods n N i n' D Θ c = true) (A : List (Arg U)) :
    M.plainMeaning (M.bindParams i.params A ++ M.scopeOf (κ ++ M.preludeScope) D) (instSub i n' c).1 (instSub i n' c).2 =
      M.substMeaning (declaredArity mods n N c) (M.bindParams i.params A ++ M.scopeOf (κ ++ M.preludeScope) D)
        (instEs i c) := by
  unfold subOkP? at h
  simp only [Bool.and_eq_true] at h
  refine subOk?_val (fun y hy => ?_) h.2
  simp only [Bool.or_eq_true, List.contains_iff_mem] at hy
  rcases hy with ((hy | hy) | hy) | hy
  · refine lookup_some_of_mem ?_
    rw [List.map_append, bindParams_keys, List.mem_append]
    exact .inl hy
  all_goals
    obtain ⟨v, hv⟩ : ∃ v, (M.scopeOf (κ ++ M.preludeScope) D).lookup y = some v := by
      first | exact scopeOf_bound hy | exact scopeOf_prelude hy | exact scopeOf_op hκ (List.contains_iff_mem.2 hy)
    refine lookup_some_of_mem ?_
    rw [List.map_append, List.mem_append]
    exact .inr (List.mem_map.2 ⟨(y, v), mem_of_lookup hv, rfl⟩)

omit M in
/-- Whether the parameters `#q0, …` of the `LAMBDA` a name alone with `k`
arguments is flattened to are distinct, neither fresh nor an image. -/
def qFresh? (fresh imgs : List _root_.String) (k : _root_.Nat) : Bool :=
  decide ((List.range k).map (s!"#q{·}")).Nodup &&
    ((List.range k).map (s!"#q{·}")).all fun q => !fresh.contains q && !imgs.contains q

omit M in
theorem qFresh?_sound {i : Instance} {n' : Module} {z : _root_.String}
    (h : qFresh? (instFresh i) ((n'.vars ++ n'.consts ++ n'.defs.map (·.1)).map (instInner i n')) (instK n' z) = true) :
    QFresh (instR i n') (instFresh i) (instK n') z := by
  simp only [qFresh?, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true'] at h
  refine ⟨h.1, fun q hq => ⟨not_mem_iff_contains.1 (h.2 q hq).1, fun y y' hy he => ?_⟩⟩
  unfold instR at hy
  split at hy
  · next hyc =>
    cases hy
    have h2 := (h.2 q hq).2
    rw [← he, List.contains_iff_mem.2 (List.mem_map_of_mem (List.contains_iff_mem.1 hyc))] at h2
    cases h2
  · cases hy

omit M in
/-- Whether instance `i` of `N` (`n'` flattened), with parameters, is as
`InstOkP` takes it, where definitions `D` are in scope over constants `Γ` and operator constants `Θ`. -/
def instOkP? (mods : List Module) (n : _root_.Nat) (nt : Bool) (i : Instance) (N n' : Module)
    (D : List (_root_.String × List _root_.String × Expr)) (Γ Θ : List _root_.String) : Bool :=
  let decl := n'.vars ++ n'.consts
  let dn := n'.defs.map (·.1)
  let own := decl ++ dn
  let fresh := instFresh i
  let specials := ["@", "$self", "$any", "SelectSeq"]
  !i.params.isEmpty && !(instPre i).isEmpty && ((plain? mods n N && scoped? mods ((flatPlain mods n N).map (·.1)) n N || plainL? mods n N) && untwinned? mods n N || nt) &&
  decl.all (subOkP? mods n N i n' D Θ) &&
  sameDefs? (instEnabledAll i.module (instXs i n') n'.defs n'.defs) n'.defs && decide decl.Nodup &&
  decide dn.Nodup &&
  decl.all (fun c => !dn.contains c) && decl.all (fun c => dn.all fun x => instInner i n' c != instPre i ++ x) &&
  decl.all (fun c => (substNames i n').all fun z => (instSub i n' c).1.contains z || !mentions? z (instSub i n' c).2) &&
  decide fresh.Nodup &&
  decl.all (fun c => !fresh.contains (instInner i n' c)) && n'.defs.all (fun q => !fresh.contains (instPre i ++ q.1)) &&
  specials.all (!fresh.contains ·) &&
  n'.defs.all (fun q => instK n' q.1 == q.2.1.length) && laterUses? n'.defs &&
  freeAll (fun y => decl.contains y || (!(decl.map (instInner i n')).contains y && bare? D (Γ ++ Θ) y)) [] n'.defs &&
  untouched? i n' specials &&
  n'.defs.all fun q => !mentions? q.1 q.2.2 &&
    !mentions? (instPre i ++ q.1) (q.2.2.rename (curryRen (fresh.map .name) (instR i n') (instK n')) q.2.1) &&
    untouched? i n' q.2.2.binders && q.2.2.binders.all (!fresh.contains ·) &&
    untouched? i n' q.2.1 && q.2.1.all (!fresh.contains ·) &&
    (allNames q.2.2).all (fun z => !mentions? z q.2.2 || own.contains z ||
      own.all (fun y => instInner i n' y != z) && !fresh.contains z) &&
    (bareNames q.2.2).all (fun z => !own.contains z || qFresh? fresh (own.map (instInner i n')) (instK n' z)) &&
    (opNames q.2.2).all (fun z => !own.contains z || instK n' z != 0)

omit M in
theorem instR_some {i : Instance} {n' : Module} {z : _root_.String} (h : instR i n' z ≠ none) :
    (n'.vars ++ n'.consts ++ n'.defs.map (·.1)).contains z = true := by
  unfold instR at h; split at h
  · assumption
  · exact absurd rfl h

theorem instOkP?_val {mods : List Module} {n : _root_.Nat} {i : Instance} {N n' : Module}
    {D : List (_root_.String × List _root_.String × Expr)} {κ : Scope U} {Γ Θ : List _root_.String}
    {nt : Bool} (hnt : nt = true → M.FlatOf mods n i N n')
    (hκ : ValScope κ Γ Θ) (hnd : (D.map (·.1)).Nodup) (h : instOkP? mods n nt i N n' D Γ Θ = true) :
    M.InstOkP mods n i N n' (M.scopeOf (κ ++ M.preludeScope) D) := by
  simp only [instOkP?, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq,
    Bool.not_eq_true', bne_iff_ne, ne_eq, and_assoc] at h
  obtain ⟨hp, hnm, hsrc, hsk, hen, hdn, hdfn, hdis, hap, hsub, hfn, hfc, hfd, hfs, hk, hlat, hfree,
    hspec, hdefs⟩ := h
  have hflat : M.FlatOf mods n i N n' := by
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hsrc
    rcases hsrc with ⟨h | h, htw⟩ | h
    · exact FlatOf.plain (plain?_sound h.1) (scoped?_sound h.2) hdfn (laterUses?_sound hlat) (untwinned?_sound htw)
    · exact FlatOf.plainL (plainL?_sound h) hdfn (laterUses?_sound hlat) (untwinned?_sound htw)
    · exact hnt h
  refine ⟨fun e => by simp [e] at hp, hnm, hflat,
    sameDefs?_sound hen, hdn, hdfn,
    fun c hc hm => ?_, hap, fun c hc z hz hzs hm => ?_, fun A _ c hc => subOkP?_val hκ (hsk c hc) A,
    fun c hc => (subOkP?_kinds (hsk c hc)), fun c hc x hx => subOkP?_apart (hsk c hc) x hx, hfn,
    ⟨fun c hc => by simpa using hfc c hc, fun q hq => by simpa using hfd q hq, fun y hy => by simpa using hfs y hy⟩,
    hk, laterUses?_sound hlat, fun pre q post e y hy => ?_, untouched?_sound hspec, fun q hq => ?_⟩
  · have := hdis c hc; rw [List.contains_iff_mem.2 hm] at this; cases this
  · have := hsub c hc z hm; rw [mentions?_complete hz, not_mem_iff_contains.2 hzs] at this; cases this
  · rcases freeAll_sound hfree pre q post e y hy with h | h | h
    · simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem] at h
      rcases h with h | ⟨h1, h2⟩
      · exact .inl (.inl h)
      · exact .inl (.inr ⟨not_mem_iff_contains.1 h1, bare?_val hκ h2⟩)
    · cases h
    · exact .inr h
  · obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hdefs q hq
    refine ⟨fun hm => ?_, fun hm => ?_, untouched?_sound h2, fun y hy => by simpa using h3 y hy,
      untouched?_sound h4, fun y hy => by simpa using h5 y hy, fun z hz hr => ?_, fun z hz hr => ?_, fun z hz hr => ?_⟩
    · rw [mentions?_complete hm] at h0; cases h0
    · rw [mentions?_complete hm] at h1; cases h1
    · have h := h6 z (mentions_allNames hz)
      rw [mentions?_complete hz] at h
      unfold instR at hr
      split at hr
      · cases hr
      · next hz' =>
        simp only [Bool.not_eq_true] at hz'
        simp only [hz', Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq,
          Bool.not_eq_true'] at h
        refine ⟨fun y hy => ?_, by simpa using h.2⟩
        unfold instR at hy
        split at hy
        · next hy' =>
          cases hy
          exact h.1 y (List.contains_iff_mem.1 hy') rfl
        · cases hy
    · have := h7 z (bare_bareNames hz)
      rw [instR_some hr] at this
      exact qFresh?_sound (by simpa using this)
    · have := h8 z (applies_opNames hz)
      rw [instR_some hr] at this
      simpa using this

omit M in
/-- The names an instance's substitutions are flattened to. -/
def instSubsts (mods : List Module) (k : _root_.Nat) (i : Instance) : List _root_.String :=
  match mods.find? (·.name == i.module) with
  | none => []
  | some N => match flattenParts mods N [] k false with
    | .ok fN => instNames mods k i N (hideLocals fN)
    | .error _ => []

omit M in
/-- Whether `e` mentions none of `bad`. -/
def avoids? (bad : List _root_.String) (e : Expr) : Bool :=
  (allNames e).all fun z => !mentions? z e || !bad.contains z

omit M in
theorem avoids?_sound {bad : List _root_.String} {e : Expr} (h : avoids? bad e = true) (z : _root_.String)
    (hz : Mentions z e) : ¬ bad.contains z = true := by
  have := (List.all_eq_true.1 h) z (mentions_allNames hz)
  rw [mentions?_complete hz] at this
  simpa using this

omit M in
/-- Whether `D` defines the name of `q` as `q` is written, of names that
mean the same at its definition as beneath `D` and `A` above it: none of
`A`'s nor any from there on in `D`. -/
def alike? (A : List (_root_.String × List _root_.String × Expr)) (q : _root_.String × List _root_.String × Expr) :
    List (_root_.String × List _root_.String × Expr) → Bool
  | [] => false
  | q' :: D => if q'.1 == q.1 then q'.2.1 == q.2.1 && q'.2.2.same q.2.2 &&
      (allNames q.2.2).all (fun z => !mentions? z q.2.2 || !(A.map (·.1)).contains z && !(q'.1 :: D.map (·.1)).contains z)
    else alike? A q D

theorem alike?_sound {A : List (_root_.String × List _root_.String × Expr)} {q : _root_.String × List _root_.String × Expr} :
    ∀ {D : List (_root_.String × List _root_.String × Expr)} {ρ : Scope U}, (D.map (·.1)).Nodup → alike? A q D = true →
      (M.scopeOf ρ D).lookup q.1 = some (M.meaningOf (M.scopeOf (M.scopeOf ρ D) A) q.1 q.2.1 q.2.2)
  | [], _, _, h => by cases h
  | (x, ps, d) :: D, ρ, hnd, h => by
    have hnd' := List.nodup_cons.1 hnd
    simp only [alike?] at h
    split at h
    · next hx =>
      have hx : x = q.1 := by simpa using hx
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
      obtain ⟨⟨hps, hd⟩, hz⟩ := h
      cases Expr.eq_of_same _ hd
      subst hx hps
      rw [scopeOf_cons, scopeOf_lookup hnd'.1]
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq]
      refine meaningOf_congr fun z hm => ?_
      have := hz z (mentions_allNames hm)
      rw [mentions?_complete hm] at this
      simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at this
      have h1 : z ∉ A.map (·.1) := by simpa using this.1
      have h2 : ¬ z = q.1 ∧ z ∉ D.map (·.1) := by simpa using this.2
      rw [scopeOf_lookup h1, scopeOf_lookup h2.2]
      simp only [List.lookup, beq_false_of_ne h2.1]
    · next hx =>
      have hx : x ≠ q.1 := by simpa using hx
      rw [scopeOf_cons, alike?_sound hnd'.2 h, ← scopeOf_cons]

omit M in
/-- Whether each definition of `L` (after `A`) named in `E` that one of
`ID` not named there mentions is `alike?` where `D` defines it. -/
def dropOk? (D : List (_root_.String × List _root_.String × Expr)) (E : List _root_.String)
    (ID : List (_root_.String × List _root_.String × Expr)) :
    List (_root_.String × List _root_.String × Expr) → List (_root_.String × List _root_.String × Expr) → Bool
  | _, [] => true
  | A, q :: L => (!E.contains q.1 || !(ID.any fun q' => !E.contains q'.1 && mentions? q.1 q'.2.2) || alike? A q D) &&
      dropOk? D E ID (A ++ [q]) L

omit M in
theorem dropOk?_at {D : List (_root_.String × List _root_.String × Expr)} {E : List _root_.String}
    {ID : List (_root_.String × List _root_.String × Expr)} :
    ∀ {A0 L : List (_root_.String × List _root_.String × Expr)}, dropOk? D E ID A0 L = true →
      ∀ A q B, L = A ++ q :: B → q.1 ∈ E → (∃ q' ∈ ID, q'.1 ∉ E ∧ Mentions q.1 q'.2.2) → alike? (A0 ++ A) q D = true
  | _, [], _, A, _, _, e, _, _ => by cases A <;> cases e
  | A0, p :: L, h, A, q, B, e, hE, ⟨q', hq', hq'E, hm⟩ => by
    simp only [dropOk?, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    cases A with
    | nil =>
      cases e
      rcases h.1 with (h1 | h1) | h1
      · simp [hE] at h1
      · rw [List.any_eq_false] at h1
        exact absurd (by simp [hq'E, mentions?_complete hm]) (h1 q' hq')
      · simpa using h1
    | cons a A =>
      cases e
      have := dropOk?_at h.2 A q B rfl hE ⟨q', hq', hq'E, hm⟩
      simpa using this

omit M in
/-- Whether a unit is as `UnitOk` takes it, `D` before it. -/
def unitOk? (mods : List Module) (k : _root_.Nat) (nest : Module → Bool) (bad : List _root_.String) (m : Module)
    (D : List (_root_.String × List _root_.String × Expr)) (Γ Θ : List _root_.String) :
    (_root_.String × List _root_.String × Expr) ⊕ Instance → Bool
  | .inl q => avoids? bad q.2.2
  | .inr i => match mods.find? (·.name == i.module) with
    | none => true
    | some N => match flattenParts mods N [] k false with
      | .ok fN => (instOk? mods k (nest N) i N (hideLocals fN) D Γ Θ || instOkP? mods k (nest N) i N (hideLocals fN) D Γ Θ) && (instNames mods k i N (hideLocals fN)).all bad.contains &&
          ((declared mods k N).all fun c => avoids? bad (instEs i c)) &&
          dropOk? D (earlier m i) (instanceDefs i (hideLocals fN)) [] (instanceDefs i (hideLocals fN))
      | .error _ => false

theorem unitOk?_val {mods : List Module} {k : _root_.Nat} {bad : List _root_.String}
    {D : List (_root_.String × List _root_.String × Expr)} {κ : Scope U} {Γ Θ : List _root_.String}
    {m : Module} {nest : Module → Bool} (hnest : ∀ N i n', nest N = true → M.FlatOf mods k i N n')
    (hκ : ValScope κ Γ Θ) (hnd : (D.map (·.1)).Nodup) {u} (h : unitOk? mods k nest bad m D Γ Θ u = true) :
    M.UnitOk mods k (fun z => bad.contains z = true) m (M.scopeOf (κ ++ M.preludeScope) D) u := by
  match u with
  | .inl q => exact avoids?_sound h
  | .inr i =>
    simp only [unitOk?] at h
    cases hf : mods.find? (·.name == i.module) with
    | none => exact .inl hf
    | some N =>
      simp only [hf] at h
      cases hfN : flattenParts mods N [] k false with
      | error _ => simp only [hfN] at h; cases h
      | ok fN =>
        simp only [hfN, Bool.and_eq_true, List.all_eq_true] at h
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
        simp only [Bool.or_eq_true] at h1
        exact .inr ⟨N, fN, hf, hfN, h1.imp (instOk?_val (hnest N i _) hκ hnd) (instOkP?_val (hnest N i _) hκ hnd), h2, fun c hc => avoids?_sound (h3 c hc),
          fun A q B e hE hu => alike?_sound hnd (dropOk?_at h4 A q B e hE hu)⟩

theorem unitOk?_sound {mods : List Module} {k : _root_.Nat} {bad : List _root_.String}
    {D : List (_root_.String × List _root_.String × Expr)} {ι : _root_.String → U} {Γ : List (_root_.String × Val)}
    {m : Module} {nest : Module → Bool} (hnest : ∀ N i n', nest N = true → M.FlatOf mods k i N n')
    (hnd : (D.map (·.1)).Nodup) {u} (h : unitOk? mods k nest bad m D (Γ.map (·.1)) [] u = true) :
    M.UnitOk mods k (fun z => bad.contains z = true) m (M.scopeOf (M.constScope ι Γ ++ M.preludeScope) D) u :=
  unitOk?_val (M := M) hnest constScope_val hnd h

omit M in
/-- Whether each unit is `unitOk?`, the definitions before it in scope. -/
def unitsOk? (mods : List Module) (k : _root_.Nat) (nest : Module → Bool) (bad : List _root_.String) (m : Module)
    (Γ Θ : List _root_.String) :
    List (_root_.String × List _root_.String × Expr) → List ((_root_.String × List _root_.String × Expr) ⊕ Instance) → Bool
  | _, [] => true
  | D, u :: us => unitOk? mods k nest bad m D Γ Θ u && unitsOk? mods k nest bad m Γ Θ (D ++ unitDefs mods k m u) us

omit M in
theorem unitsOk?_at {mods : List Module} {k : _root_.Nat} {nest : Module → Bool} {bad Γ Θ : List _root_.String}
    {m : Module} : ∀ {us D}, unitsOk? mods k nest bad m Γ Θ D us = true → ∀ pre u post, us = pre ++ u :: post →
      unitOk? mods k nest bad m (D ++ pre.flatMap (unitDefs mods k m)) Γ Θ u = true
  | [], _, _, pre, _, _, e => by cases pre <;> cases e
  | v :: us, D, h, pre, u, post, e => by
    simp only [unitsOk?, Bool.and_eq_true] at h
    cases pre with
    | nil => cases e; simpa using h.1
    | cons p pre =>
      cases e
      have := unitsOk?_at h.2 pre u post rfl
      simpa [List.append_assoc] using this

omit M in
/-- Whether `l` has the definition `q`. -/
def hasDef? (l : List (_root_.String × List _root_.String × Expr)) (q : _root_.String × List _root_.String × Expr) : Bool :=
  l.any fun q' => q'.1 == q.1 && q'.2.1 == q.2.1 && q'.2.2.same q.2.2

omit M in
theorem hasDef?_sound {l : List (_root_.String × List _root_.String × Expr)} {q} (h : hasDef? l q = true) : q ∈ l := by
  obtain ⟨q', hq', h⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have : q' = q := by
    obtain ⟨a, b, c⟩ := q'; obtain ⟨a', b', c'⟩ := q
    simp only at h1 h2 h3; rw [h1, h2, Expr.eq_of_same _ h3]
  exact this ▸ hq'

omit M in
/-- Whether unit `u` mentions `y`, as `unitMentions` asks. -/
def unitMentions? (mods : List Module) (k : _root_.Nat) (y : _root_.String) :
    (_root_.String × List _root_.String × Expr) ⊕ Instance → Bool
  | .inl q => mentions? y q.2.2 && !q.2.1.contains y
  | .inr i => match mods.find? (·.name == i.module) with
    | none => false
    | some N => (declared mods k N).any fun c => mentions? y (instEs i c)

omit M in
/-- Whether no unit mentions a definition after it. -/
def unitsLater? (mods : List Module) (k : _root_.Nat) :
    List ((_root_.String × List _root_.String × Expr) ⊕ Instance) → Bool
  | [] => true
  | u :: post => (post.flatMap unitNames).all (fun y => !unitMentions? mods k y u) && unitsLater? mods k post

omit M in
theorem unitsLater?_sound {mods : List Module} {k : _root_.Nat} :
    ∀ {us : List ((_root_.String × List _root_.String × Expr) ⊕ Instance)}, unitsLater? mods k us = true →
    ∀ pre u post, us = pre ++ u :: post → ∀ y ∈ post.flatMap unitNames, ¬ unitMentions mods k y u
  | [], _, pre, _, _, e => by cases pre <;> cases e
  | u' :: us, h, pre, u, post, e => by
    simp only [unitsLater?, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
    cases pre with
    | nil =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj e
      intro y hy hm
      have h1 := h.1 y hy
      revert h1 hm
      rcases u' with q | i
      · exact fun hm h1 => by simp [unitMentions?, mentions?_complete hm.1, hm.2] at h1
      · simp only [unitMentions, unitMentions?]
        cases List.find? (fun x => x.name == i.module) mods with
        | none => exact fun hm _ => hm
        | some N =>
          exact fun ⟨c, hc, hm⟩ h1 => by
            have := List.any_eq_false.1 h1 c hc
            rw [instEs, mentions?_complete hm] at this
            exact this rfl
    | cons _ pre => cases e; exact unitsLater?_sound h.2 pre u post rfl

omit M in
omit M in
/-- Whether module `N`, which may itself instantiate, is as an instance's
proof takes it (`FlatOf`): what `flatOk?` asks of a module, for its
constants, each declared without arguments, whatever their values; it
its `LOCAL` names are hidden as `hideOk?` takes it, and its flattening defines each name it exports. -/
def nestOk? (mods : List Module) : _root_.Nat → Module → Bool
  | 0, _ => false
  | k + 1, N => match flattenParts mods N [] (k + 1) false with
    | .error _ => false
    | .ok fN =>
      let bad := N.instances.flatMap (instSubsts mods k) ++ hidExt mods k N
      let E := extFlat mods k N
      let W := E ++ (units N).flatMap (unitDefs mods k N)
      let Γ := declared mods (k + 1) N
      hideOk? fN fN.defs && fN.locals.all (fun x => (fN.defs.map (·.1)).contains x) && (namesSeq mods (k + 1) N).all (fun p => p.1 || !(exportsOf mods (k + 1) N).contains p.2) && Γ.all (declaredArity mods (k + 1) N · == 0) &&
      N.extends_.all (fun x => match mods.find? (·.name == x) with
        | some n => plainL? mods k n
        | none => true) && partsOk? mods k N &&
      N.defs.all (fun q => !decide ("$capture" ∈ q.2.2.uses)) && N.instances.all (·.after ≤ N.defs.length) &&
      unitsOk? mods k (nestOk? mods k) bad N Γ [] E (units N) && decide (W.map (·.1)).Nodup &&
      decide (fN.defs.map (·.1)).Nodup && laterUses? W && laterUses? fN.defs && unitsLater? mods k (units N) &&
      (exportsOf mods (k + 1) N).all (fun x => (fN.defs.map (·.1)).contains x && !bad.contains x) &&
      (exportsOf mods (k + 1) N).all (fun x => !fN.locals.contains x) && untwinned? mods (k + 1) N

omit M in
theorem lookup_keys {α} {f : _root_.String → α} {y : _root_.String} :
    ∀ {Γ : List _root_.String}, y ∈ Γ → (Γ.map fun c => (c, f c)).lookup y = some (f y)
  | c :: Γ, h => by
    by_cases e : y = c
    · subst e; simp
    · simp only [List.map_cons, List.lookup, beq_false_of_ne e]
      exact lookup_keys ((List.mem_cons.1 h).resolve_left e)

omit M in
/-- Constants each declared without arguments are bound to values. -/
theorem valScope_map {Γ : List _root_.String} {f : _root_.String → Meaning U}
    (h : ∀ c ∈ Γ, ∃ d, f c = .exp d) : ValScope (Γ.map fun c => (c, f c)) Γ [] := fun y => by
  by_cases hy : y ∈ Γ
  · obtain ⟨d, hd⟩ := h y hy
    exact .inl ⟨hy, d, by rw [lookup_keys hy, hd]⟩
  · exact .inr (.inr ⟨hy, List.not_mem_nil, lookup_of_not_mem (by simpa using hy)⟩)

/-- A module `nestOk?` passes is as an instance's proof takes it. -/
theorem nestOk?_sound {mods : List Module} : ∀ {k : _root_.Nat} {N : Module} {i : Instance} {n' : Module},
    nestOk? mods k N = true → M.FlatOf mods k i N n'
  | 0, _, _, _, h => by simp [nestOk?] at h
  | k + 1, N, i, n', h => by
    intro fN hfN e
    subst e
    simp only [nestOk?, hfN, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not, and_assoc] at h
    obtain ⟨hok, hloc, hall, hop, hext, hse, hmc, ha, hu, hnw, hnd, hlw, hlf, hfw, hex, hexl, hne⟩ := h
    have htw : twinMod mods (k + 1) N = N := untwinned?_sound hne
    have hdefs : (hideLocals fN).defs = hideDefs fN fN.defs := rfl
    have hlocs : ∀ x ∈ fN.locals, x ∈ fN.defs.map (·.1) := fun x hx => List.contains_iff_mem.1 (hloc x hx)
    have hpe : ∀ x ∈ N.extends_, ∀ n, mods.find? (·.name == x) = some n → PlainL mods k n := fun x hx n hf => by
      have := hext x hx; simp only [hf] at this; exact plainL?_sound this
    let κ (ρ : Scope U) : Scope U := (declared mods (k + 1) N).map fun c =>
      (c, M.substMeaning (declaredArity mods (k + 1) N c) ρ ((i.substs.lookup c).getD (.name c)))
    have hκ : ∀ ρ, ValScope (κ ρ) (declared mods (k + 1) N) [] := fun ρ =>
      valScope_map fun c hc => ⟨_, by rw [show declaredArity mods (k + 1) N c = 0 by simpa using hop c hc]; rfl⟩
    have hu' : ∀ ρ pre u post, units N = pre ++ u :: post → M.UnitOk mods k
        (fun z => (N.instances.flatMap (instSubsts mods k) ++ hidExt mods k N).contains z = true) N
        (M.scopeOf (κ ρ ++ M.preludeScope) (extFlat mods k N ++ pre.flatMap (unitDefs mods k N))) u :=
      fun ρ pre u post eu => by
        refine unitOk?_val (fun _ _ _ h => nestOk?_sound h) (hκ ρ) ?_ (unitsOk?_at hu pre u post eu)
        refine List.Nodup.sublist ?_ hnw
        rw [eu, List.flatMap_append, List.flatMap_cons, List.map_append, List.map_append, List.map_append]
        exact List.Sublist.append_left (List.sublist_append_left _ _) _
    have hflag : ∀ σ : Scope U, ∀ x ∈ exportsOf mods (k + 1) N, ∀ q ∈ M.definedSeq mods (k + 1) N σ, q.2.1 = x → q.1 = true :=
      fun σ x hx q hq e => by
        have := hall (q.1, q.2.1) (by rw [← namesSeq_eq M (k + 1) N σ]; exact List.mem_map_of_mem hq)
        simpa [e, List.contains_iff_mem, hx] using this
    have hxe : ∀ x, x ∈ (hideLocals fN).defs.map (·.1) → x ∉ hiddenOf mods (k + 1) N (hideLocals fN) →
        x ∈ exportsOf mods (k + 1) N := fun x hx hH => by
      refine Classical.byContradiction fun hn => hH (List.mem_filter.2 ⟨hx, ?_⟩)
      simpa using hn
    refine ⟨by rw [htw]; exact unitsFlat_units hpe (hu' [] ) (laterUses?_sound hlw) (unitsLater?_sound hfw), fun c => ?_,
      fun σ x => ?_, fun ρ x hx hH => ?_⟩
    · rw [flatten_decl hfN c]; rfl
    · rw [htw, ← exportsOf_eq (M := M) σ]
      constructor
      · intro hx
        refine ⟨?_, fun hh => ?_⟩
        · rw [hdefs]
          exact hideDefs_mem_names (List.contains_iff_mem.1 (hex x hx).1) (by simpa using hexl x hx)
        · have := (List.mem_filter.1 hh).2
          simp only [Bool.not_eq_true', List.contains_iff_mem] at this
          simp [hx] at this
      · exact fun ⟨hk, hh⟩ => hxe x hk hh
    · have he := hxe x hx hH
      have hxb : ¬ (N.instances.flatMap (instSubsts mods k) ++ hidExt mods k N).contains x = true := by
        simpa using (hex x he).2
      have hag := flatten_agree (M := M) (κ := κ ρ) _ hfN hpe hse hidExt_mem hmc (fun i hi => by simpa using ha i hi)
        (hu' ρ) hnw fN.defs (fun q => Iff.rfl) hnd (laterUses?_sound hlw) (laterUses?_sound hlf) x hxb
      have hin : x ∈ ((M.definedSeq mods (k + 1) N (κ ρ ++ M.preludeScope)).map (·.2)).map (·.1) := by
        rw [exportsOf_eq (M := M) (κ ρ ++ M.preludeScope)] at he
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 he
        exact List.mem_map.2 ⟨q.2, List.mem_map_of_mem (List.mem_filter.1 hq).1, rfl⟩
      rw [lookup_app_mem hin] at hag
      rw [htw]
      show (((M.definedSeq mods (k + 1) N (κ ρ ++ M.preludeScope)).filter (·.1)).map (·.2)).lookup x =
        (M.scopeOf (κ ρ ++ M.preludeScope) (hideLocals fN).defs).lookup x
      have hxD : x ∈ fN.defs.map (·.1) := List.contains_iff_mem.1 (hex x he).1
      rw [lookup_filter_true (hflag _ x he), hdefs, hide_lookup hok (decide_eq_true_iff.1 (by simpa using hnd)) (laterUses?_sound hlf) hlocs _ hxD
        (by simpa using hexl x he), hag]

/-- Whether `ref`'s flattening `fm` of `m`, in the order `D`, is as
`flatten_instances` takes it, for `e`, constants `Γ` and operator constants `Θ`. -/
def flatOk? (mods : List Module) (k : _root_.Nat) (m fm : Module) (D : List (_root_.String × List _root_.String × Expr))
    (Γ Θ : List _root_.String) (e : Expr) : Bool :=
  let bad := m.instances.flatMap (instSubsts mods k) ++ hidExt mods k m
  let E := extFlat mods k m
  let W := E ++ (units m).flatMap (unitDefs mods k m)
  m.extends_.all (fun x => match mods.find? (·.name == x) with
    | some n => plainL? mods k n
    | none => true) && partsOk? mods k m &&
  m.defs.all (fun q => !decide ("$capture" ∈ q.2.2.uses)) && m.instances.all (·.after ≤ m.defs.length) &&
  unitsOk? mods k (nestOk? mods k) bad m Γ Θ E (units m) && decide (W.map (·.1)).Nodup && decide (D.map (·.1)).Nodup &&
  D.all (hasDef? fm.defs) && fm.defs.all (hasDef? D) && laterUses? W && laterUses? D && unitsLater? mods k (units m) &&
  avoids? bad e

/-! ## `flatOk?` from its parts

One kernel check of `flatOk?` runs out of memory on a module of some two
hundred definitions with an instance: each part is checked alone. -/

/-- A name as a number, which the kernel compares far faster than a string. -/
def nameKey (x : _root_.String) : _root_.Nat := x.toList.foldl (fun n c => n * 1114112 + c.toNat) 1

omit M in
theorem nodup_of_keys {l : List _root_.String} (h : (l.map nameKey).Nodup) : l.Nodup :=
  (List.pairwise_map.1 h).imp fun h e => h (congrArg nameKey e)

omit M in
/-- `flatOk?` where the flattening, and the units' definitions, are `D`. -/
theorem flatOk?_parts {mods : List Module} {k : _root_.Nat} {m fm : Module}
    {D : List (_root_.String × List _root_.String × Expr)} {Γ Θ bad : List _root_.String} {e : Expr}
    (eb : m.instances.flatMap (instSubsts mods k) ++ hidExt mods k m = bad)
    (eW : extFlat mods k m ++ (units m).flatMap (unitDefs mods k m) = D) (eF : fm.defs = D)
    (h1 : (m.extends_.all (fun x => match mods.find? (·.name == x) with
        | some n => plainL? mods k n
        | none => true) && partsOk? mods k m && m.defs.all (fun q => !decide ("$capture" ∈ q.2.2.uses)) &&
      m.instances.all (·.after ≤ m.defs.length)) = true)
    (hu : unitsOk? mods k (nestOk? mods k) bad m Γ Θ (extFlat mods k m) (units m) = true)
    (hnd : (D.map (·.1)).Nodup) (hl : laterUses? D = true) (hlu : unitsLater? mods k (units m) = true)
    (he : avoids? bad e = true) : flatOk? mods k m fm D Γ Θ e = true := by
  have hD : D.all (hasDef? D) = true := List.all_eq_true.2 fun q hq =>
    List.any_eq_true.2 ⟨q, hq, by simp [Expr.same_refl]⟩
  simp only [Bool.and_eq_true] at h1
  obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := h1
  unfold flatOk?
  simp only [eb, eW, eF, a, b, c, d, hu, decide_eq_true hnd, hD, hl, hlu, he, Bool.and_self]

omit M in
/-- `unitsOk?` of units around `u`, each part checked alone. -/
theorem unitsOk?_split {mods : List Module} {k : _root_.Nat} {nest : Module → Bool} {bad Γ Θ : List _root_.String}
    {m : Module} {u : (_root_.String × List _root_.String × Expr) ⊕ Instance}
    {B : List ((_root_.String × List _root_.String × Expr) ⊕ Instance)} : ∀ {A D},
    unitsOk? mods k nest bad m Γ Θ D A = true →
    unitOk? mods k nest bad m (D ++ A.flatMap (unitDefs mods k m)) Γ Θ u = true →
    unitsOk? mods k nest bad m Γ Θ (D ++ A.flatMap (unitDefs mods k m) ++ unitDefs mods k m u) B = true →
    unitsOk? mods k nest bad m Γ Θ D (A ++ u :: B) = true
  | [], D, _, hu, hB => by
    simp only [List.flatMap_nil, List.append_nil] at hu hB
    simp only [List.nil_append, unitsOk?, hu, hB, Bool.and_self]
  | v :: A, D, hA, hu, hB => by
    simp only [unitsOk?, Bool.and_eq_true] at hA
    simp only [List.flatMap_cons, ← List.append_assoc] at hu hB
    simp only [List.cons_append, unitsOk?, hA.1, Bool.true_and]
    exact unitsOk?_split hA.2 hu hB

omit M in
/-- `instOk?` of an instance without parameters of a plain module, a part at a time. -/
theorem instOk?_parts {mods : List Module} {n : _root_.Nat} {nt : Bool} {i : Instance} {N n' : Module}
    {D : List (_root_.String × List _root_.String × Expr)} {Γ Θ : List _root_.String}
    (hi : i.params.isEmpty = true) (hp : plain? mods n N = true) (htw : untwinned? mods n N = true)
    (hs : scopedFast? mods ((flatPlain mods n N).map (·.1)) n N = true)
    (hen : sameDefs? (instEnabledAll i.module (instXs i n') n'.defs n'.defs) n'.defs = true)
    (hd : (n'.vars ++ n'.consts).Nodup) (hdn : (n'.defs.map (·.1)).Nodup)
    (h1 : ((n'.vars ++ n'.consts).all (fun c => !(n'.defs.map (·.1)).contains c) &&
      (n'.vars ++ n'.consts).all (fun c => (n'.defs.map (·.1)).all fun x => instInner i n' c != instPre i ++ x)) = true)
    (h2 : ((n'.vars ++ n'.consts).all (fun c => !instKept i c || (!(substNames i n').contains c &&
        (isExp? D Γ c || unbound? D (Γ ++ Θ) c && keptFree? i n' c))) &&
      (n'.vars ++ n'.consts).all (fun c => !instKept i c || declaredArity mods n N c == 0)) = true)
    (h3 : (((n'.vars ++ n'.consts).filter (!instKept i ·)).all (fun c => (substNames i n').all fun z =>
        (instSub i n' c).1.contains z || !mentions? z (instSub i n' c).2) &&
      ((n'.vars ++ n'.consts).filter (!instKept i ·)).all (subOk? mods n N i n' D Θ)) = true)
    (hl : laterUses? n'.defs = true)
    (hf : freeAll (fun y => (n'.vars ++ n'.consts).contains y ||
      (!((n'.vars ++ n'.consts).map (instInner i n')).contains y && bare? D (Γ ++ Θ) y)) [] n'.defs = true)
    (hu : untouched? i n' ["@", "$self", "$any", "SelectSeq"] = true)
    (ha : (n'.defs.all fun q => untouched? i n' q.2.2.binders && untouched? i n' q.2.1 &&
      (allNames q.2.2).all fun z => !mentions? z q.2.2 || (n'.vars ++ n'.consts ++ n'.defs.map (·.1)).contains z ||
        (n'.vars ++ n'.consts ++ n'.defs.map (·.1)).all fun y => instInner i n' y != z) = true) :
    instOk? mods n nt i N n' D Γ Θ = true := by
  rw [← scoped?_fast] at hs
  simp only [Bool.and_eq_true] at h1 h2 h3
  unfold instOk?
  simp only [hi, hp, hs, hen, decide_eq_true hd, decide_eq_true hdn, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, hl,
    hf, hu, ha, htw, Bool.and_self, Bool.true_and, Bool.and_true, Bool.true_or]

omit M in
/-- `unitOk?` of an instance without parameters, a part at a time. -/
theorem unitOk?_inst {mods : List Module} {k : _root_.Nat} {nest : Module → Bool} {bad Γ Θ : List _root_.String}
    {m N fN : Module} {D : List (_root_.String × List _root_.String × Expr)} {i : Instance}
    (hf : mods.find? (·.name == i.module) = some N) (hfl : flattenParts mods N [] k false = .ok fN)
    (h1 : instOk? mods k (nest N) i N (hideLocals fN) D Γ Θ = true)
    (h2 : (instNames mods k i N (hideLocals fN)).all bad.contains = true)
    (h3 : ((declared mods k N).all fun c => avoids? bad (instEs i c)) = true)
    (h4 : dropOk? D (earlier m i) (instanceDefs i (hideLocals fN)) [] (instanceDefs i (hideLocals fN)) = true) :
    unitOk? mods k nest bad m D Γ Θ (.inr i) = true := by
  simp only [unitOk?, hf, hfl, h1, h2, h3, h4, Bool.true_or, Bool.and_self]

/-- Where `flatOk?` holds, the meaning of `e` in `m` as written, with
the bindings `P` above and the constants `κ` (each of `Γ` a value, or any
meaning in a module with no instances), is its meaning in the definitions
`ref` flattens `m` to, in the order `D`, with `P` above. -/
theorem flatOk?_at {mods : List Module} {k : _root_.Nat} {m fm : Module} {κ : Scope U} {Γ Θ : List _root_.String}
    {chk : Bool} (hκ : ValScope κ Γ Θ ∨ m.instances = []) {e : Expr} (hfl : flattenParts mods m [] (k + 1) chk = .ok fm)
    {D : List (_root_.String × List _root_.String × Expr)} (h : flatOk? mods k m fm D Γ Θ e = true) (P : Scope U) :
    M.den (P ++ ((M.defined mods (k + 1) m (κ ++ M.preludeScope)).map (·.2) ++ κ ++
      M.preludeScope)) e = M.den (P ++ M.scopeOf (κ ++ M.preludeScope) D) e := by
  simp only [flatOk?, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, and_assoc] at h
  obtain ⟨hext, hse, hmc, ha, hu, hnw, hnd, hD1, hD2, hlw, hlf, hfw, he⟩ := h
  have hpe : ∀ x ∈ m.extends_, ∀ n, mods.find? (·.name == x) = some n → PlainL mods k n := fun x hx n hf => by
    have := hext x hx; simp only [hf] at this; exact plainL?_sound this
  have hu' : ∀ pre u post, units m = pre ++ u :: post → M.UnitOk mods k
      (fun z => (m.instances.flatMap (instSubsts mods k) ++ hidExt mods k m).contains z = true) m
      (M.scopeOf (κ ++ M.preludeScope) (extFlat mods k m ++ pre.flatMap (unitDefs mods k m))) u :=
    fun pre u post eu => by
      have hu1 := unitsOk?_at hu pre u post eu
      rcases hκ with hκ | hi
      · refine unitOk?_val (fun N i n' h => nestOk?_sound h) hκ ?_ hu1
        refine List.Nodup.sublist ?_ hnw
        rw [eu, List.flatMap_append, List.flatMap_cons, List.map_append, List.map_append, List.map_append]
        exact List.Sublist.append_left (List.sublist_append_left _ _) _
      · have hm : u ∈ units m := by rw [eu]; simp
        rw [units_plain hi] at hm
        obtain ⟨q, -, rfl⟩ := List.mem_map.1 hm
        exact avoids?_sound hu1
  have hag := flatten_agree (M := M) (κ := κ) _ (flattenParts_unchecked' hfl) hpe hse hidExt_mem hmc
    (fun i hi => by simpa using ha i hi) hu' hnw D
    (fun q => ⟨fun h => hasDef?_sound (hD1 q h), fun h => hasDef?_sound (hD2 q h)⟩) hnd (laterUses?_sound hlw)
    (laterUses?_sound hlf)
  rw [M.defined_seq (unitsFlat_units hpe hu' (laterUses?_sound hlw) (unitsLater?_sound hfw)), List.append_assoc (List.map _ _)]
  exact den_agree e (Agree.append (fun y hy => hag y (avoids?_sound he y hy)) P)

/-- `flatOk?_at` of the constants `Γ`, each its value. -/
theorem flatOk?_in {mods : List Module} {k : _root_.Nat} {m fm : Module} {ι : _root_.String → U}
    {Γ : List (_root_.String × Val)} {e : Expr} {chk : Bool} (hfl : flattenParts mods m [] (k + 1) chk = .ok fm)
    {D : List (_root_.String × List _root_.String × Expr)} (h : flatOk? mods k m fm D (Γ.map (·.1)) [] e = true)
    (P : Scope U) :
    M.den (P ++ ((M.defined mods (k + 1) m (M.constScope ι Γ ++ M.preludeScope)).map (·.2) ++ M.constScope ι Γ ++
      M.preludeScope)) e = M.den (P ++ M.scopeOf (M.constScope ι Γ ++ M.preludeScope) D) e :=
  flatOk?_at (.inl constScope_val) hfl h P

/-- Where `flatOk?` holds, the meaning of `e` in `m` as written, `modSem`'s,
is its meaning in the definitions `ref` flattens `m` to, in the order `D`. -/
theorem flatOk?_sound {mods : List Module} {k : _root_.Nat} {m fm : Module} {ι : _root_.String → U}
    {Γ : List (_root_.String × Val)} {e : Expr} {chk : Bool} (hfl : flattenParts mods m [] (k + 1) chk = .ok fm)
    {D : List (_root_.String × List _root_.String × Expr)} (h : flatOk? mods k m fm D (Γ.map (·.1)) [] e = true) :
    M.modSem mods (k + 1) m (M.constScope ι Γ) e = M.sem (M.constScope ι Γ) D e := by
  have hlf : Later D := by
    simp only [flatOk?, Bool.and_eq_true] at h
    exact laterUses?_sound h.1.1.2
  unfold modSem sem
  rw [scopeRec_flat hlf]
  exact flatOk?_in hfl h []

end Manyanlib.Ref.Spec.Model

