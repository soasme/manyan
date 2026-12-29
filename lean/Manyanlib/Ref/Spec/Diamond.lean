import Manyanlib.Ref.Spec.ProveFlat

/-! # A module reached twice

SANY loads a module once, however many modules extend it. `flatPlain`
lists its definitions once for each, so that they name some twice.
`modSem_once` gives `modSem` as the meaning in `D`, each definition once:
every entry a module makes of a name means what `D` makes that name mean,
so a second copy changes nothing. -/

namespace Manyanlib.Ref
mutual
/-- Whether `e` mentions the name `x`, other than where it binds it: `mentions?`
by structural recursion, so that the kernel reduces it without unfolding a
well-founded fix (`has_complete`: whatever `Mentions` says, it finds). -/
def Expr.has? (x : _root_.String) : Expr → Bool
  | .bool _ | .int _ | .str _ => false
  | .lambda ps e => decide (x ∈ ps) || e.has? x
  | .name y => y == x
  | .op o args => o == x || Expr.hasList x args
  | .bind b y s body => s.has? x || (x != y && body.has? x) || (b == .select && x == "SelectSeq")
  | .letIn y ps d body => decide (x ∈ ps) || d.has? x || (x != y && body.has? x)
  | .record fs => Expr.hasFields x fs
  | .recordSet fs => Expr.hasFields x fs
  | .except f us => f.has? x || Expr.hasUpdates x us
  | .case arms (some o) => Expr.hasArms x arms || o.has? x
  | .case arms none => Expr.hasArms x arms
  termination_by structural e => e
def Expr.hasList (x : _root_.String) : List Expr → Bool
  | [] => false
  | a :: as => a.has? x || Expr.hasList x as
  termination_by structural l => l
def Expr.hasFields (x : _root_.String) : List (_root_.String × Expr) → Bool
  | [] => false
  | (_, a) :: as => a.has? x || Expr.hasFields x as
  termination_by structural l => l
def Expr.hasUpdates (x : _root_.String) : List (List Expr × Expr) → Bool
  | [] => false
  | (ks, a) :: as => Expr.hasList x ks || a.has? x || Expr.hasUpdates x as
  termination_by structural l => l
def Expr.hasArms (x : _root_.String) : List (Expr × Expr) → Bool
  | [] => false
  | (p, a) :: as => p.has? x || a.has? x || Expr.hasArms x as
  termination_by structural l => l
end
end Manyanlib.Ref

namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref
variable {U : Type _} {M : Model U}

omit M in
theorem hasList_of_mem {x : _root_.String} {l : List Expr} {a : Expr} (h : a ∈ l) (ha : a.has? x = true) :
    Expr.hasList x l = true := by
  induction l with
  | nil => cases h
  | cons b bs ih =>
    simp only [Expr.hasList, Bool.or_eq_true]
    rcases List.mem_cons.1 h with rfl | h
    · exact .inl ha
    · exact .inr (ih h)

theorem hasFields_of_mem {x : _root_.String} {l : List (_root_.String × Expr)} {fe : _root_.String × Expr}
    (h : fe ∈ l) (ha : fe.2.has? x = true) : Expr.hasFields x l = true := by
  induction l with
  | nil => cases h
  | cons b bs ih =>
    obtain ⟨k, c⟩ := b
    simp only [Expr.hasFields, Bool.or_eq_true]
    rcases List.mem_cons.1 h with rfl | h
    · exact .inl ha
    · exact .inr (ih h)

theorem hasUpdates_of_mem {x : _root_.String} {l : List (List Expr × Expr)} {q : List Expr × Expr}
    (h : q ∈ l) (ha : Expr.hasList x q.1 = true ∨ q.2.has? x = true) : Expr.hasUpdates x l = true := by
  induction l with
  | nil => cases h
  | cons b bs ih =>
    obtain ⟨ks, c⟩ := b
    simp only [Expr.hasUpdates, Bool.or_eq_true]
    rcases List.mem_cons.1 h with rfl | h
    · rcases ha with ha | ha
      · exact .inl (.inl ha)
      · exact .inl (.inr ha)
    · exact .inr (ih h)

theorem hasArms_of_mem {x : _root_.String} {l : List (Expr × Expr)} {a : Expr × Expr}
    (h : a ∈ l) (ha : a.1.has? x = true ∨ a.2.has? x = true) : Expr.hasArms x l = true := by
  induction l with
  | nil => cases h
  | cons b bs ih =>
    obtain ⟨p, c⟩ := b
    simp only [Expr.hasArms, Bool.or_eq_true]
    rcases List.mem_cons.1 h with rfl | h
    · rcases ha with ha | ha
      · exact .inl (.inl ha)
      · exact .inl (.inr ha)
    · exact .inr (ih h)

theorem has_complete {x : _root_.String} {e : Expr} (h : Mentions x e) : e.has? x = true := by
  induction h with
  | name => simp [Expr.has?]
  | op => simp [Expr.has?]
  | arg ha _ ih => simp only [Expr.has?, Bool.or_eq_true]; exact .inr (hasList_of_mem ha ih)
  | bindSet _ ih => simp [Expr.has?, ih]
  | bindBody hne _ ih => simp [Expr.has?, ih, hne]
  | select hx => subst hx; simp only [Expr.has?, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]; exact .inr ⟨by decide, trivial⟩
  | param hx => simp [Expr.has?, hx]
  | letDef _ ih => simp [Expr.has?, ih]
  | letBody hne _ ih => simp [Expr.has?, ih, hne]
  | field hm _ ih => simp only [Expr.has?]; exact hasFields_of_mem hm ih
  | fieldSet hm _ ih => simp only [Expr.has?]; exact hasFields_of_mem hm ih
  | exceptFcn _ ih => simp [Expr.has?, ih]
  | exceptKey hq hk _ ih =>
    simp only [Expr.has?, Bool.or_eq_true]
    exact .inr (hasUpdates_of_mem hq (.inl (hasList_of_mem hk ih)))
  | exceptVal hq _ ih =>
    simp only [Expr.has?, Bool.or_eq_true]; exact .inr (hasUpdates_of_mem hq (.inr ih))
  | @guard arms other a ha _ ih =>
    have hA := hasArms_of_mem ha (.inl ih)
    cases other <;> simp [Expr.has?, hA]
  | @arm arms other a ha _ ih =>
    have hA := hasArms_of_mem ha (.inr ih)
    cases other <;> simp [Expr.has?, hA]
  | other _ ih => simp [Expr.has?, ih]
  | lamParam hx => simp [Expr.has?, hx]
  | lamBody _ ih => simp [Expr.has?, ih]

theorem hasList_iff {x : _root_.String} {l : List Expr} : Expr.hasList x l = true ↔ ∃ a ∈ l, a.has? x = true := by
  induction l with
  | nil => simp [Expr.hasList]
  | cons b bs ih => simp [Expr.hasList, ih]

theorem hasFields_iff {x : _root_.String} {l : List (_root_.String × Expr)} :
    Expr.hasFields x l = true ↔ ∃ fe ∈ l, fe.2.has? x = true := by
  induction l with
  | nil => simp [Expr.hasFields]
  | cons b bs ih => obtain ⟨k, c⟩ := b; simp [Expr.hasFields, ih]

theorem hasUpdates_iff {x : _root_.String} {l : List (List Expr × Expr)} :
    Expr.hasUpdates x l = true ↔ ∃ q ∈ l, Expr.hasList x q.1 = true ∨ q.2.has? x = true := by
  induction l with
  | nil => simp [Expr.hasUpdates]
  | cons b bs ih => obtain ⟨ks, c⟩ := b; simp [Expr.hasUpdates, ih, or_assoc]

theorem hasArms_iff {x : _root_.String} {l : List (Expr × Expr)} :
    Expr.hasArms x l = true ↔ ∃ a ∈ l, a.1.has? x = true ∨ a.2.has? x = true := by
  induction l with
  | nil => simp [Expr.hasArms]
  | cons b bs ih => obtain ⟨p, c⟩ := b; simp [Expr.hasArms, ih, or_assoc]

theorem mentions?_eq_has_aux (x : _root_.String) : ∀ (n : _root_.Nat) (e : Expr), sizeOf e ≤ n → mentions? x e = e.has? x := by
  intro n
  induction n using _root_.Nat.strongRecOn with
  | _ n ih =>
    intro e hn
    have hr : ∀ a : Expr, sizeOf a < sizeOf e → mentions? x a = a.has? x := fun a ha => ih (sizeOf a) (by omega) a (_root_.Nat.le_refl _)
    cases e with
    | bool _ => simp [mentions?, Expr.has?]
    | int _ => simp [mentions?, Expr.has?]
    | str _ => simp [mentions?, Expr.has?]
    | name y => simp [mentions?, Expr.has?]
    | lambda ps b =>
      have := hr b (by simp; omega)
      simp [mentions?, Expr.has?, this]
    | op o args =>
      have h : (args.attach.any fun ⟨a, _⟩ => mentions? x a) = Expr.hasList x args := by
        rw [Bool.eq_iff_iff, hasList_iff]
        simp only [List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
        constructor
        · rintro ⟨a, ha, h⟩; exact ⟨a, ha, by rwa [← hr a (by have := List.sizeOf_lt_of_mem ha; simp; omega)]⟩
        · rintro ⟨a, ha, h⟩; exact ⟨a, ha, by rwa [hr a (by have := List.sizeOf_lt_of_mem ha; simp; omega)]⟩
      simp [mentions?, Expr.has?, h]
    | bind b y s body =>
      have h1 := hr s (by simp; omega)
      have h2 := hr body (by simp; omega)
      simp [mentions?, Expr.has?, h1, h2]
    | letIn y ps d body =>
      have h1 := hr d (by simp; omega)
      have h2 := hr body (by simp; omega)
      simp [mentions?, Expr.has?, h1, h2]
    | record fs =>
      have h : (fs.attach.any fun ⟨fe, _⟩ => mentions? x fe.2) = Expr.hasFields x fs := by
        rw [Bool.eq_iff_iff, hasFields_iff]
        simp only [List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
        constructor
        · rintro ⟨a, ha, h⟩; exact ⟨a, ha, by rwa [← hr a.2 (by have := List.sizeOf_lt_of_mem ha; cases a; simp at *; omega)]⟩
        · rintro ⟨a, ha, h⟩; exact ⟨a, ha, by rwa [hr a.2 (by have := List.sizeOf_lt_of_mem ha; cases a; simp at *; omega)]⟩
      simp [mentions?, Expr.has?, h]
    | recordSet fs =>
      have h : (fs.attach.any fun ⟨fe, _⟩ => mentions? x fe.2) = Expr.hasFields x fs := by
        rw [Bool.eq_iff_iff, hasFields_iff]
        simp only [List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
        constructor
        · rintro ⟨a, ha, h⟩; exact ⟨a, ha, by rwa [← hr a.2 (by have := List.sizeOf_lt_of_mem ha; cases a; simp at *; omega)]⟩
        · rintro ⟨a, ha, h⟩; exact ⟨a, ha, by rwa [hr a.2 (by have := List.sizeOf_lt_of_mem ha; cases a; simp at *; omega)]⟩
      simp [mentions?, Expr.has?, h]
    | except f us =>
      have h0 := hr f (by simp; omega)
      have h : (us.attach.any fun ⟨q, _⟩ => (q.1.attach.any fun ⟨k, _⟩ => mentions? x k) || mentions? x q.2)
          = Expr.hasUpdates x us := by
        rw [Bool.eq_iff_iff, hasUpdates_iff]
        simp only [List.any_eq_true, List.mem_attach, true_and, Subtype.exists, Bool.or_eq_true]
        constructor
        · rintro ⟨q, hq, h | h⟩
          · obtain ⟨k, hk, h⟩ := h
            refine ⟨q, hq, .inl (hasList_iff.2 ⟨k, hk, ?_⟩)⟩
            rwa [← hr k (by have h1 := List.sizeOf_lt_of_mem hq; have h2 := List.sizeOf_lt_of_mem hk; cases q; simp at *; omega)]
          · exact ⟨q, hq, .inr (by rwa [← hr q.2 (by have h1 := List.sizeOf_lt_of_mem hq; cases q; simp at *; omega)])⟩
        · rintro ⟨q, hq, h | h⟩
          · obtain ⟨k, hk, h⟩ := hasList_iff.1 h
            exact ⟨q, hq, .inl ⟨k, hk, by rwa [hr k (by have h1 := List.sizeOf_lt_of_mem hq; have h2 := List.sizeOf_lt_of_mem hk; cases q; simp at *; omega)]⟩⟩
          · exact ⟨q, hq, .inr (by rwa [hr q.2 (by have h1 := List.sizeOf_lt_of_mem hq; cases q; simp at *; omega)])⟩
      rw [mentions?, Expr.has?, h0, h]
    | case arms other =>
      have h : (arms.attach.any fun ⟨a, _⟩ => mentions? x a.1 || mentions? x a.2) = Expr.hasArms x arms := by
        rw [Bool.eq_iff_iff, hasArms_iff]
        simp only [List.any_eq_true, List.mem_attach, true_and, Subtype.exists, Bool.or_eq_true]
        constructor
        · rintro ⟨a, ha, h | h⟩
          · exact ⟨a, ha, .inl (by rwa [← hr a.1 (by have h1 := List.sizeOf_lt_of_mem ha; cases a; simp at *; omega)])⟩
          · exact ⟨a, ha, .inr (by rwa [← hr a.2 (by have h1 := List.sizeOf_lt_of_mem ha; cases a; simp at *; omega)])⟩
        · rintro ⟨a, ha, h | h⟩
          · exact ⟨a, ha, .inl (by rwa [hr a.1 (by have h1 := List.sizeOf_lt_of_mem ha; cases a; simp at *; omega)])⟩
          · exact ⟨a, ha, .inr (by rwa [hr a.2 (by have h1 := List.sizeOf_lt_of_mem ha; cases a; simp at *; omega)])⟩
      cases other with
      | none => simp [mentions?, Expr.has?, h]
      | some o =>
        have h0 := hr o (by simp; omega)
        simp [mentions?, Expr.has?, h, h0]

/-- The two agree: `has?` is `mentions?`, so what the kernel decides is what `mentions?` says. -/
theorem mentions?_eq_has (x : _root_.String) (e : Expr) : mentions? x e = e.has? x :=
  mentions?_eq_has_aux x (sizeOf e) e (_root_.Nat.le_refl _)

/-- What `once?` asks of one module `m`, reached at fuel `n`: its definitions are in `D`, none uses one
after it, and none names (apart from its parameters) a definition of `D` from a module `m` does not
extend. -/
def onceLevel? (mods : List Module) (D : List (_root_.String × List _root_.String × Expr)) : _root_.Nat → Module → Bool
  | 0, _ => false
  | n + 1, m =>
      let own := (flatPlain mods (n + 1) m).map (·.1)
      laterUses? m.defs &&
      m.defs.all (hasDef? D) &&
      ((D.map (·.1)).filter (!own.contains ·)).all (fun y => m.defs.all fun q => q.2.1.contains y || !q.2.2.has? y)

/-- Whether module `m` and each it extends have their definitions in `D`,
none using one after it, and none naming (apart from its parameters) a
definition of `D` from a module it does not extend. -/
def once? (mods : List Module) (D : List (_root_.String × List _root_.String × Expr)) : _root_.Nat → Module → Bool
  | 0, _ => false
  | n + 1, m =>
      onceLevel? mods D (n + 1) m &&
      m.extends_.all fun x => match mods.find? (·.name == x) with
        | some e => once? mods D n e
        | none => true

/-- The modules `once?` visits, each with the fuel it is visited at, `m` first. -/
def onceTree (mods : List Module) : _root_.Nat → Module → List (_root_.Nat × Module)
  | 0, m => [(0, m)]
  | n + 1, m => (n + 1, m) :: m.extends_.flatMap fun x => match mods.find? (·.name == x) with
      | some e => onceTree mods n e
      | none => []

/-- `once?` is what `onceLevel?` says at each module `onceTree` lists, so a check can be made one
module at a time. -/
theorem once?_of_tree {mods : List Module} {D : List (_root_.String × List _root_.String × Expr)} :
    ∀ (n : _root_.Nat) (m : Module), (∀ p ∈ onceTree mods n m, onceLevel? mods D p.1 p.2 = true) →
      once? mods D n m = true
  | 0, m, h => absurd (h (0, m) (by simp [onceTree])) (by simp [onceLevel?])
  | n + 1, m, h => by
    simp only [onceTree, List.mem_cons, forall_eq_or_imp, List.forall_mem_flatMap] at h
    simp only [once?, Bool.and_eq_true, List.all_eq_true]
    refine ⟨h.1, fun x hx => ?_⟩
    have hx := h.2 x hx
    cases hf : mods.find? (·.name == x) with
    | none => rfl
    | some e => simp only [hf] at hx ⊢; exact once?_of_tree n e hx

theorem forall_mem_of_getD {α} (l : List α) (P : α → Prop) (d : α) (h : ∀ i, i < l.length → P (l.getD i d)) :
    ∀ p ∈ l, P p := by
  intro p hp
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  simpa [List.getD_eq_getElem?_getD, hi] using h i hi

theorem all_chunks {α} (f : α → Bool) (K : _root_.Nat) : ∀ (c : _root_.Nat) (l : List α), l.length ≤ c * K →
    (∀ j, j < c → ((l.drop (j * K)).take K).all f = true) → l.all f = true
  | 0, l, hl, _ => by
    have : l = [] := List.eq_nil_of_length_eq_zero (by rw [_root_.Nat.zero_mul] at hl; omega)
    simp [this]
  | c + 1, l, hl, h => by
    have h0 := h 0 (by omega)
    have h1 := all_chunks f K c (l.drop K) (by simp; rw [_root_.Nat.add_mul, _root_.Nat.one_mul] at hl; omega) fun j hj => by
      have := h (j + 1) (by omega)
      rwa [List.drop_drop, show K + j * K = (j + 1) * K by rw [_root_.Nat.add_mul, _root_.Nat.one_mul]; omega]
    rw [← List.take_append_drop K l, List.all_append]
    simp only [List.drop_zero, _root_.Nat.zero_mul] at h0
    simp [h0, h1]

/-- What `once?` asks of one module's definitions, `o` the names the module makes. -/
def onceDef? (D : List (_root_.String × List _root_.String × Expr)) (own : List _root_.String)
    (q : _root_.String × List _root_.String × Expr) : Bool :=
  ((D.map (·.1)).filter (!own.contains ·)).all fun y => q.2.1.contains y || !q.2.2.has? y

/-- The `j`th run of `K` of `m`'s definitions, checked by `onceDef?`. -/
def onceChunk? (mods : List Module) (D : List (_root_.String × List _root_.String × Expr)) (k : _root_.Nat)
    (m : Module) (j K : _root_.Nat) : Bool :=
  ((m.defs.drop (j * K)).take K).all (onceDef? D ((flatPlain mods k m).map (·.1)))

/-- The first two things `onceLevel?` asks. -/
def onceHead? (D : List (_root_.String × List _root_.String × Expr)) (m : Module) : Bool :=
  laterUses? m.defs && m.defs.all (hasDef? D)

/-- `onceLevel?` from its head and the definitions, `K` at a time: each run is one `decide`. -/
theorem onceLevel?_of_chunks {mods : List Module} {D : List (_root_.String × List _root_.String × Expr)}
    {k : _root_.Nat} {m : Module} (hk : k ≠ 0) (hh : onceHead? D m = true) (K c : _root_.Nat)
    (hc : m.defs.length ≤ c * K) (h : ∀ j, j < c → onceChunk? mods D k m j K = true) :
    onceLevel? mods D k m = true := by
  cases k with
  | zero => exact absurd rfl hk
  | succ n =>
    have hd := all_chunks (onceDef? D ((flatPlain mods (n + 1) m).map (fun p => p.1))) K c m.defs hc
      fun j hj => by simpa only [onceChunk?] using h j hj
    simp only [onceHead?, Bool.and_eq_true] at hh
    simp only [onceLevel?, Bool.and_eq_true, List.all_eq_true] at hd ⊢
    refine ⟨⟨hh.1, List.all_eq_true.1 hh.2⟩, fun y hy q hq => ?_⟩
    have := hd q hq
    simp only [onceDef?, List.all_eq_true] at this
    exact this y hy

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
    simp only [once?, onceLevel?, Bool.and_eq_true, List.all_eq_true] at h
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
        have hq' := hq _ hqm
        have hD := hq'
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
                  have := hout y (List.mem_filter.2 ⟨hyD, by simpa using hno⟩) _ hqm
                  simp [List.contains_eq_mem, hyps, has_complete hy] at this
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
            rw [den_agree d fun y hy => ag y hy (fun h => hnx (h ▸ hy)) (by simp [List.isEmpty_iff.1 hps'])]
          | false =>
            simp only [Bool.false_eq_true, if_false]
            rw [M.opOf_ext fun G as => den_agree d (Agree.unders (M.bindParams ps as) fun y hy hyl => ?_)]
            by_cases hyx : y = x
            · subst hyx; simp
            · simp only [List.lookup, beq_false_of_ne hyx]; exact ag y hy hyx (by rwa [bindParams_keys] at hyl)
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
    simp only [once?, onceLevel?, Bool.and_eq_true, List.all_eq_true] at h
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
