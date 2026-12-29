import Manyanlib.Ref.Spec.Diamond

/-! # A module that instances `LOCAL`ly

`SequenceTheorems` has `LOCAL INSTANCE NaturalsInduction` and
`LOCAL INSTANCE TLAPS`: what they define, the module alone sees, and its
theorems mention none of it. A module that extends it means the same
without them (`modSem_drop`): they make entries that are not exported, and
the definitions after them read none of those. So `Diamond.lean` and
flattening read it as a module that extends only what it extends,
and a module reached twice, `NaturalsInduction`, lists its definitions
once. -/

namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref
variable {U : Type _} {M : Model U}

/-- A module whose instances are each of a whole module, unnamed, `LOCAL`,
before any definition. -/
def localInst? (e : Module) : Bool :=
  !e.instances.isEmpty && e.instances.all fun i =>
    i.isLocal && i.params.isEmpty && i.substs.isEmpty && i.name.isEmpty && i.after == 0

/-- `e` without its instances, where `localInst?`. -/
def dropLocal (e : Module) : Module := if localInst? e then { e with instances := [] } else e

theorem dropLocal_name (e : Module) : (dropLocal e).name = e.name := by
  unfold dropLocal; split <;> rfl

theorem dropLocal_extends (e : Module) : (dropLocal e).extends_ = e.extends_ := by
  unfold dropLocal; split <;> rfl

theorem dropLocal_consts (e : Module) : (dropLocal e).consts = e.consts := by
  unfold dropLocal; split <;> rfl

theorem dropLocal_vars (e : Module) : (dropLocal e).vars = e.vars := by
  unfold dropLocal; split <;> rfl

theorem dropLocal_arities (e : Module) : (dropLocal e).arities = e.arities := by
  unfold dropLocal; split <;> rfl

theorem dropLocal_defs (e : Module) : (dropLocal e).defs = e.defs := by
  unfold dropLocal; split <;> rfl

theorem dropLocal_locals (e : Module) : (dropLocal e).locals = e.locals := by
  unfold dropLocal; split <;> rfl

theorem dropLocal_inst {e : Module} (h : localInst? e = true) : (dropLocal e).instances = [] := by
  unfold dropLocal; simp only [h, ↓reduceIte]

theorem dropLocal_of_not {e : Module} (h : localInst? e = false) : dropLocal e = e := by
  unfold dropLocal; simp only [h]; rfl

theorem find?_drop (mods : List Module) (x : _root_.String) :
    (mods.map dropLocal).find? (·.name == x) = (mods.find? (·.name == x)).map dropLocal := by
  rw [List.find?_map]
  have : ((fun e : Module => e.name == x) ∘ dropLocal) = (fun e : Module => e.name == x) :=
    funext fun e => by simp [Function.comp, dropLocal_name]
  rw [this]

/-- Whether module `m`, and each it extends, may be read without its
`LOCAL INSTANCE`s: each is of a plain module whose definitions no
definition of `m` mentions, and `m`'s definitions mention none after
them. A module with another instance is not. -/
def drops? (mods : List Module) : _root_.Nat → Module → Bool
  | 0, _ => false
  | n + 1, m =>
    laterUses? m.defs &&
    (m.instances.isEmpty || (localInst? m && m.instances.all fun i => match mods.find? (·.name == i.module) with
      | none => true
      | some N => plain? mods n N && laterUses? (flatPlain mods n N) && (declared mods n N).isEmpty &&
          m.defs.all fun q => (flatPlain mods n N).all fun r => !mentions? r.1 q.2.2)) &&
    m.extends_.all fun x => match mods.find? (·.name == x) with
      | some e => drops? mods n e
      | none => true

omit M in
/-- No unit of a module mentions a definition after it, and its instances
mention nothing, and the modules they instantiate and it extends are alike. -/
theorem unitsFlat_mk {mods : List Module} {n : _root_.Nat} {m : Module} (hd : Later m.defs)
    (hm : ∀ i ∈ m.instances, ∀ y, ¬ unitMentions mods n y (.inr i))
    (hx : ∀ x ∈ m.extends_, ∀ e, mods.find? (·.name == x) = some e → UnitsFlat mods n e)
    (hn : ∀ i ∈ m.instances, ∀ N, mods.find? (·.name == i.module) = some N → UnitsFlat mods n N) :
    UnitsFlat mods (n + 1) m := by
  refine ⟨fun pre u post e => ?_, fun q hq => ?_, hx, fun i hi' => hn i (units_inr hi')⟩
  · intro y hy
    rcases u with q | i
    · have e' := congrArg (List.filterMap Sum.getLeft?) e
      rw [units_getLeft, List.filterMap_append, List.filterMap_cons, Sum.getLeft?_inl] at e'
      rw [flatMap_unitNames] at hy
      exact (hd _ q _ e').1 y hy
    · exact hm i (units_inr (m := m) (i := i) (by rw [e]; simp)) y
  · obtain ⟨pre, post, e⟩ := List.mem_iff_append.1 (units_inl hq)
    exact (hd pre q post e).2

/-- A module of `localInst?` has its instances' units, then its definitions'. -/
theorem units_localInst {m : Module} (h : localInst? m = true) :
    units m = m.instances.map .inr ++ m.defs.map .inl := by
  have ha : ∀ i ∈ m.instances, i.after = 0 := by
    intro i hi
    simp only [localInst?, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
    exact h.2 i hi |>.2
  have hall : (List.range (m.defs.length + 1)).flatMap
      (fun i => (m.defs[i]?.map (Sum.inl : (_root_.String × List _root_.String × Expr) → _ ⊕ Instance)).toList) =
      m.defs.map Sum.inl := by
    rw [range_flatMap, List.take_of_length_le (by simp)]
  have hs : ∀ j, (m.instances.filter (·.after == j + 1)) = [] := fun j => by
    rw [List.filter_eq_nil_iff]; intro i hi; simp [ha i hi]
  have e1 : m.instances.filter (·.after == 0) = m.instances :=
    List.filter_eq_self.2 fun i hi => by simp [ha i hi]
  unfold units
  rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map] at hall ⊢
  simp only [Function.comp_def, hs, e1, List.map_nil, List.nil_append]
  rw [← hall, List.append_assoc]


omit M in
theorem lookup_ins {α} {A B R : List (_root_.String × α)} {y : _root_.String} (h : y ∉ B.map (·.1)) :
    (A ++ (B ++ R)).lookup y = (A ++ R).lookup y := by
  by_cases hA : y ∈ A.map (·.1)
  · rw [lookup_app_mem hA, lookup_app_mem hA]
  · rw [lookup_app_not hA, lookup_app_not hA, lookup_app_not h]

/-- A definition means the same above scopes that differ by names it does not mention. -/
theorem meaningOf_ins {A B R : Scope U} {x : _root_.String} {ps : List _root_.String} {d : Expr}
    (h : ∀ y ∈ B.map (·.1), ¬ Mentions y d) :
    M.meaningOf (A ++ (B ++ R)) x ps d = M.meaningOf (A ++ R) x ps d := by
  have ag : ∀ y, Mentions y d → (A ++ (B ++ R)).lookup y = (A ++ R).lookup y :=
    fun y hy => lookup_ins fun hm => h y hm hy
  unfold meaningOf
  cases hps : ps.isEmpty with
  | true => simp only [ite_true]; rw [den_agree d ag]
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    rw [M.opOf_congr fun a G => den_agree d (Agree.append (fun y hy => ?_) a)]
    by_cases hyx : y = x
    · subst hyx; simp
    · simp only [List.lookup, beq_false_of_ne hyx]; exact ag y hy

/-- One definition of a module, made after `out`. -/
noncomputable def defStep (m : Module) (ext σ : Scope U) (out : List (Bool × _root_.String × Meaning U))
    (q : _root_.String × List _root_.String × Expr) : List (Bool × _root_.String × Meaning U) :=
  (!m.locals.contains q.1, q.1, M.meaningOf (out.map (·.2) ++ ext ++ σ) q.1 q.2.1 q.2.2) :: out

/-- Definitions made after entries that mention none of them. -/
theorem defs_shift {m : Module} {ext σ : Scope U} {I : List (Bool × _root_.String × Meaning U)}
    (hI : ∀ p ∈ I, ∀ q ∈ m.defs, ¬ Mentions p.2.1 q.2.2) :
    ∀ (L : List (_root_.String × List _root_.String × Expr)), (∀ q ∈ L, q ∈ m.defs) →
      ∀ out, L.foldl (M.defStep m ext σ) (out ++ I) = L.foldl (M.defStep m ext σ) out ++ I
  | [], _, _ => rfl
  | q :: L, hL, out => by
    rw [List.foldl_cons, List.foldl_cons]
    have hs : M.defStep m ext σ (out ++ I) q = M.defStep m ext σ out q ++ I := by
      unfold defStep
      simp only [List.map_append, List.append_assoc, List.cons_append]
      rw [meaningOf_ins]
      intro y hy
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hb
      exact hI p hp q (hL q (by simp))
    rw [hs]
    exact defs_shift hI L (fun r hr => hL r (by simp [hr])) _

theorem definedSeq_noinst {mods : List Module} {n : _root_.Nat} {m : Module} {σ : Scope U}
    (hi : m.instances = []) :
    M.definedSeq mods (n + 1) m σ =
      m.defs.foldl (M.defStep m (extWith mods (fun e => M.definedSeq mods n e σ) m) σ) [] ++
        (extWith mods (fun e => M.definedSeq mods n e σ) m).map ((true, ·)) := by
  simp only [definedSeq]
  rw [units_plain hi, List.foldl_map]
  congr 1

/-- What a `LOCAL INSTANCE` of a whole module makes, after `out`. -/
noncomputable def instStep (mods : List Module) (n : _root_.Nat) (ext σ : Scope U)
    (out : List (Bool × _root_.String × Meaning U)) (i : Instance) : List (Bool × _root_.String × Meaning U) :=
  match mods.find? (·.name == i.module) with
  | none => out
  | some N =>
    let σN (ρ : Scope U) : Scope U := (declared mods n N).map (fun c =>
      (c, M.substMeaning (declaredArity mods n N c) ρ ((i.substs.lookup c).getD (.name c)))) ++ M.preludeScope
    let pre := if i.name.isEmpty then "" else i.name ++ "!"
    let names := (((M.definedSeq mods n N (σN [])).filter (·.1)).map (·.2.1)).eraseDups
    let ρ := out.map (·.2) ++ ext ++ σ
    let seen := out.map (·.2.1) ++ ext.map (·.1)
    (names.reverse.filter fun x => !seen.contains (pre ++ x)).map (fun x => (!i.isLocal, pre ++ x, M.withParams i.params ρ fun ρ' =>
      (((M.definedSeq mods n N (σN ρ')).filter (·.1)).map (·.2)).lookup x |>.getD (.exp fun _ => M.default))) ++ out

theorem definedSeq_local {mods : List Module} {n : _root_.Nat} {m : Module} {σ : Scope U}
    (h : localInst? m = true) :
    M.definedSeq mods (n + 1) m σ =
      m.defs.foldl (M.defStep m (extWith mods (fun e => M.definedSeq mods n e σ) m) σ)
        (m.instances.foldl (M.instStep mods n (extWith mods (fun e => M.definedSeq mods n e σ) m) σ) []) ++
        (extWith mods (fun e => M.definedSeq mods n e σ) m).map ((true, ·)) := by
  simp only [definedSeq]
  rw [units_localInst h, List.foldl_append, List.foldl_map, List.foldl_map]
  congr 1


/-- What `LOCAL INSTANCE`s of plain modules make: not exported, and no name any definition mentions. -/
theorem instFold_inv {mods : List Module} {n : _root_.Nat} {m : Module} {ext σ : Scope U}
    (hl : localInst? m = true)
    (hall : ∀ i ∈ m.instances, ∀ N, mods.find? (·.name == i.module) = some N →
      Plain mods n N ∧ ∀ q ∈ m.defs, ∀ r ∈ flatPlain mods n N, ¬ Mentions r.1 q.2.2) :
    ∀ p ∈ m.instances.foldl (M.instStep mods n ext σ) [],
      p.1 = false ∧ ∀ q ∈ m.defs, ¬ Mentions p.2.1 q.2.2 := by
  have hI : ∀ i ∈ m.instances, i.isLocal = true ∧ i.name.isEmpty = true := by
    intro i hi
    simp only [localInst?, Bool.and_eq_true, List.all_eq_true] at hl
    have := hl.2 i hi
    exact ⟨this.1.1.1.1, this.1.2⟩
  refine foldl_inv (fun p : Bool × _root_.String × Meaning U =>
    p.1 = false ∧ ∀ q ∈ m.defs, ¬ Mentions p.2.1 q.2.2) _ [] (fun out i hi hout p hp => ?_) (by simp)
  unfold instStep at hp
  cases hf : mods.find? (·.name == i.module) with
  | none => simp only [hf] at hp; exact hout p hp
  | some N =>
    simp only [hf] at hp
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
      obtain ⟨hlo, hna⟩ := hI i hi
      obtain ⟨hP, hq⟩ := hall i hi N hf
      have key : ∀ σ' : Scope U, ∀ b ∈ (M.definedSeq mods n N σ').filter (·.1),
          ∃ r ∈ flatPlain mods n N, r.1 = b.2.1 := fun σ' b hb => by
        have hdp := defined_plain (M := M) (σ := σ') hP
        have := (hdp.2 b.2.1).1 (List.mem_map.2 ⟨b, (List.mem_filter.1 hb).1, rfl⟩)
        obtain ⟨r, hr, e⟩ := List.mem_map.1 this
        exact ⟨r, hr, e⟩
      have hx := (List.mem_filter.1 hx).1
      rw [List.mem_reverse, List.mem_eraseDups] at hx
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
      obtain ⟨r, hr, hre⟩ := key _ b hb
      refine ⟨by simp [hlo], fun q hq' => ?_⟩
      simp only [hna, ite_true, String.empty_append]
      rw [← hre]
      exact hq q hq' r hr
    · exact hout p hp

omit M in
theorem extWith_drop {mods : List Module} {g g' : Module → List (Bool × _root_.String × Meaning U)}
    {e e' : Module} (hx : e'.extends_ = e.extends_)
    (hg : ∀ x ∈ e.extends_, ∀ f, mods.find? (·.name == x) = some f → (g f).filter (·.1) = (g' (dropLocal f)).filter (·.1)) :
    extWith mods g e = extWith (mods.map dropLocal) g' e' := by
  unfold extWith
  rw [hx]
  refine foldl_congr_mem _ _ fun x hx' acc => ?_
  simp only [find?_drop]
  cases hf : mods.find? (·.name == x) with
  | none => rfl
  | some f => simp only [Option.map_some, hg x hx' f hf]

theorem unitsFlat_drop {mods : List Module} : ∀ {n : _root_.Nat} {m : Module}, drops? mods n m = true →
    UnitsFlat mods n m ∧ UnitsFlat (mods.map dropLocal) n (dropLocal m)
  | 0, _, h => by cases h
  | n + 1, m, h => by
    simp only [drops?, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at h
    obtain ⟨⟨hlater, hinst⟩, hext⟩ := h
    have hd : Later m.defs := laterUses?_sound hlater
    have IHx : ∀ x ∈ m.extends_, ∀ e, mods.find? (·.name == x) = some e →
        UnitsFlat mods n e ∧ UnitsFlat (mods.map dropLocal) n (dropLocal e) := by
      intro x hx e hf
      have := hext x hx
      simp only [hf] at this
      exact unitsFlat_drop this
    have IHx' : ∀ x ∈ m.extends_, ∀ e', (mods.map dropLocal).find? (·.name == x) = some e' →
        UnitsFlat (mods.map dropLocal) n e' := by
      intro x hx e' hf
      rw [find?_drop] at hf
      cases hf0 : mods.find? (·.name == x) with
      | none => rw [hf0] at hf; cases hf
      | some e => rw [hf0] at hf; cases hf; exact (IHx x hx e hf0).2
    rcases hinst with hnil | ⟨hl, hall⟩
    · have hi : m.instances = [] := List.isEmpty_iff.1 hnil
      have hlf : localInst? m = false := by simp [localInst?, hnil]
      rw [dropLocal_of_not hlf]
      refine ⟨unitsFlat_mk hd (by simp [hi]) (fun x hx e hf => (IHx x hx e hf).1) (by simp [hi]),
        unitsFlat_mk hd (by simp [hi]) IHx' (by simp [hi])⟩
    · have hall' : ∀ i ∈ m.instances, ∀ N, mods.find? (·.name == i.module) = some N →
          Plain mods n N ∧ Later (flatPlain mods n N) ∧ declared mods n N = [] ∧
            ∀ q ∈ m.defs, ∀ r ∈ flatPlain mods n N, ¬ Mentions r.1 q.2.2 := by
        intro i hi N hf
        have := hall i hi
        simp only [hf, Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff] at this
        obtain ⟨⟨⟨hp, hlp⟩, hdec⟩, hmen⟩ := this
        exact ⟨plain?_sound hp, laterUses?_sound hlp, hdec, fun q hq r hr hm => by
          have := hmen q hq r hr
          rw [mentions?_complete hm] at this; cases this⟩
      refine ⟨unitsFlat_mk hd (fun i hi y hm => ?_) (fun x hx e hf => (IHx x hx e hf).1)
        (fun i hi N hf => ?_), ?_⟩
      · simp only [unitMentions] at hm
        cases hf : mods.find? (·.name == i.module) with
        | none => rw [hf] at hm; exact hm
        | some N =>
          rw [hf] at hm
          obtain ⟨c, hc, -⟩ := hm
          rw [(hall' i hi N hf).2.2.1] at hc
          cases hc
      · have := hall' i hi N hf
        exact unitsFlat_plain this.1 this.2.1
      · refine unitsFlat_mk (by rw [dropLocal_defs]; exact hd) (by simp [dropLocal_inst hl])
          (fun x hx e hf => IHx' x (by rwa [dropLocal_extends] at hx) e hf) (by simp [dropLocal_inst hl])

theorem defStep_drop (m : Module) : M.defStep (dropLocal m) = (M.defStep m : Scope U → Scope U → _) := by
  funext ext σ out q
  unfold defStep
  rw [dropLocal_locals]

theorem defined_drop {mods : List Module} : ∀ (n : _root_.Nat) (m : Module) (σ : Scope U), drops? mods n m = true →
    (M.definedSeq mods n m σ).filter (·.1) = (M.definedSeq (mods.map dropLocal) n (dropLocal m) σ).filter (·.1) ∧
    (localInst? m = false → M.definedSeq mods n m σ = M.definedSeq (mods.map dropLocal) n m σ)
  | 0, m, σ, _ => ⟨by simp [definedSeq], fun _ => by simp [definedSeq]⟩
  | n + 1, m, σ, h => by
    simp only [drops?, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at h
    obtain ⟨⟨hlater, hinst⟩, hext⟩ := h
    have ih : ∀ x ∈ m.extends_, ∀ e, mods.find? (·.name == x) = some e →
        (M.definedSeq mods n e σ).filter (·.1) =
          (M.definedSeq (mods.map dropLocal) n (dropLocal e) σ).filter (·.1) := by
      intro x hx e hf
      have := hext x hx
      simp only [hf] at this
      exact (defined_drop n e σ this).1
    have hE : ∀ m' : Module, m'.extends_ = m.extends_ →
        extWith mods (fun e => M.definedSeq mods n e σ) m =
          extWith (mods.map dropLocal) (fun e => M.definedSeq (mods.map dropLocal) n e σ) m' :=
      fun m' hx => extWith_drop hx ih
    rcases hinst with hnil | ⟨hl, hall⟩
    · have hi : m.instances = [] := List.isEmpty_iff.1 hnil
      have hlf : localInst? m = false := by simp [localInst?, hnil]
      have A : M.definedSeq mods (n + 1) m σ = M.definedSeq (mods.map dropLocal) (n + 1) m σ := by
        rw [definedSeq_noinst hi, definedSeq_noinst hi, hE m rfl]
      exact ⟨by rw [dropLocal_of_not hlf, A], fun _ => A⟩
    · refine ⟨?_, fun h' => by simp [hl] at h'⟩
      have hall' : ∀ i ∈ m.instances, ∀ N, mods.find? (·.name == i.module) = some N →
          Plain mods n N ∧ ∀ q ∈ m.defs, ∀ r ∈ flatPlain mods n N, ¬ Mentions r.1 q.2.2 := by
        intro i hi N hf
        have := hall i hi
        simp only [hf, Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff] at this
        obtain ⟨⟨⟨hp, -⟩, -⟩, hmen⟩ := this
        exact ⟨plain?_sound hp, fun q hq r hr hm => by
          have := hmen q hq r hr
          rw [mentions?_complete hm] at this; cases this⟩
      have hI := instFold_inv (M := M) (ext := extWith mods (fun e => M.definedSeq mods n e σ) m) (σ := σ) hl hall'
      rw [definedSeq_local hl, definedSeq_noinst (dropLocal_inst hl), dropLocal_defs, defStep_drop,
        ← hE _ (dropLocal_extends m)]
      generalize m.instances.foldl (M.instStep mods n (extWith mods (fun e => M.definedSeq mods n e σ) m) σ) [] = oI at hI
      have hsh := defs_shift (M := M) (m := m) (ext := extWith mods (fun e => M.definedSeq mods n e σ) m) (σ := σ)
        (I := oI) (fun p hp q hq => (hI p hp).2 q hq) m.defs (fun _ h => h) []
      rw [List.nil_append] at hsh
      rw [hsh]
      have hnil : oI.filter (·.1) = [] := List.filter_eq_nil_iff.2 (fun p hp => by simp [(hI p hp).1])
      simp only [List.filter_append, hnil, List.append_nil]

/-- A module that extends modules of `LOCAL INSTANCE`s only means the same
with the instances left out of them. -/
theorem modSem_drop {mods : List Module} {n : _root_.Nat} {m : Module} (h : drops? mods n m = true)
    (hl : localInst? m = false) (κ : Scope U) (e : Expr) :
    M.modSem mods n m κ e = M.modSem (mods.map dropLocal) n m κ e := by
  unfold modSem
  have f := unitsFlat_drop (mods := mods) h
  rw [dropLocal_of_not hl] at f
  rw [M.defined_seq f.1, M.defined_seq f.2, (defined_drop (M := M) n m _ h).2 hl]

end Manyanlib.Ref.Spec.Model
