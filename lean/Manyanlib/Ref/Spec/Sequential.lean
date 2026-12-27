import Manyanlib.Ref.Spec.Instance
import Manyanlib.Ref.Spec.Rename

/-!
# Modules whose definitions mention none after them

Where no unit of a module mentions a definition after it, nor a
definition without parameters itself, each run of its units is one unit
(`runsBy_flat`), and what the module defines (`defined`) is what its
units define one by one, an operator as `opOf` gives it (`definedSeq`,
`defined_seq`). The proofs of flattening reason of `definedSeq`.
-/

namespace Manyanlib.Ref.Spec.Model
variable {U : Type _} (M : Model U)

/-- What module `m` defines, unit by unit, each in the scope of those
before it. -/
noncomputable def definedSeq (mods : List Module) : _root_.Nat → Module → Scope U → List (Bool × _root_.String × Meaning U)
  | 0, _, _ => []
  | n + 1, m, σ =>
    let ext : Scope U := extWith mods (fun e => definedSeq mods n e σ) m
    (units m).foldl (fun out u =>
      let ρ := out.map (·.2) ++ ext ++ σ
      match u with
      | .inl (x, ps, d) =>
        (!m.locals.contains x, x, if ps.isEmpty then .exp (M.den ρ d) else .op (M.opOf ρ x ps d)) :: out
      | .inr i => match mods.find? (·.name == i.module) with
        | none => out
        | some N =>
          let σN (ρ : Scope U) : Scope U := (declared mods n N).map (fun c =>
            (c, M.substMeaning (declaredArity mods n N c) ρ ((i.substs.lookup c).getD (.name c)))) ++ M.preludeScope
          let N := twinMod mods n N
          let pre := if i.name.isEmpty then "" else i.name ++ "!"
          let names := (((definedSeq mods n N (σN [])).filter (·.1)).map (·.2.1)).eraseDups
          let seen := out.map (·.2.1) ++ ext.map (·.1)
          (names.reverse.filter fun x => !seen.contains (pre ++ x)).map (fun x => (!i.isLocal, pre ++ x, M.withParams i.params ρ fun ρ' =>
            (((definedSeq mods n N (σN ρ')).filter (·.1)).map (·.2)).lookup x |>.getD (.exp fun _ => M.default))) ++ out)
      [] ++ ext.map ((true, ·))

omit M in
/-- What a unit makes, as `namesSeq` reads it: a definition's name, or the instance. -/
def unitKey : (_root_.String × List _root_.String × Expr) ⊕ Instance → _root_.String ⊕ Instance
  | .inl q => .inl q.1
  | .inr i => .inr i

omit M in
theorem units_twinOf (xs : List _root_.String) (N : Module) :
    (units (twinOf xs N)).map unitKey = (units N).map unitKey := by
  obtain ⟨-, -, -, -, -, hi, -, hn, -, hl⟩ := twinOf_fields xs N
  unfold units
  rw [hi, hl, List.map_flatMap, List.map_flatMap]
  congr 1; funext k
  simp only [List.map_append]
  congr 1
  have : ((twinOf xs N).defs[k]?).map (·.1) = (N.defs[k]?).map (·.1) := by
    rw [← List.getElem?_map, ← List.getElem?_map, hn]
  cases h1 : (twinOf xs N).defs[k]? <;> cases h2 : N.defs[k]? <;> simp_all [unitKey]

omit M in
/-- The names `definedSeq` gives, each with whether the module exports
it: they do not depend on what anything means. -/
def namesSeq (mods : List Module) : _root_.Nat → Module → List (Bool × _root_.String)
  | 0, _ => []
  | n + 1, m =>
    let ext : List _root_.String := m.extends_.foldl (fun l x => match mods.find? (·.name == x) with
      | some e => l ++ ((namesSeq mods n e).filter (·.1)).map (·.2)
      | none => l) []
    ((units m).map unitKey).foldl (fun out u => match u with
      | .inl x => (!m.locals.contains x, x) :: out
      | .inr i => match mods.find? (·.name == i.module) with
        | none => out
        | some N =>
          let N := twinMod mods n N
          let pre := if i.name.isEmpty then "" else i.name ++ "!"
          let names := (((namesSeq mods n N).filter (·.1)).map (·.2)).eraseDups
          let seen := out.map (·.2) ++ ext
          (names.reverse.filter fun x => !seen.contains (pre ++ x)).map (fun x => (!i.isLocal, pre ++ x)) ++ out)
      [] ++ ext.map ((true, ·))

omit M in
theorem foldl_rel {α β γ : Type _} (R : α → β → Prop) {f : α → γ → α} {g : β → γ → β}
    (h : ∀ a b u, R a b → R (f a u) (g b u)) : ∀ (l : List γ) {a b}, R a b → R (l.foldl f a) (l.foldl g b)
  | [], _, _, r => r
  | u :: l, _, _, r => foldl_rel R h l (h _ _ u r)

theorem namesSeq_eq {mods : List Module} : ∀ (n : _root_.Nat) (m : Module) (σ : Scope U),
    (M.definedSeq mods n m σ).map (fun p => (p.1, p.2.1)) = namesSeq mods n m
  | 0, _, _ => rfl
  | n + 1, m, σ => by
    have ih : ∀ e : Module, ∀ σ' : Scope U, (((M.definedSeq mods n e σ').filter (·.1)).map (·.2.1)) =
        ((namesSeq mods n e).filter (·.1)).map (·.2) := fun e σ' => by
      rw [← namesSeq_eq n e σ', List.filter_map, List.map_map]
      rfl
    have hext : (extWith mods (fun e => M.definedSeq mods n e σ) m).map (·.1) =
        m.extends_.foldl (fun l x => match mods.find? (·.name == x) with
          | some e => l ++ ((namesSeq mods n e).filter (·.1)).map (·.2)
          | none => l) [] := by
      unfold extWith
      refine foldl_rel (fun (ρ : Scope U) (l : List _root_.String) => ρ.map (·.1) = l)
        (fun a b x r => ?_) m.extends_ (by rfl)
      split
      · next e he => simp only [he, List.map_append, r, List.map_map]; rw [← ih e σ]; rfl
      · next he => simp only [he]; exact r
    unfold definedSeq namesSeq
    simp only []
    rw [List.map_append, List.map_map, ← hext, List.foldl_map]
    congr 1
    · refine foldl_rel (fun (out : List (Bool × _root_.String × Meaning U)) (out' : List (Bool × _root_.String)) =>
        out.map (fun p => (p.1, p.2.1)) = out') (fun a b u r => ?_) (units m) (by rfl)
      match u with
      | .inl (x, ps, d) => simp only [List.map_cons, r, unitKey]
      | .inr i =>
        dsimp only [unitKey]
        cases he : mods.find? (·.name == i.module) with
        | none => exact r
        | some N =>
          dsimp only
          have hseen : a.map (·.2.1) = b.map (·.2) := by rw [← r, List.map_map]; rfl
          rw [List.map_append, r, List.map_map, ih, hseen]
          congr 1
    · simp only [List.map_map]; rfl

omit M in
/-- `namesSeq` reads of each unit no more than `unitKey` does. -/
theorem namesSeq_units {mods : List Module} {n : _root_.Nat} {m m' : Module} (he : m.extends_ = m'.extends_)
    (hloc : m.locals = m'.locals) (hu : (units m).map unitKey = (units m').map unitKey) :
    namesSeq mods (n + 1) m = namesSeq mods (n + 1) m' := by
  unfold namesSeq
  rw [he, hloc, hu]

omit M in
theorem namesSeq_twinOf {mods : List Module} {xs : List _root_.String} :
    ∀ {n : _root_.Nat} (N : Module), namesSeq mods n (twinOf xs N) = namesSeq mods n N
  | 0, _ => rfl
  | _ + 1, N => by
    obtain ⟨-, he, -, -, -, -, hloc, -⟩ := twinOf_fields xs N
    exact namesSeq_units he hloc (units_twinOf xs N)

omit M in
/-- Each definition mentions none made after it, nor itself unless an operator. -/
def Later (defs : List (_root_.String × List _root_.String × Expr)) : Prop :=
  ∀ pre q post, defs = pre ++ q :: post → (∀ y ∈ post.map (·.1), ¬ Uses y q) ∧ (q.2.1 = [] → ¬ Mentions q.1 q.2.2)

omit M in
theorem Later.left {P Q : List (_root_.String × List _root_.String × Expr)} (h : Later (P ++ Q)) : Later P :=
  fun pre q post e => by
    have := h pre q (post ++ Q) (by rw [e]; simp)
    exact ⟨fun y hy => this.1 y (by simp only [List.map_append, List.mem_append]; exact .inl hy), this.2⟩

omit M in
theorem Later.right {P Q : List (_root_.String × List _root_.String × Expr)} (h : Later (P ++ Q)) : Later Q :=
  fun pre q post e => h (P ++ pre) q post (by rw [e]; simp)

omit M in
theorem Later.mid {P Q R : List (_root_.String × List _root_.String × Expr)} (h : Later (P ++ Q ++ R)) : Later Q :=
  fun pre q post e => by
    have := h (P ++ pre) q (post ++ R) (by rw [e]; simp)
    exact ⟨fun y hy => this.1 y (by simp only [List.map_append, List.mem_append]; exact .inl hy), this.2⟩

omit M in
/-- No unit of `m`, nor of a module it extends or instantiates, mentions
a definition after it, nor a definition without parameters itself. -/
def UnitsFlat (mods : List Module) : _root_.Nat → Module → Prop
  | 0, _ => True
  | n + 1, m =>
    (∀ pre u post, units m = pre ++ u :: post → ∀ y ∈ post.flatMap unitNames, ¬ unitMentions mods n y u) ∧
    (∀ q, .inl q ∈ units m → q.2.1 = [] → ¬ Mentions q.1 q.2.2) ∧
    (∀ x ∈ m.extends_, ∀ e, mods.find? (·.name == x) = some e → UnitsFlat mods n e) ∧
    (∀ i, .inr i ∈ units m → ∀ N, mods.find? (·.name == i.module) = some N →
      UnitsFlat mods n (twinMod mods n N))

/-- Units none of which mentions a definition after it run one by one. -/
theorem runFold_seq {τ : Type v} {d : τ → List _root_.String} {m : _root_.String → τ → Prop}
    {E : List _root_.String → Scope U → τ → List (Bool × _root_.String × Meaning U)} {s0 : List _root_.String}
    {base : Scope U} {l : List τ} (h : ∀ pre u post, l = pre ++ u :: post → ∀ y ∈ post.flatMap d, ¬ m y u) :
    M.runFold d m E s0 base l = l.foldl (fun out u => M.runStep d m E s0 base out [u]) [] := by
  unfold runFold; rw [runsBy_flat l h, List.foldl_map]

omit M in
theorem foldl_congr_mem {α β : Type _} {f g : α → β → α} : ∀ (l : List β) (a : α), (∀ b ∈ l, ∀ a, f a b = g a b) →
    l.foldl f a = l.foldl g a
  | [], _, _ => rfl
  | b :: l, a, h => by
    rw [List.foldl_cons, List.foldl_cons, h b (.head _) a]
    exact foldl_congr_mem l _ fun b' hb => h b' (.tail _ hb)

/-- Where no unit mentions a definition after it, what a module defines
is what its units define one by one. -/
theorem defined_seq {mods : List Module} : ∀ {n : _root_.Nat} {m : Module}, UnitsFlat mods n m →
    ∀ σ : Scope U, M.defined mods n m σ = M.definedSeq mods n m σ
  | 0, _, _, _ => rfl
  | n + 1, m, ⟨hl, hself, hext, hinst⟩, σ => by
    have hE : extWith mods (fun e => M.defined mods n e σ) m = extWith mods (fun e => M.definedSeq mods n e σ) m :=
      foldl_congr_mem _ _ fun x hx ρ => by
        split
        · next e he => exact congrArg (fun l => ρ ++ (l.filter (·.1)).map (·.2)) (defined_seq (hext x hx e he) σ)
        · rfl
    rw [defined, definedSeq]
    simp only []
    rw [hE, M.runFold_seq hl]
    congr 1
    refine foldl_congr_mem _ _ fun u hu out => ?_
    unfold runStep
    simp only [List.foldl_cons, List.foldl_nil, List.map_nil, List.append_nil, List.nil_append]
    generalize extWith mods (fun e => M.definedSeq mods n e σ) m = E
    rcases u with ⟨x, ps, d⟩ | i
    · have hc : (∃ u ∈ [(Sum.inl (x, ps, d) : (_root_.String × List _root_.String × Expr) ⊕ Instance)],
          ∃ y ∈ List.flatMap unitNames [Sum.inl (x, ps, d)], unitMentions mods n y u) ↔ Uses x (x, ps, d) := by
        simp [unitNames, unitMentions]
      by_cases hm : Uses x (x, ps, d)
      · have hne : ps.isEmpty = false := by
          cases ps with
          | nil => exact absurd hm.1 (hself _ hu rfl)
          | cons => rfl
        rw [ite_pos (hc.2 hm)]
        have hF : (fun ρr => List.map (fun x => x.snd) [(!m.locals.contains x, x,
              M.plainMeaning (ρr ++ List.map (fun x => x.snd) out ++ (E ++ σ)) ps d)]) =
            M.opMean (List.map (fun x => x.snd) out ++ E ++ σ) x ps d :=
          funext fun ρr => by simp [plainMeaning, opMean, hne, List.append_assoc]
        simp only []
        rw [hF]
        simp [knot, readOff, readOffAt, knotKinds, opMean, Meaning.isOp, hne, List.append_assoc]
        rfl
      · rw [ite_neg (mt hc.1 hm)]
        have hp : ¬ Mentions x d ∨ x ∈ ps := by
          rcases Classical.em (x ∈ ps) with hp | hp
          · exact .inr hp
          · exact .inl fun h' => hm ⟨h', hp⟩
        simp [plainMeaning, M.opOf_plain hp, List.append_assoc]
    · rw [ite_neg (by simp [unitNames])]
      simp only []
      cases hN : List.find? (fun x => x.name == i.module) mods with
      | none => rfl
      | some N => simp only [defined_seq (hinst i hu N hN), List.append_assoc, List.nil_append]

end Manyanlib.Ref.Spec.Model
