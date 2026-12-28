import Manyanlib.Ref.Spec.Inline

/-! # A module with instances that is extended, written in place

`X_proof EXTENDS X`, `X` with instances: flattening takes only plain modules
where they are extended. `splice` writes the first module `m` extends into
`m`, its units before `m`'s. `modSem_splice` gives that this means the same,
where `splices?` holds: what that module extends and instantiates is plain,
and it mentions no name another module `m` extends exports. -/

namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref
variable {U : Type _} {M : Model U}

/-- A plain module means the same however deep it may nest. -/
theorem definedSeq_plain {mods : List Module} : ∀ {n : _root_.Nat} {m : Module}, plain? mods n m = true →
    ∀ σ : Scope U, M.definedSeq mods (n + 1) m σ = M.definedSeq mods n m σ
  | 0, _, h, _ => by cases h
  | n + 1, m, h, σ => by
    simp only [plain?, Bool.and_eq_true, List.all_eq_true, and_assoc] at h
    obtain ⟨hi, -, -, he⟩ := h
    have hE : extWith mods (fun e => M.definedSeq mods (n + 1) e σ) m
        = extWith mods (fun e => M.definedSeq mods n e σ) m :=
      foldl_congr_mem _ _ fun x hx ρ => by
        split
        · next e hf =>
          have := he x hx
          rw [hf] at this
          simp only [definedSeq_plain this σ]
        · rfl
    conv => lhs; rw [definedSeq]
    conv => rhs; rw [definedSeq]
    simp only []
    rw [hE]
    refine congrArg (· ++ _) (foldl_congr_mem _ _ fun u hu out => ?_)
    match u, hu with
    | .inl (_, _, _), _ => dsimp only
    | .inr i, hu =>
      have : mods.find? (·.name == i.module) = none := by simpa using hi i (units_inr hu)
      dsimp only
      rw [this]

theorem declared_plain {mods : List Module} : ∀ {n : _root_.Nat} {m : Module}, plain? mods n m = true →
    declared mods (n + 1) m = declared mods n m
  | 0, _, h => by cases h
  | n + 1, m, h => by
    simp only [plain?, Bool.and_eq_true, List.all_eq_true, and_assoc] at h
    obtain ⟨-, -, -, he⟩ := h
    conv => lhs; rw [declared]
    conv => rhs; rw [declared]
    congr 2
    refine congrArg List.flatten (List.map_congr_left fun x hx => ?_)
    split
    · next e hf =>
      have := he x hx
      rw [hf] at this
      exact declared_plain this
    · rfl

theorem declaredArity_plain {mods : List Module} (c : _root_.String) : ∀ {n : _root_.Nat} {m : Module},
    plain? mods n m = true → declaredArity mods (n + 1) m c = declaredArity mods n m c
  | 0, _, h => by cases h
  | n + 1, m, h => by
    simp only [plain?, Bool.and_eq_true, List.all_eq_true, and_assoc] at h
    obtain ⟨-, -, -, he⟩ := h
    conv => lhs; rw [declaredArity]
    conv => rhs; rw [declaredArity]
    refine foldl_congr_mem _ _ fun x hx k => ?_
    split
    · next e hf =>
      have := he x hx
      rw [hf] at this
      rw [declaredArity_plain c this]
    · rfl

/-- `m` with the module `X` it extends first written in its place. -/
def spliceIn (X m : Module) : Module :=
  { m with
    extends_ := X.extends_ ++ m.extends_.tail
    defs := X.defs ++ m.defs
    instances := X.instances ++ m.instances.map fun (i : Instance) => { i with after := i.after + X.defs.length }
    consts := X.consts ++ m.consts
    vars := X.vars ++ m.vars
    arities := X.arities ++ m.arities }

/-- `m` with the module it extends first written in its place. -/
def splice (mods : List Module) (m : Module) : Module :=
  match m.extends_.head?.bind fun x => mods.find? (·.name == x) with
  | some X => spliceIn X m
  | none => m

/-- A unit where `k` definitions are written before its module's own. -/
def shiftUnit (k : _root_.Nat) : (_root_.String × List _root_.String × Expr) ⊕ Instance →
    (_root_.String × List _root_.String × Expr) ⊕ Instance
  | .inl q => .inl q
  | .inr i => .inr { i with after := i.after + k }

theorem units_spliceIn {X m : Module} (h : ∀ i ∈ X.instances, i.after ≤ X.defs.length) :
    units (spliceIn X m) = units X ++ (units m).map (shiftUnit X.defs.length) := by
  have low : ∀ j ∈ List.range X.defs.length,
      ((spliceIn X m).instances.filter (·.after == j)).map (Sum.inr (α := _root_.String × List _root_.String × Expr)) ++
          ((spliceIn X m).defs[j]?.map .inl).toList
        = (X.instances.filter (·.after == j)).map .inr ++ (X.defs[j]?.map .inl).toList := by
    intro j hj
    rw [List.mem_range] at hj
    have : (m.instances.map fun (i : Instance) => { i with after := i.after + X.defs.length }).filter (·.after == j) = [] := by
      rw [List.filter_eq_nil_iff]
      intro i hi
      obtain ⟨i', _, rfl⟩ := List.mem_map.1 hi
      simp; omega
    simp only [spliceIn]
    rw [List.filter_append, this, List.append_nil, List.getElem?_append_left hj]
  have high : ∀ j,
      ((spliceIn X m).instances.filter (·.after == X.defs.length + j)).map
          (Sum.inr (α := _root_.String × List _root_.String × Expr)) ++
        ((spliceIn X m).defs[X.defs.length + j]?.map .inl).toList
      = (X.instances.filter (·.after == X.defs.length + j)).map .inr ++
        (((m.instances.filter fun (i : Instance) => i.after == j).map Sum.inr ++ (m.defs[j]?.map Sum.inl).toList).map
          (shiftUnit X.defs.length)) := by
    intro j
    have d : (X.defs ++ m.defs)[X.defs.length + j]? = m.defs[j]? := by
      rw [List.getElem?_append_right (by omega)]; congr 1; omega
    have f : (m.instances.map fun (i : Instance) => { i with after := i.after + X.defs.length }).filter
          (·.after == X.defs.length + j)
        = (m.instances.filter (·.after == j)).map fun (i : Instance) => { i with after := i.after + X.defs.length } := by
      rw [List.filter_map]
      congr 1
      refine List.filter_congr fun i _ => ?_
      rw [Bool.eq_iff_iff]
      simp; omega
    simp only [spliceIn]
    rw [List.filter_append, f, d, List.map_append, List.append_assoc, List.map_append, List.map_map, List.map_map]
    congr 2
    cases m.defs[j]? <;> rfl
  have len : (spliceIn X m).defs.length + 1 = X.defs.length + (m.defs.length + 1) := by
    simp [spliceIn, Nat.add_assoc]
  unfold units
  rw [len, List.range_add, List.flatMap_append, List.flatMap_map, List.range_succ (n := X.defs.length),
    List.flatMap_append, List.flatMap_singleton, List.append_assoc]
  congr 1
  · exact congrArg List.flatten (List.map_congr_left low)
  · rw [List.getElem?_eq_none (Nat.le_refl X.defs.length), Option.map_none, Option.toList_none, List.append_nil,
      List.map_flatMap, List.range_succ_eq_map (n := m.defs.length), List.flatMap_cons, List.flatMap_cons,
      high 0, Nat.add_zero, List.append_assoc, List.flatMap_map, List.flatMap_map]
    congr 2
    refine congrArg List.flatten (List.map_congr_left fun j _ => ?_)
    have : X.instances.filter (·.after == X.defs.length + (j + 1)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro i hi
      have := h i hi
      simp; omega
    rw [high (j + 1), this]; rfl

/-- Whether the module `m` extends first may be written in its place,
`m` nesting `n + 2` deep. -/
def splices? (mods : List Module) (n : _root_.Nat) (m : Module) : Bool :=
  match m.extends_.head?.bind fun x => mods.find? (·.name == x) with
  | none => false
  | some X =>
    let rest := m.extends_.tail.filterMap fun x => mods.find? (·.name == x)
    let theirs := rest.flatMap fun e => (flatPlain mods (n + 1) e).map (·.1)
    (X.extends_.filterMap fun x => mods.find? (·.name == x)).all (fun e => plain? mods n e && plain? mods (n + 1) e &&
      laterUses? (flatPlain mods n e) && laterUses? (flatPlain mods (n + 1) e)) && X.locals.isEmpty && m.locals.isEmpty &&
    X.instances.all (fun i => !i.isLocal && !i.name.isEmpty && decide (i.after ≤ X.defs.length) &&
      match mods.find? (·.name == i.module) with
      | none => true
      | some N => plain? mods n N && plain? mods (n + 1) N && untwinned? mods n N && untwinned? mods (n + 1) N &&
          laterUses? (flatPlain mods n N) &&
          laterUses? (flatPlain mods (n + 1) N) &&
          theirs.all fun r => (declared mods n N).all fun c => !mentions? r ((i.substs.lookup c).getD (.name c))) &&
    rest.all (fun e => plain? mods (n + 1) e && laterUses? (flatPlain mods (n + 1) e)) &&
    theirs.all (fun r => X.defs.all (fun q => !mentions? r q.2.2) && r.toList.all (· != '!')) &&
    m.instances.all (fun i => match mods.find? (·.name == i.module) with
      | none => true
      | some N => plain? mods (n + 1) N && untwinned? mods (n + 1) N && laterUses? (flatPlain mods (n + 1) N)) &&
    unitsLater? mods (n + 1) (units m) && laterUses? m.defs &&
    unitsLater? mods n (units X) && laterUses? X.defs &&
    unitsLater? mods (n + 1) (units (spliceIn X m)) && laterUses? (spliceIn X m).defs

/-- What the module of `mods` named `x` exports, `g e` what `e` defines. -/
def extOne (mods : List Module) (g : Module → List (Bool × _root_.String × Meaning U)) (x : _root_.String) : Scope U :=
  ((mods.find? (·.name == x)).map fun e => ((g e).filter (·.1)).map (·.2)).getD []

omit M in
theorem extWith_flatMap (mods : List Module) (g : Module → List (Bool × _root_.String × Meaning U)) (m : Module) :
    extWith mods g m = m.extends_.flatMap (extOne mods g) := by
  unfold extWith
  suffices ∀ (xs : List _root_.String) (acc : Scope U), xs.foldl (fun ρ x => match mods.find? (·.name == x) with
      | some e => ρ ++ ((g e).filter (·.1)).map (·.2)
      | none => ρ) acc = acc ++ xs.flatMap (extOne mods g) by exact this _ []
  intro xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro acc
    rw [List.foldl_cons, ih, List.flatMap_cons, extOne]
    cases mods.find? (·.name == x) <;> simp

theorem withParams_congr {ps : List _root_.String} {ρ ρ' : Scope U} {f g : Scope U → Meaning U}
    (h : ∀ ρ₀ : Scope U, f (ρ₀ ++ ρ) = g (ρ₀ ++ ρ')) : M.withParams ps ρ f = M.withParams ps ρ' g := by
  unfold withParams
  split
  · exact h []
  · exact congrArg Meaning.op (funext fun as => by simp only [h])

/-- A module `m` means what it does with the module it extends first
written in its place. -/
theorem definedSeq_splice {mods : List Module} {n : _root_.Nat} {m : Module} (h : splices? mods n m = true)
    (σ : Scope U) : M.definedSeq mods (n + 2) m σ = M.definedSeq mods (n + 2) (splice mods m) σ := by
  unfold splices? at h
  cases hX : m.extends_.head?.bind fun x => mods.find? (·.name == x) with
  | none => rw [hX] at h; cases h
  | some X =>
    rw [hX] at h
    simp only [Bool.and_eq_true, List.all_eq_true, and_assoc] at h
    obtain ⟨hXe, hXl, hml, hXi, hrest, htheirs, -, -, -, -, -, -, -⟩ := h
    rw [show splice mods m = spliceIn X m by unfold splice; rw [hX]]
    obtain ⟨x, xs, hm, hf⟩ : ∃ x xs, m.extends_ = x :: xs ∧ mods.find? (·.name == x) = some X := by
      cases e : m.extends_ with
      | nil => rw [e] at hX; cases hX
      | cons x xs => rw [e] at hX; exact ⟨x, xs, rfl, hX⟩
    have hXl : X.locals = [] := List.isEmpty_iff.1 hXl
    have hml : m.locals = [] := List.isEmpty_iff.1 hml
    have after : ∀ i ∈ X.instances, i.after ≤ X.defs.length := fun i hi => by
      have := hXi i hi
      simp only [decide_eq_true_eq] at this
      exact this.2.2.1
    -- what the other modules `m` extends export
    let rest : Scope U := xs.flatMap (extOne mods fun e => M.definedSeq mods (n + 1) e σ)
    let theirs := (xs.filterMap fun y => mods.find? (·.name == y)).flatMap fun e =>
      (flatPlain mods (n + 1) e).map (·.1)
    have hrestN : ∀ y ∈ rest.map (·.1), y ∈ theirs := by
      intro y hy
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
      obtain ⟨z, hz, hp⟩ := List.mem_flatMap.1 hp
      unfold extOne at hp
      cases he : mods.find? (·.name == z) with
      | none => rw [he] at hp; cases hp
      | some e =>
      rw [he] at hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      have he' : e ∈ xs.filterMap fun y => mods.find? (·.name == y) := List.mem_filterMap.2 ⟨z, hz, he⟩
      have pe := hrest e (by rw [hm]; exact he')
      have hp' := plain?_sound pe.1
      refine List.mem_flatMap.2 ⟨e, he', ((defined_plain (M := M) (σ := σ) hp').2 _).1 ?_⟩
      exact List.mem_map.2 ⟨q, (List.mem_filter.1 hq).1, rfl⟩
    have htheirs : ∀ y ∈ theirs, (∀ q ∈ X.defs, mentions? y q.2.2 = false) ∧ '!' ∉ y.toList := by
      intro y hy
      have := htheirs y (by rw [hm]; exact hy)
      simp only [Bool.not_eq_true'] at this
      exact ⟨this.1, fun hc => by simpa using this.2 _ hc⟩
    have miss : ∀ {y}, y ∉ rest.map (·.1) → rest.lookup y = none := fun h => by
      rw [List.lookup_eq_none_iff]
      intro p hp
      exact bne_iff_ne.2 fun e => h (List.mem_map.2 ⟨p, hp, e.symm⟩)
    -- so `X`'s units read the same with `rest` beneath them
    have under : ∀ (ρ : Scope U) (y : _root_.String), y ∉ theirs →
        (ρ ++ σ).lookup y = (ρ ++ rest ++ σ).lookup y := by
      intro ρ y hy
      rw [List.append_assoc, List.lookup_append, List.lookup_append, List.lookup_append,
        miss fun h => hy (hrestN y h), Option.none_or]
    -- and what `X` extends does
    let xExt : Scope U := X.extends_.flatMap (extOne mods fun e => M.definedSeq mods (n + 1) e σ)
    let ext : Scope U := extWith mods (fun e => M.definedSeq mods (n + 1) e σ) m
    let ext1 : Scope U := extWith mods (fun e => M.definedSeq mods (n + 1) e σ) (spliceIn X m)
    have hext1 : ext1 = xExt ++ rest := by
      show extWith mods _ (spliceIn X m) = _
      rw [extWith_flatMap]
      show (X.extends_ ++ m.extends_.tail).flatMap _ = _
      rw [List.flatMap_append, hm]
      rfl
    have hX0 : extWith mods (fun e => M.definedSeq mods n e σ) X = xExt := by
      rw [extWith_flatMap]
      refine congrArg List.flatten (List.map_congr_left fun y hy => ?_)
      unfold extOne
      cases he : mods.find? (·.name == y) with
      | none => rfl
      | some e =>
        have := hXe e (List.mem_filterMap.2 ⟨y, hy, he⟩)
        simp only [Option.map_some, definedSeq_plain this.1]
    generalize houtX : (M.definedSeq mods (n + 1) X σ) = outX
    have hflag : ∀ q ∈ outX, q.1 = true := by
      rw [← houtX, definedSeq, hX0]
      simp only []
      refine fun q hq => (List.mem_append.1 hq).elim (fun hq => ?_) fun hq => by
        obtain ⟨y, -, rfl⟩ := List.mem_map.1 hq; rfl
      revert hq
      refine List.foldlRecOn (motive := fun (out : List (Bool × _root_.String × Meaning U)) => q ∈ out → q.1 = true)
        (units X) _ ?_ (fun out ho u hu => ?_)
      · exact fun h => nomatch h
      cases u with
      | inl p =>
        obtain ⟨y, ps, d⟩ := p
        intro hq
        rcases List.mem_cons.1 hq with rfl | hq
        · simp [hXl]
        · exact ho hq
      | inr i =>
        have hi := hXi i (units_inr hu)
        simp only [Bool.not_eq_true'] at hi
        dsimp only
        split
        · exact ho
        · intro hq
          rcases List.mem_append.1 hq with hq | hq
          · obtain ⟨y, -, rfl⟩ := List.mem_map.1 hq
            simp [hi.1]
          · exact ho hq
    have hext : ext = outX.map (·.2) ++ rest := by
      show extWith mods _ m = _
      rw [extWith_flatMap, hm, List.flatMap_cons, extOne, hf]
      simp only [Option.map_some, Option.getD_some, houtX, List.filter_eq_self.2 hflag]
      rfl
    conv => lhs; rw [definedSeq]
    conv => rhs; rw [definedSeq]
    simp only []
    rw [show extWith mods (fun e => M.definedSeq mods (n + 1) e σ) m = outX.map (·.2) ++ rest from hext,
      show extWith mods (fun e => M.definedSeq mods (n + 1) e σ) (spliceIn X m) = xExt ++ rest from hext1,
      units_spliceIn after, List.foldl_append]
    -- `X`'s units, as `X` alone runs them
    have theirRun : ∀ (us : List ((_root_.String × List _root_.String × Expr) ⊕ Instance)), (∀ u ∈ us, u ∈ units X) →
        ∀ out : List (Bool × _root_.String × Meaning U), us.foldl (fun out u =>
          let ρ := out.map (·.2) ++ xExt ++ σ
          match u with
          | .inl (y, ps, d) =>
            (!X.locals.contains y, y, if ps.isEmpty then .exp (M.den ρ d) else .op (M.opOf ρ y ps d)) :: out
          | .inr i => match mods.find? (·.name == i.module) with
            | none => out
            | some N =>
              let σN (ρ : Scope U) : Scope U := (declared mods n N).map (fun c =>
                (c, M.substMeaning (declaredArity mods n N c) ρ ((i.substs.lookup c).getD (.name c)))) ++ M.preludeScope
              let pre := if i.name.isEmpty then "" else i.name ++ "!"
              let names := (((M.definedSeq mods n (twinMod mods n N) (σN [])).filter (·.1)).map (·.2.1)).eraseDups
              let seen := out.map (·.2.1) ++ xExt.map (·.1)
              (names.reverse.filter fun y => !seen.contains (pre ++ y)).map (fun y => (!i.isLocal, pre ++ y,
                M.withParams i.params ρ fun ρ' =>
                  (((M.definedSeq mods n (twinMod mods n N) (σN ρ')).filter (·.1)).map (·.2)).lookup y |>.getD (.exp fun _ => M.default))) ++ out)
          out
        = us.foldl (fun out u =>
          let ρ := out.map (·.2) ++ (xExt ++ rest) ++ σ
          match u with
          | .inl (y, ps, d) =>
            (!(spliceIn X m).locals.contains y, y, if ps.isEmpty then .exp (M.den ρ d) else .op (M.opOf ρ y ps d)) :: out
          | .inr i => match mods.find? (·.name == i.module) with
            | none => out
            | some N =>
              let σN (ρ : Scope U) : Scope U := (declared mods (n + 1) N).map (fun c =>
                (c, M.substMeaning (declaredArity mods (n + 1) N c) ρ ((i.substs.lookup c).getD (.name c)))) ++ M.preludeScope
              let pre := if i.name.isEmpty then "" else i.name ++ "!"
              let names := (((M.definedSeq mods (n + 1) (twinMod mods (n + 1) N) (σN [])).filter (·.1)).map (·.2.1)).eraseDups
              let seen := out.map (·.2.1) ++ (xExt ++ rest).map (·.1)
              (names.reverse.filter fun y => !seen.contains (pre ++ y)).map (fun y => (!i.isLocal, pre ++ y,
                M.withParams i.params ρ fun ρ' =>
                  (((M.definedSeq mods (n + 1) (twinMod mods (n + 1) N) (σN ρ')).filter (·.1)).map (·.2)).lookup y |>.getD (.exp fun _ => M.default))) ++ out)
          out := by
      intro us
      induction us with
      | nil => intros; rfl
      | cons u us ih =>
        intro hu out
        have hu' := hu u (.head _)
        have ih := ih fun v hv => hu v (.tail _ hv)
        simp only [List.foldl_cons] at ih ⊢
        rw [ih]
        congr 1
        cases u with
        | inl q =>
          obtain ⟨y, ps, d⟩ := q
          have a : Agree (out.map (·.2) ++ xExt ++ σ) (out.map (·.2) ++ (xExt ++ rest) ++ σ) d := fun z hz => by
            rw [← List.append_assoc (out.map (·.2))]
            exact under _ z fun hz' => by
              have := (htheirs z hz').1 _ (units_inl hu')
              rw [mentions?_complete hz] at this
              cases this
          have l : X.locals.contains y = (spliceIn X m).locals.contains y := by
            show _ = m.locals.contains y
            rw [hXl, hml]
          simp only [l]
          exact congrArg (fun v => (!(spliceIn X m).locals.contains y, y, v) :: out)
            (meaningOf_congr (M := M) (x := y) (ps := ps) a)
        | inr i =>
          have hi := hXi i (units_inr hu')
          simp only [decide_eq_true_eq, Bool.not_eq_true'] at hi
          obtain ⟨-, hname, -, hN⟩ := hi
          cases hfN : mods.find? (·.name == i.module) with
          | none => dsimp only; rw [hfN]
          | some N =>
            simp only [hfN, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', and_assoc] at hN
            obtain ⟨p0, p1, htw, htw', -, -, hsub⟩ := hN
            have subst : ∀ (ρ : Scope U),
                (declared mods n N).map (fun c => (c, M.substMeaning (declaredArity mods n N c)
                  (ρ ++ (out.map (·.2) ++ xExt ++ σ)) ((i.substs.lookup c).getD (.name c))))
                = (declared mods n N).map (fun c => (c, M.substMeaning (declaredArity mods n N c)
                  (ρ ++ (out.map (·.2) ++ (xExt ++ rest) ++ σ)) ((i.substs.lookup c).getD (.name c)))) := fun ρ => by
              refine List.map_congr_left fun c hc => ?_
              have a : Agree (ρ ++ (out.map (·.2) ++ xExt ++ σ)) (ρ ++ (out.map (·.2) ++ (xExt ++ rest) ++ σ))
                  ((i.substs.lookup c).getD (.name c)) := fun z hz =>
                lookup_app_congr rfl (by
                  rw [← List.append_assoc (out.map (·.2))]
                  exact under _ z fun hz' => by
                    have := hsub z (by rw [hm]; exact hz') c hc
                    rw [mentions?_complete hz] at this
                    cases this)
              rw [M.substMeaning_congr (M.argMeaning_agree a)]
            simp only [hfN, declared_plain p0, declaredArity_plain _ p0, untwinned?_sound htw, untwinned?_sound htw', definedSeq_plain p0]
            have pre : (if i.name.isEmpty then "" else i.name ++ "!") = i.name ++ "!" := by
              simp [show i.name.isEmpty = false from hname]
            simp only [pre]
            congr 1
            have seen : ∀ y : _root_.String,
                (out.map (·.2.1) ++ xExt.map (·.1)).contains (i.name ++ "!" ++ y)
                  = (out.map (·.2.1) ++ (xExt ++ rest).map (·.1)).contains (i.name ++ "!" ++ y) := by
              intro y
              have no : i.name ++ "!" ++ y ∉ rest.map (·.1) := fun h =>
                (htheirs _ (hrestN _ h)).2 (by simp [String.toList_append])
              rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, List.map_append,
                ← List.append_assoc]
              exact ⟨List.mem_append_left _, fun h => (List.mem_append.1 h).resolve_right no⟩
            simp only [seen]
            refine List.map_congr_left fun y _ => ?_
            refine congrArg (fun v => (!i.isLocal, i.name ++ "!" ++ y, v)) (M.withParams_congr fun ρ₀ => ?_)
            simp only [subst ρ₀]
    -- `m`'s units, with `X`'s entries beneath them
    obtain ⟨o, ho⟩ : ∃ o : List (Bool × _root_.String × Meaning U), outX = o ++ xExt.map ((true, ·)) := by
      rw [← houtX, definedSeq, hX0]
      exact ⟨_, rfl⟩
    have own : ∀ (us : List ((_root_.String × List _root_.String × Expr) ⊕ Instance))
        (out : List (Bool × _root_.String × Meaning U)), us.foldl (fun out u =>
          let ρ := out.map (·.2) ++ (o.map (·.2) ++ (xExt ++ rest)) ++ σ
          match u with
          | .inl (y, ps, d) =>
            (!m.locals.contains y, y, if ps.isEmpty then .exp (M.den ρ d) else .op (M.opOf ρ y ps d)) :: out
          | .inr i => match mods.find? (·.name == i.module) with
            | none => out
            | some N =>
              let σN (ρ : Scope U) : Scope U := (declared mods (n + 1) N).map (fun c =>
                (c, M.substMeaning (declaredArity mods (n + 1) N c) ρ ((i.substs.lookup c).getD (.name c)))) ++ M.preludeScope
              let pre := if i.name.isEmpty then "" else i.name ++ "!"
              let names := (((M.definedSeq mods (n + 1) (twinMod mods (n + 1) N) (σN [])).filter (·.1)).map (·.2.1)).eraseDups
              let seen := out.map (·.2.1) ++ (o.map (·.2) ++ (xExt ++ rest)).map (·.1)
              (names.reverse.filter fun y => !seen.contains (pre ++ y)).map (fun y => (!i.isLocal, pre ++ y,
                M.withParams i.params ρ fun ρ' =>
                  (((M.definedSeq mods (n + 1) (twinMod mods (n + 1) N) (σN ρ')).filter (·.1)).map (·.2)).lookup y |>.getD (.exp fun _ => M.default))) ++ out)
          out ++ o
        = (us.map (shiftUnit X.defs.length)).foldl (fun out u =>
          let ρ := out.map (·.2) ++ (xExt ++ rest) ++ σ
          match u with
          | .inl (y, ps, d) =>
            (!(spliceIn X m).locals.contains y, y, if ps.isEmpty then .exp (M.den ρ d) else .op (M.opOf ρ y ps d)) :: out
          | .inr i => match mods.find? (·.name == i.module) with
            | none => out
            | some N =>
              let σN (ρ : Scope U) : Scope U := (declared mods (n + 1) N).map (fun c =>
                (c, M.substMeaning (declaredArity mods (n + 1) N c) ρ ((i.substs.lookup c).getD (.name c)))) ++ M.preludeScope
              let pre := if i.name.isEmpty then "" else i.name ++ "!"
              let names := (((M.definedSeq mods (n + 1) (twinMod mods (n + 1) N) (σN [])).filter (·.1)).map (·.2.1)).eraseDups
              let seen := out.map (·.2.1) ++ (xExt ++ rest).map (·.1)
              (names.reverse.filter fun y => !seen.contains (pre ++ y)).map (fun y => (!i.isLocal, pre ++ y,
                M.withParams i.params ρ fun ρ' =>
                  (((M.definedSeq mods (n + 1) (twinMod mods (n + 1) N) (σN ρ')).filter (·.1)).map (·.2)).lookup y |>.getD (.exp fun _ => M.default))) ++ out)
          (out ++ o) := by
      intro us
      induction us with
      | nil => intros; rfl
      | cons u us ih =>
        intro out
        simp only [List.map_cons, List.foldl_cons]
        rw [ih]
        congr 1
        have e1 : (out ++ o).map (·.2) ++ (xExt ++ rest) = out.map (·.2) ++ (o.map (·.2) ++ (xExt ++ rest)) := by
          simp only [List.map_append, List.append_assoc]
        have e2 : (out ++ o).map (·.2.1) ++ (xExt ++ rest).map (·.1)
            = out.map (·.2.1) ++ (o.map (·.2) ++ (xExt ++ rest)).map (·.1) := by simp [Function.comp_def]
        cases u with
        | inl q =>
          obtain ⟨y, ps, d⟩ := q
          simp only [shiftUnit, e1, List.cons_append]
          rfl
        | inr i =>
          simp only [shiftUnit, e1, e2]
          cases mods.find? (·.name == i.module) with
          | none => rfl
          | some N => simp only [List.append_assoc]
    have back : (outX.map (·.2)).map ((true, ·)) = outX := by
      rw [List.map_map]
      refine (List.map_congr_left (g := id) fun q hq => ?_).trans (List.map_id _)
      show (true, q.2) = q
      rw [← hflag q hq]
    have split : outX.map (·.2) ++ rest = o.map (·.2) ++ (xExt ++ rest) := by
      rw [ho]; simp [Function.comp_def]
    have whole : (outX.map (·.2) ++ rest).map ((true, ·)) = o ++ (xExt ++ rest).map ((true, ·)) := by
      rw [List.map_append, back, ho, List.map_append, List.append_assoc]
    rw [whole, ← List.append_assoc, split]
    refine congrArg (· ++ _) ((own (units m) []).trans ?_)
    refine congrArg (fun o => List.foldl _ o _) ?_
    rw [List.nil_append]
    refine List.append_cancel_right (bs := xExt.map ((true, ·))) ?_
    rw [← ho, ← houtX, definedSeq, hX0]
    have := theirRun (units X) (fun _ h => h) []
    exact congrArg (· ++ _) this

omit M in
theorem unitsFlat_splice {mods : List Module} {n : _root_.Nat} {m : Module} (h : splices? mods n m = true) :
    UnitsFlat mods (n + 2) m ∧ UnitsFlat mods (n + 2) (splice mods m) := by
  unfold splices? at h
  cases hX : m.extends_.head?.bind fun x => mods.find? (·.name == x) with
  | none => rw [hX] at h; cases h
  | some X =>
    rw [hX] at h
    simp only [Bool.and_eq_true, List.all_eq_true, and_assoc] at h
    obtain ⟨hXe, -, -, hXi, hrest, -, hmi, hu, hd, huX, hdX, hu1, hd1⟩ := h
    rw [show splice mods m = spliceIn X m by unfold splice; rw [hX]]
    obtain ⟨x, xs, hm, hf⟩ : ∃ x xs, m.extends_ = x :: xs ∧ mods.find? (·.name == x) = some X := by
      cases e : m.extends_ with
      | nil => rw [e] at hX; cases hX
      | cons x xs => rw [e] at hX; exact ⟨x, xs, rfl, hX⟩
    have self : ∀ {m : Module}, laterUses? m.defs = true → ∀ q, .inl q ∈ units m → q.2.1 = [] →
        ¬ Mentions q.1 q.2.2 := by
      intro m hd q hq
      obtain ⟨pre, post, e⟩ := List.mem_iff_append.1 (units_inl hq)
      exact (laterUses?_sound hd pre q post e).2
    have plain : ∀ {e : Module}, plain? mods (n + 1) e = true → laterUses? (flatPlain mods (n + 1) e) = true →
        UnitsFlat mods (n + 1) e := fun p l => unitsFlat_plain (plain?_sound p) (laterUses?_sound l)
    have others : ∀ y ∈ xs, ∀ e, mods.find? (·.name == y) = some e → UnitsFlat mods (n + 1) e := by
      intro y hy e he
      have := hrest e (by rw [hm]; exact List.mem_filterMap.2 ⟨y, hy, he⟩)
      exact plain this.1 this.2
    have theirs : ∀ i ∈ X.instances, ∀ N, mods.find? (·.name == i.module) = some N →
        UnitsFlat mods n (twinMod mods n N) ∧ UnitsFlat mods (n + 1) (twinMod mods (n + 1) N) := by
      intro i hi N hf
      have := hXi i hi
      simp only [hf, Bool.and_eq_true, and_assoc] at this
      obtain ⟨-, -, -, p0, p1, htw, htw', l0, l, -⟩ := this
      rw [untwinned?_sound htw, untwinned?_sound htw']
      exact ⟨unitsFlat_plain (plain?_sound p0) (laterUses?_sound l0), plain p1 l⟩
    have mine : ∀ i ∈ m.instances, ∀ N, mods.find? (·.name == i.module) = some N →
        UnitsFlat mods (n + 1) (twinMod mods (n + 1) N) := by
      intro i hi N hf
      have := hmi i hi
      simp only [hf, Bool.and_eq_true] at this
      rw [untwinned?_sound this.1.2]
      exact plain this.1.1 this.2
    have hX1 : UnitsFlat mods (n + 1) X := by
      refine ⟨unitsLater?_sound huX, self hdX, fun y hy e he => ?_, fun i hi N hf => (theirs i (units_inr hi) N hf).1⟩
      have := hXe e (List.mem_filterMap.2 ⟨y, hy, he⟩)
      cases n with
      | zero => cases this.1
      | succ n => exact unitsFlat_plain (plain?_sound this.1) (laterUses?_sound this.2.2.1)
    refine ⟨⟨unitsLater?_sound hu, self hd, fun y hy e he => ?_, fun i hi => mine i (units_inr hi)⟩,
      ⟨unitsLater?_sound hu1, self hd1, fun y hy e he => ?_, fun i hi N hfN => ?_⟩⟩
    · rw [hm] at hy
      rcases List.mem_cons.1 hy with rfl | hy
      · rw [hf] at he; cases he; exact hX1
      · exact others y hy e he
    · rcases List.mem_append.1 hy with hy | hy
      · have := hXe e (List.mem_filterMap.2 ⟨y, hy, he⟩)
        exact plain this.2.1 this.2.2.2
      · rw [hm] at hy
        exact others y hy e he
    · rcases List.mem_append.1 (units_inr hi) with hi | hi
      · exact (theirs i hi N hfN).2
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
        exact mine j hj N hfN

/-- What a module means as written is what it means with the module it
extends first written in its place. -/
theorem modSem_splice {mods : List Module} {n : _root_.Nat} {m : Module} (h : splices? mods n m = true)
    (κ : Scope U) (e : Expr) : M.modSem mods (n + 2) m κ e = M.modSem mods (n + 2) (splice mods m) κ e := by
  unfold modSem
  have f := unitsFlat_splice h
  rw [M.defined_seq f.1, M.defined_seq f.2, M.definedSeq_splice h]

end Manyanlib.Ref.Spec.Model
