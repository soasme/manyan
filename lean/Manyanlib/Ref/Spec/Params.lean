import Manyanlib.Ref.Spec.Consts

/-!
# Parameters named apart

`ref` renames an operator's parameter that a definition is named as
(`Module.paramsApart`): `Path(G) == ... G ...` before `G == ...` becomes
`Path(G#) == ... G# ...`. A parameter means its argument by any name, so
the renamed definition means what the written one does (`meaningOf_apart`),
and so do the definitions in order (`scopeOf_apart`).
-/
namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref
variable {U : Type _} {M : Model U}

omit M in
/-- `ps₀` renamed to `ps`, place by place: each that changes, to its image. -/
def apartRen (ps₀ ps : List _root_.String) (y : _root_.String) : Option _root_.String :=
  match (ps₀.zip ps).lookup y with
  | some y' => if y' = y then none else some y'
  | none => none

omit M in
/-- Whether `q` is `q₀`, or `q₀` with its parameters renamed, each renamed one
and its image bound nowhere in the body nor one `den` binds itself, and
the image not used there nor a parameter of `q₀`. -/
def apartOk? (q₀ q : _root_.String × List _root_.String × Expr) : Bool :=
  q₀.1 == q.1 && q₀.2.1 == q.2.1 && q₀.2.2.same q.2.2 ||
  q₀.1 == q.1 && q₀.2.1.length == q.2.1.length && decide q₀.2.1.Nodup && decide q.2.1.Nodup &&
  (q₀.2.2.rename (renamer (apartRen q₀.2.1 q.2.1))).same q.2.2 &&
  (q₀.2.1.zip q.2.1).all fun (p, p') => p == p' ||
    (!["@", "$self", "$any", "SelectSeq"].contains p && !["@", "$self", "$any", "SelectSeq"].contains p' &&
      !q₀.2.2.binders.contains p && !q₀.2.2.binders.contains p' && !q₀.2.1.contains p' && !mentions? p' q₀.2.2)

omit M in
theorem mem_zip_left {α β} : ∀ {l : List α} {r : List β} {a b}, (a, b) ∈ l.zip r → a ∈ l
  | [], _, _, _, h => by cases h
  | _ :: _, [], _, _, h => by cases h
  | _ :: l, _ :: r, _, _, h => by
    rw [List.zip_cons_cons] at h
    cases h with
    | head => exact .head _
    | tail _ h => exact .tail _ (mem_zip_left h)

omit M in
theorem mem_zip_right {α β} : ∀ {l : List α} {r : List β} {a b}, (a, b) ∈ l.zip r → b ∈ r
  | [], _, _, _, h => by cases h
  | _ :: _, [], _, _, h => by cases h
  | _ :: l, _ :: r, _, _, h => by
    rw [List.zip_cons_cons] at h
    cases h with
    | head => exact .head _
    | tail _ h => exact .tail _ (mem_zip_right h)

omit M in
/-- Names in the same place of two lists, each without repeats, look up
the same of any list zipped with them. -/
theorem lookup_zip_pair {α} : ∀ {ps₀ ps : List _root_.String} {p p' : _root_.String}, ps₀.Nodup → ps.Nodup →
    (p, p') ∈ ps₀.zip ps → ∀ L : List α, (ps.zip L).lookup p' = (ps₀.zip L).lookup p
  | [], _, _, _, _, _, h, _ => by cases h
  | _ :: _, [], _, _, _, _, h, _ => by cases h
  | q₀ :: ps₀, q :: ps, p, p', h0, h1, h, L => by
    rw [List.zip_cons_cons] at h
    cases L with
    | nil => simp
    | cons l L =>
      simp only [List.zip_cons_cons, List.lookup]
      cases h with
      | head => simp
      | tail _ h =>
        have n0 : (p == q₀) = false := beq_eq_false_iff_ne.2 fun e =>
          (List.nodup_cons.1 h0).1 (e ▸ mem_zip_left h)
        have n1 : (p' == q) = false := beq_eq_false_iff_ne.2 fun e =>
          (List.nodup_cons.1 h1).1 (e ▸ mem_zip_right h)
        rw [n0, n1]
        exact lookup_zip_pair (List.nodup_cons.1 h0).2 (List.nodup_cons.1 h1).2 h L

omit M in
theorem lookup_zip_of_mem {α} : ∀ {ps : List _root_.String} {L : List α} {p : _root_.String} {b : α}, ps.Nodup →
    (p, b) ∈ ps.zip L → (ps.zip L).lookup p = some b
  | [], _, _, _, _, h => by cases h
  | _ :: _, [], _, _, _, h => by cases h
  | q :: ps, l :: L, p, b, h0, h => by
    rw [List.zip_cons_cons] at h
    simp only [List.zip_cons_cons, List.lookup]
    cases h with
    | head => simp
    | tail _ h =>
      have n0 : (p == q) = false := beq_eq_false_iff_ne.2 fun e =>
        (List.nodup_cons.1 h0).1 (e ▸ mem_zip_left h)
      rw [n0]; exact lookup_zip_of_mem (List.nodup_cons.1 h0).2 h

omit M in
theorem lookup_zip_isSome {α} : ∀ {ps : List _root_.String} {L : List α} {p : _root_.String}, p ∈ ps →
    ps.length ≤ L.length → ((ps.zip L).lookup p).isSome
  | [], _, _, h, _ => by cases h
  | _ :: _, [], _, _, h => by simp at h
  | q :: ps, l :: L, p, h, hl => by
    simp only [List.zip_cons_cons, List.lookup]
    by_cases e : p = q
    · simp [e]
    · rw [beq_eq_false_iff_ne.2 e]
      exact lookup_zip_isSome (List.mem_of_ne_of_mem e h) (by simpa using hl)

omit M in
theorem exists_zip_of_mem_left {α β} : ∀ {l : List α} {r : List β} {a}, l.length = r.length → a ∈ l →
    ∃ b, (a, b) ∈ l.zip r
  | [], [], _, _, h => by cases h
  | [], _ :: _, _, h, _ => by cases h
  | _ :: _, [], _, h, _ => by cases h
  | c :: l, b :: r, a, hl, h => by
    rw [List.zip_cons_cons]
    cases h with
    | head => exact ⟨b, .head _⟩
    | tail _ h =>
      obtain ⟨b', h'⟩ := exists_zip_of_mem_left (by simpa using hl) h
      exact ⟨b', .tail _ h'⟩

omit M in
theorem exists_zip_of_mem_right {α β} : ∀ {l : List α} {r : List β} {b}, l.length = r.length → b ∈ r →
    ∃ a, (a, b) ∈ l.zip r
  | [], [], _, _, h => by cases h
  | [], _ :: _, _, h, _ => by cases h
  | _ :: _, [], _, h, _ => by cases h
  | a :: l, c :: r, b, hl, h => by
    rw [List.zip_cons_cons]
    cases h with
    | head => exact ⟨a, .head _⟩
    | tail _ h =>
      obtain ⟨a', h'⟩ := exists_zip_of_mem_right (by simpa using hl) h
      exact ⟨a', .tail _ h'⟩

/-- The arguments `bindParams` binds `n` parameters to, each missing one `default`. -/
def padArgs (n : _root_.Nat) (as : List (Arg U)) : List (Meaning U) :=
  (as ++ List.replicate (n - as.length) (Arg.exp fun _ => M.default : Arg U)).map fun
    | .exp e => .exp e
    | .op f => .op fun bs => f (bs.map (Arg.toExp M))

theorem bindParams_pad (ps : List _root_.String) (as : List (Arg U)) :
    M.bindParams ps as = ps.zip (M.padArgs ps.length as) := rfl

theorem padArgs_length (n : _root_.Nat) (as : List (Arg U)) : n ≤ (M.padArgs n as).length := by
  simp only [padArgs, List.length_map, List.length_append, List.length_replicate]; omega

omit M in
/-- Each name `ps₀`, without repeats, renames to `ps`, the same length
and without repeats: a scope binding `ps` to some values above `ρ`, and
one binding `ps₀` to them. -/
theorem ren_apart {ps₀ ps : List _root_.String} (hl : ps₀.length = ps.length) (h0 : ps₀.Nodup) (h1 : ps.Nodup)
    (L : List (Meaning U)) (hL : ps.length ≤ L.length) (ρ : Scope U) :
    Ren (apartRen ps₀ ps) (ps.zip L ++ ρ) (ps₀.zip L ++ ρ) := by
  have mapsto : ∀ z z', (ps₀.zip ps).lookup z = some z' → (ps.zip L ++ ρ).lookup z' = (ps₀.zip L ++ ρ).lookup z ∧
      ((ps.zip L ++ ρ).lookup z').isSome := fun z z' hz => by
    have hm := mem_of_lookup hz
    have hz' : z' ∈ (ps.zip L).map (·.1) := by
      rw [List.map_fst_zip (by omega)]; exact mem_zip_right hm
    have hz0 : z ∈ (ps₀.zip L).map (·.1) := by
      rw [List.map_fst_zip (by omega)]; exact mem_zip_left hm
    rw [lookup_app_mem hz', lookup_app_mem hz0, lookup_zip_pair h0 h1 hm L]
    refine ⟨rfl, ?_⟩
    rw [← lookup_zip_pair h0 h1 hm L]
    exact lookup_zip_isSome (mem_zip_right hm) hL
  refine ⟨fun z hz hi => ?_, fun z z' hz => ?_⟩
  · unfold apartRen at hz hi
    cases e : (ps₀.zip ps).lookup z with
    | some z' =>
      rw [e] at hz
      by_cases hzz : z' = z
      · subst hzz; exact (mapsto _ _ e).1
      · simp [hzz] at hz
    | none =>
      have hn0 : z ∉ ps₀ := fun hm => by
        obtain ⟨b, hb⟩ := exists_zip_of_mem_left hl hm
        rw [lookup_zip_of_mem h0 hb] at e; cases e
      have hn : z ∉ ps := fun hm => by
        obtain ⟨p, hp⟩ := exists_zip_of_mem_right hl hm
        have hp' := lookup_zip_of_mem h0 hp
        have hpz : p ≠ z := fun e' => hn0 (e' ▸ mem_zip_left hp)
        refine hi p ?_
        simp only [hp']
        simp [Ne.symm hpz]
      rw [lookup_app_not (by rw [List.map_fst_zip (by omega)]; exact hn),
        lookup_app_not (by rw [List.map_fst_zip (by omega)]; exact hn0)]
  · unfold apartRen at hz
    cases e : (ps₀.zip ps).lookup z with
    | none => rw [e] at hz; cases hz
    | some y =>
      rw [e] at hz
      by_cases hy : y = z
      · simp [hy] at hz
      · simp only [hy, ite_false, Option.some.injEq] at hz
        subst hz
        exact mapsto _ _ e

/-- `opOf_ext` of two lists of parameters. -/
theorem opOf_ext₂ {F T : Scope U} {x x' : _root_.String} {ps' ps : List _root_.String} {d d' : Expr}
    (hc : ∀ (G : List (Arg U) → Exp U) as,
      M.den (M.bindParams ps' as ++ (x', .op G) :: F) d' = M.den (M.bindParams ps as ++ (x, .op G) :: T) d) :
    M.opOf F x' ps' d' = M.opOf T x ps d := by
  have e := M.knotFn_congr (mean := M.opMean F x' ps' d') (mean' := M.opMean T x ps d) rfl fun G => by
    simp only [opMean, knotKinds, readOff, readOffAt, List.map_cons, List.map_nil, Meaning.isOp, ite_true,
      List.append_assoc, List.singleton_append]
    exact congrArg (fun f => [Meaning.op f]) (funext fun as => hc _ _)
  unfold opOf; rw [e]

/-- A definition with its parameters named apart means what it does as written. -/
theorem meaningOf_apart {q₀ q : _root_.String × List _root_.String × Expr} (h : apartOk? q₀ q = true)
    (F : Scope U) : M.meaningOf F q.1 q.2.1 q.2.2 = M.meaningOf F q₀.1 q₀.2.1 q₀.2.2 := by
  obtain ⟨x₀, ps₀, d₀⟩ := q₀
  obtain ⟨x, ps, d⟩ := q
  simp only [apartOk?, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨⟨hx, hp⟩, hs⟩ | ⟨⟨⟨⟨⟨hx, hl⟩, h0⟩, h1⟩, hs⟩, hall⟩
  · subst hx hp; rw [Expr.eq_of_same _ hs]
  subst hx
  rw [← Expr.eq_of_same _ hs]
  have pair : ∀ y y', apartRen ps₀ ps y = some y' →
      y ∉ ["@", "$self", "$any", "SelectSeq"] ∧ y' ∉ ["@", "$self", "$any", "SelectSeq"] ∧
      y ∉ d₀.binders ∧ y' ∉ d₀.binders ∧ y' ∉ ps₀ ∧ mentions? y' d₀ = false := fun y y' hy => by
    unfold apartRen at hy
    cases e : (ps₀.zip ps).lookup y with
    | none => rw [e] at hy; cases hy
    | some z =>
      rw [e] at hy
      by_cases hz : z = y
      · simp [hz] at hy
      · simp only [hz, ite_false, Option.some.injEq] at hy
        subst hy
        have := hall _ (mem_of_lookup e)
        simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, Bool.not_eq_true',
          List.contains_eq_any_beq] at this
        rcases this with e' | ⟨⟨⟨⟨⟨a, b⟩, c⟩, d'⟩, f⟩, g⟩
        · exact absurd e'.symm hz
        · refine ⟨?_, ?_, ?_, ?_, ?_, g⟩ <;> intro hm
          · simp_all
          · simp_all
          · exact absurd (List.any_eq_true.2 ⟨_, hm, beq_self_eq_true _⟩) (by simp [c])
          · exact absurd (List.any_eq_true.2 ⟨_, hm, beq_self_eq_true _⟩) (by simp [d'])
          · exact absurd (List.any_eq_true.2 ⟨_, hm, beq_self_eq_true _⟩) (by simp [f])
  have unt : ∀ S : List _root_.String, (∀ y y', apartRen ps₀ ps y = some y' → y ∉ S ∧ y' ∉ S) →
      Untouched (apartRen ps₀ ps) S := fun S hS =>
    ⟨fun y hy => by
      cases e : apartRen ps₀ ps y with
      | none => rfl
      | some y' => exact absurd hy (hS y y' e).1,
     fun y y' e => (hS y y' e).2⟩
  have key : ∀ (L : List (Meaning U)), ps.length ≤ L.length → ∀ ρ : Scope U,
      M.den (ps.zip L ++ ρ) (d₀.rename (renamer (apartRen ps₀ ps))) = M.den (ps₀.zip L ++ ρ) d₀ := fun L hL ρ =>
    den_rename (unt _ fun y y' e => ⟨(pair y y' e).1, (pair y y' e).2.1⟩) d₀ (ren_apart hl h0 h1 L hL ρ)
      (fun _ h => by cases h) (unt _ fun y y' e => ⟨(pair y y' e).2.2.1, (pair y y' e).2.2.2.1⟩)
      fun z hz _ y hy => by
        have := (pair y z hy).2.2.2.2.2
        rw [mentions?_complete hz] at this; cases this
  unfold meaningOf
  have he : ps.isEmpty = ps₀.isEmpty := by
    cases ps <;> cases ps₀ <;> simp_all
  rw [he]
  split
  · rename_i hp
    have hp' : ps = [] := by cases ps <;> simp_all
    have hp0 : ps₀ = [] := by cases ps₀ <;> simp_all
    subst hp' hp0
    exact congrArg Meaning.exp (key [] (Nat.le_refl _) F)
  · refine congrArg Meaning.op (opOf_ext₂ fun G as => ?_)
    rw [bindParams_pad, bindParams_pad, hl]
    exact key _ (hl ▸ padArgs_length _ _) _

/-- Definitions in order, each one of `D₀` or it with its parameters
named apart, mean what `D₀` does. -/
theorem scopeOf_apart : ∀ {D₀ D : List (_root_.String × List _root_.String × Expr)},
    D₀.length = D.length → (D₀.zip D).all (fun p => apartOk? p.1 p.2) = true →
    ∀ ρ : Scope U, M.scopeOf ρ D = M.scopeOf ρ D₀
  | [], [], _, _, _ => rfl
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => by cases h
  | q₀ :: D₀, q :: D, hl, h, ρ => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h
    have hx : q₀.1 = q.1 := by
      have := h.1; simp only [apartOk?, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at this
      rcases this with h | h
      · exact h.1.1
      · exact h.1.1.1.1.1
    obtain ⟨x₀, ps₀, d₀⟩ := q₀
    obtain ⟨x, ps, d⟩ := q
    simp only at hx; subst hx
    rw [scopeOf_cons, scopeOf_cons, meaningOf_apart h.1]
    exact scopeOf_apart (by simpa using hl) h.2 _

omit M in
/-- The definition of `defs` that `q` is named as, else `q`: what
`paramsApart` made `q` of. -/
def unapart (defs : List (_root_.String × List _root_.String × Expr)) (q : _root_.String × List _root_.String × Expr) :
    _root_.String × List _root_.String × Expr :=
  (defs.find? (·.1 == q.1)).getD q

theorem scopeOf_unapart {defs D : List (_root_.String × List _root_.String × Expr)}
    (h : D.all (fun q => apartOk? (unapart defs q) q) = true) (ρ : Scope U) :
    M.scopeOf ρ D = M.scopeOf ρ (D.map (unapart defs)) := by
  refine scopeOf_apart (by simp) ?_ ρ
  rw [List.all_eq_true] at h ⊢
  intro p hp
  obtain ⟨q, hq, rfl⟩ : ∃ q ∈ D, p = (unapart defs q, q) := by
    clear h
    induction D with
    | nil => cases hp
    | cons a D ih =>
      simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact ⟨a, .head _, rfl⟩
      · obtain ⟨q, hq, e⟩ := ih (by simpa using hp); exact ⟨q, .tail _ hq, e⟩
  exact h q hq

end Manyanlib.Ref.Spec.Model
