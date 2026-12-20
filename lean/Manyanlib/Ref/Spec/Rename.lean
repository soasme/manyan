import Manyanlib.Ref.Spec.Module

/-!
# Renaming

Renaming free names to names that mean the same leaves what an
expression means as it is (`den_rename`): what `INSTANCE` substitution
by names comes to.
-/
namespace Manyanlib.Ref

/-- The names `e` binds: by a quantifier or set former, a `LAMBDA`, a
`LET`, and an operator's parameters there. -/
def Expr.binders : Expr → List String
  | .op _ args => args.flatMap fun a => a.binders
  | .bind _ x S body => x :: S.binders ++ body.binders
  | .lambda ps body => ps ++ body.binders
  | .record fs | .recordSet fs => fs.flatMap (·.2.binders)
  | .except f us => f.binders ++ us.flatMap fun u => u.1.flatMap (fun k => k.binders) ++ u.2.binders
  | .letIn x ps d body => x :: ps ++ d.binders ++ body.binders
  | .case arms other => arms.flatMap (fun pa => pa.1.binders ++ pa.2.binders) ++
      (other.attach.map fun ⟨o, _⟩ => o.binders).getD []
  | _ => []
termination_by e => sizeOf e
decreasing_by expr_dec

/-- The renaming of `r`: each name it maps written as its image, alone or applied. -/
def renamer (r : String → Option String) : String → Option (Option (List Expr) → Expr) :=
  fun x => (r x).map fun x' => fun
    | none => .name x'
    | some args => .op x' args

end Manyanlib.Ref

namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref
variable {U : Type _} {M : Model U}

omit M in
theorem lookup_app_mem {α} {l r : List (_root_.String × α)} {y : _root_.String} (h : y ∈ l.map (·.1)) :
    (l ++ r).lookup y = l.lookup y := by
  obtain ⟨a, ha⟩ := lookup_some_of_mem h
  rw [List.lookup_append, ha]; rfl

omit M in
theorem lookup_app_not {α} {l r : List (_root_.String × α)} {y : _root_.String} (h : y ∉ l.map (·.1)) :
    (l ++ r).lookup y = r.lookup y := by
  rw [List.lookup_append, lookup_of_not_mem h]; rfl

/-- Names `r` neither renames nor makes. -/
def Untouched (r : _root_.String → Option _root_.String) (S : List _root_.String) : Prop :=
  (∀ y ∈ S, r y = none) ∧ ∀ x x', r x = some x' → x' ∉ S

theorem Untouched.mono {r : _root_.String → Option _root_.String} {S T : List _root_.String}
    (h : Untouched r S) (hT : ∀ y ∈ T, y ∈ S) : Untouched r T :=
  ⟨fun y hy => h.1 y (hT y hy), fun x x' hr hm => h.2 x x' hr (hT x' hm)⟩

/-- `ρ` the scope of the renamed expression, `ρ'` of the original: a name
`r` does not rename looked up alike; one it renames, its image in `ρ`
as it in `ρ'`, defined there. -/
def Ren (r : _root_.String → Option _root_.String) (ρ ρ' : Scope U) : Prop :=
  (∀ x, r x = none → (∀ y, r y ≠ some x) → ρ.lookup x = ρ'.lookup x) ∧
  ∀ x x', r x = some x' → ρ.lookup x' = ρ'.lookup x ∧ (ρ.lookup x').isSome

/-- Names bound alike, none renamed nor an image. -/
theorem Ren.push {r : _root_.String → Option _root_.String} {ρ ρ' : Scope U} (h : Ren r ρ ρ') (l : Scope U)
    (hl : Untouched r (l.map (·.1))) : Ren r (l ++ ρ) (l ++ ρ') := by
  refine ⟨fun x hx hi => ?_, fun x x' hr => ?_⟩
  · by_cases hm : x ∈ l.map (·.1)
    · rw [lookup_app_mem hm, lookup_app_mem hm]
    · rw [lookup_app_not hm, lookup_app_not hm]; exact h.1 x hx hi
  · have hm : x ∉ l.map (·.1) := fun h' => by rw [hl.1 x h'] at hr; cases hr
    rw [lookup_app_not (hl.2 x x' hr), lookup_app_not hm]
    exact h.2 x x' hr

theorem Ren.cons {r : _root_.String → Option _root_.String} {ρ ρ' : Scope U} (h : Ren r ρ ρ') (y : _root_.String)
    (μ : Meaning U) (hy : r y = none) (hx : ∀ x x', r x = some x' → x' ≠ y) : Ren r ((y, μ) :: ρ) ((y, μ) :: ρ') :=
  h.push [(y, μ)] ⟨by simpa using hy, fun x x' hr => by simpa using hx x x' hr⟩

theorem rename_name {r : _root_.String → Option _root_.String} {B : List _root_.String} (hB : ∀ x ∈ B, r x = none)
    (x : _root_.String) : (Expr.name x).rename (renamer r) B = .name ((r x).getD x) := by
  rw [Expr.rename]
  by_cases hx : x ∈ B
  · simp [hx, hB x hx]
  · cases h : r x <;> simp [hx, renamer, h]

theorem rename_op {r : _root_.String → Option _root_.String} {B : List _root_.String} (hB : ∀ x ∈ B, r x = none)
    (o : _root_.String) (args : List Expr) :
    (Expr.op o args).rename (renamer r) B = .op ((r o).getD o) (args.map (·.rename (renamer r) B)) := by
  rw [Expr.rename]
  by_cases hx : o ∈ B
  · simp [hx, hB o hx]
  · cases h : r o <;> simp [hx, renamer, h]

theorem Ren.lookup {r : _root_.String → Option _root_.String} {ρ ρ' : Scope U} (h : Ren r ρ ρ') {x : _root_.String}
    (hi : r x = none → ∀ y, r y ≠ some x) : ρ.lookup ((r x).getD x) = ρ'.lookup x := by
  cases hr : r x with
  | none => exact h.1 x hr (hi hr)
  | some x' => exact (h.2 x x' hr).1

theorem denArgs_map {ρ ρ' : Scope U} (g : Expr → Expr) : ∀ args : List Expr,
    (∀ a ∈ args, M.den ρ (g a) = M.den ρ' a) →
    (∀ a ∈ args, ∀ x, a = .name x → ∃ x', g a = .name x' ∧ ρ.lookup x' = ρ'.lookup x) →
    (∀ a ∈ args, ∀ ps b, a = .lambda ps b → ∃ b', g a = .lambda ps b' ∧
      ∀ es : List (Exp U), M.den (M.bindParams ps (es.map .exp) ++ ρ) b' = M.den (M.bindParams ps (es.map .exp) ++ ρ') b) →
    (∀ a ∈ args, (∀ x, a ≠ .name x) → (∀ ps b, a ≠ .lambda ps b) → (∀ x, g a ≠ .name x) ∧ ∀ ps b, g a ≠ .lambda ps b) →
    M.denArgs ρ (args.map g) = M.denArgs ρ' args
  | [], _, _, _, _ => by rw [List.map_nil, denArgs, denArgs]
  | a :: args, hd, hn, hl, ho => by
    have ih := denArgs_map g args (fun a h => hd a (.tail _ h)) (fun a h => hn a (.tail _ h))
      (fun a h => hl a (.tail _ h)) (fun a h => ho a (.tail _ h))
    have e1 := hd a (.head _)
    rw [List.map_cons]
    cases a with
    | name x =>
      obtain ⟨x', hx, hlk⟩ := hn _ (.head _) x rfl
      rw [hx] at e1 ⊢
      simp only [denArgs, ih, e1, hlk]
    | lambda ps b =>
      obtain ⟨b', hb, he⟩ := hl _ (.head _) ps b rfl
      rw [hb]
      simp only [denArgs, ih, he]
    | _ =>
      obtain ⟨n1, n2⟩ := ho _ (.head _) (fun _ h => by cases h) (fun _ _ h => by cases h)
      conv => lhs; unfold denArgs
      conv => rhs; unfold denArgs
      split
      · next h => exact absurd h (n2 _ _)
      · next h => exact absurd h (n1 _)
      · rw [ih, e1]

omit M in
theorem keys_zip {α β} {ps : List α} {l : List β} {y : α} (h : y ∈ (ps.zip l).map (·.1)) : y ∈ ps := by
  obtain ⟨⟨a, b⟩, hq, rfl⟩ := List.mem_map.1 h
  exact (List.of_mem_zip hq).1

theorem rename_eq_name {r : _root_.String → Option _root_.String} {B : List _root_.String} (hB : ∀ x ∈ B, r x = none)
    {e : Expr} {w : _root_.String} (h : e.rename (renamer r) B = .name w) : ∃ z, e = .name z ∧ w = (r z).getD z := by
  cases e with
  | name z => rw [rename_name hB] at h; cases h; exact ⟨z, rfl, rfl⟩
  | op o args => rw [rename_op hB] at h; cases h
  | _ => rw [Expr.rename] at h <;> simp_all

theorem rename_shape {r : _root_.String → Option _root_.String} {B : List _root_.String} (hB : ∀ x ∈ B, r x = none)
    (a : Expr) (hx : ∀ x, a ≠ .name x) (hl : ∀ ps b, a ≠ .lambda ps b) :
    (∀ x, a.rename (renamer r) B ≠ .name x) ∧ ∀ ps b, a.rename (renamer r) B ≠ .lambda ps b := by
  cases a with
  | name x => exact absurd rfl (hx x)
  | lambda ps b => exact absurd rfl (hl ps b)
  | op o as => rw [rename_op hB]; exact ⟨fun _ h => (by cases h), fun _ _ h => (by cases h)⟩
  | _ => rw [Expr.rename] <;> simp_all

/-- Renaming names to names, none `e` binds and none `den` binds itself,
each image defined and meaning what the name it renames does: `e`
renamed means what `e` does. -/
theorem den_rename {r : _root_.String → Option _root_.String} (hc : Untouched r ["@", "$self", "$any", "SelectSeq"]) :
    ∀ (e : Expr) {ρ ρ' : Scope U} {B : List _root_.String}, Ren r ρ ρ' → (∀ x ∈ B, r x = none) →
      Untouched r e.binders → (∀ x, Mentions x e → r x = none → ∀ y, r y ≠ some x) →
      M.den ρ (e.rename (renamer r) B) = M.den ρ' e
  | .bool _, _, _, _, _, _, _, _ | .int _, _, _, _, _, _, _, _ | .str _, _, _, _, _, _, _, _ => by rw [Expr.rename] <;> first | rfl | simp
  | .lambda .., _, _, _, _, _, _, _ => by rw [Expr.rename, den, den]
  | .name x, ρ, ρ', B, h, hB, _, hI => by
    rw [rename_name hB, den, den, h.lookup (hI x .name)]
    cases hr : r x with
    | none => rfl
    | some x' =>
      have hs := (h.2 x x' hr).2
      rw [← (h.2 x x' hr).1]
      simp only [Option.getD_some]
      cases hl : ρ.lookup x' with
      | none => rw [hl] at hs; cases hs
      | some μ => cases μ <;> rfl
  | .op o args, ρ, ρ', B, h, hB, hU, hI => by
    have hU' : ∀ a ∈ args, Untouched r a.binders := fun a ha =>
      hU.mono fun y hy => by rw [Expr.binders]; exact List.mem_flatMap.2 ⟨a, ha, hy⟩
    have IH : ∀ a ∈ args, M.den ρ (a.rename (renamer r) B) = M.den ρ' a := fun a ha =>
      have := List.sizeOf_lt_of_mem ha
      den_rename hc a h hB (hU' a ha) fun x hx => hI x (.arg ha hx)
    rw [rename_op hB, den, den, h.lookup (hI o .op)]
    cases hl : ρ'.lookup o with
    | none =>
      have ho : (r o).getD o = o := by
        cases hr : r o with
        | none => rfl
        | some o' => have := h.2 o o' hr; rw [this.1, hl] at this; simp at this
      simp only [ho, denList_eq, List.map_map]
      congr 1
      exact List.map_congr_left fun a ha => IH a ha
    | some μ =>
      cases μ with
      | exp e => simp only [List.isEmpty_map]
      | op f =>
        dsimp only
        rw [denArgs_map _ args IH (fun a ha x hx => ⟨_, by rw [hx, rename_name hB], h.lookup (hI x (.arg ha (hx ▸ .name)))⟩)
          (fun a ha ps b hx => by
            subst hx
            refine ⟨b.rename (renamer r) (ps ++ B), by rw [Expr.rename], fun es => ?_⟩
            have : sizeOf b < sizeOf (Expr.lambda ps b) := by simp; omega
            have := List.sizeOf_lt_of_mem ha
            have hUl := hU' _ ha
            rw [Expr.binders] at hUl
            refine den_rename hc b (h.push _ (hUl.mono fun y hy => ?_)) (fun x hx => ?_) (hUl.mono fun y hy => ?_)
              fun x hx => hI x (.arg ha (.lamBody hx))
            · exact List.mem_append_left _ (keys_zip hy)
            · rcases List.mem_append.1 hx with hx | hx
              · exact hUl.1 x (List.mem_append_left _ hx)
              · exact hB x hx
            · exact List.mem_append_right _ hy)
          fun a _ => rename_shape hB a]
  | .bind b y s body, ρ, ρ', B, h, hB, hU, hI => by
    have hb : (Expr.bind b y s body).binders = y :: s.binders ++ body.binders := by rw [Expr.binders]
    rw [hb] at hU
    have hy : r y = none := hU.1 y (.head _)
    have hy' : ∀ x x', r x = some x' → x' ≠ y := fun x x' hr he => hU.2 x x' hr (he ▸ .head _)
    have hS := den_rename hc s h hB (hU.mono fun z hz => by simp [hz]) fun x hx => hI x (.bindSet hx)
    have hB' : ∀ x ∈ y :: B, r x = none := fun x hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hy
      · exact hB x hx
    have hUb : Untouched r body.binders := hU.mono fun z hz => by simp [hz]
    have hIb : ∀ x, Mentions x body → r x = none → ∀ z, r z ≠ some x := fun x hx hn z hz => by
      by_cases hxy : x = y
      · exact hy' z x hz hxy
      · exact hI x (.bindBody hxy hx) hn z hz
    have hBd : ∀ u : U, M.den ((y, .exp fun _ => u) :: ρ) (body.rename (renamer r) (y :: B)) =
        M.den ((y, .exp fun _ => u) :: ρ') body := fun u =>
      den_rename hc body (h.cons y _ hy hy') hB' hUb hIb
    have hself : r "$self" = none := hc.1 _ (by simp)
    have hself' : ∀ x x', r x = some x' → x' ≠ "$self" := fun x x' hr he => hc.2 x x' hr (by simp [he])
    have hR : ∀ F u : U, M.den ((y, .exp fun _ => u) :: ("$self", .exp fun _ => F) :: ρ) (body.rename (renamer r) (y :: B)) =
        M.den ((y, .exp fun _ => u) :: ("$self", .exp fun _ => F) :: ρ') body := fun F u =>
      den_rename hc body ((h.cons "$self" _ hself hself').cons y _ hy hy') hB' hUb hIb
    have hsel : ρ.lookup "SelectSeq" = ρ'.lookup "SelectSeq" := h.1 _ (hc.1 _ (by simp)) fun z hz => hc.2 z _ hz (by simp)
    rw [Expr.rename]
    cases b
    case select => rw [den, den]; simp only [hS, hBd, hsel]
    all_goals
      by_cases hs : s = .name "$any"
      · subst hs
        have hS0 : M.den ρ (.name "$any") = M.den ρ' (.name "$any") := by
          rw [← hS, rename_name hB, hc.1 _ (by simp)]; rfl
        rw [rename_name hB, hc.1 _ (by simp)]
        simp only [Option.getD_none]
        conv => lhs; rw [den]
        conv => rhs; rw [den]
        simp only [hBd, hR, hS0]
      · have hs' : s.rename (renamer r) B ≠ .name "$any" := fun he => by
          obtain ⟨z, rfl, hz⟩ := rename_eq_name hB he
          cases hr : r z with
          | none => rw [hr] at hz; exact hs (by rw [hz]; rfl)
          | some z' =>
            rw [hr, Option.getD_some] at hz
            exact hc.2 z z' hr (by rw [← hz]; simp)
        rw [den, den] <;> first | exact hs | exact hs' | simp only [hS, hBd, hR]
  | .record fs, ρ, ρ', B, h, hB, hU, hI => by
    have hF : (fs.map fun ke => (ke.1, ke.2.rename (renamer r) B)).map (M.den ρ ·.2) = fs.map (M.den ρ' ·.2) := by
      rw [List.map_map]
      exact List.map_congr_left fun (fe : _root_.String × Expr) hfe =>
        have : sizeOf fe.2 < sizeOf fe := by cases fe; simp; omega
        have := List.sizeOf_lt_of_mem hfe
        den_rename hc fe.2 h hB (hU.mono fun z hz => by rw [Expr.binders]; exact List.mem_flatMap.2 ⟨fe, hfe, hz⟩)
          fun x hx => hI x (.field hfe hx)
    rw [Expr.rename, den, den, denFields_eq, denFields_eq, hF, List.map_map]
    rfl
  | .recordSet fs, ρ, ρ', B, h, hB, hU, hI => by
    have hF : (fs.map fun ke => (ke.1, ke.2.rename (renamer r) B)).map (M.den ρ ·.2) = fs.map (M.den ρ' ·.2) := by
      rw [List.map_map]
      exact List.map_congr_left fun (fe : _root_.String × Expr) hfe =>
        have : sizeOf fe.2 < sizeOf fe := by cases fe; simp; omega
        have := List.sizeOf_lt_of_mem hfe
        den_rename hc fe.2 h hB (hU.mono fun z hz => by rw [Expr.binders]; exact List.mem_flatMap.2 ⟨fe, hfe, hz⟩)
          fun x hx => hI x (.fieldSet hfe hx)
    rw [Expr.rename, den, den, denFields_eq, denFields_eq, hF, List.map_map]
    rfl
  | .except f us, ρ, ρ', B, h, hB, hU, hI => by
    have hb : (Expr.except f us).binders = f.binders ++ us.flatMap fun u => u.1.flatMap (fun k => k.binders) ++ u.2.binders := by
      rw [Expr.binders]
    rw [hb] at hU
    have hf := den_rename hc f h hB (hU.mono fun z hz => List.mem_append_left _ hz) fun x hx => hI x (.exceptFcn hx)
    have hat : r "@" = none := hc.1 _ (by simp)
    have hat' : ∀ x x', r x = some x' → x' ≠ "@" := fun x x' hr he => hc.2 x x' hr (by simp [he])
    have hUs : ((us.map fun u => (u.1.map (·.rename (renamer r) B), u.2.rename (renamer r) B)).map fun q =>
        (q.1.map (M.den ρ), fun old => M.den (("@", .exp fun _ => old) :: ρ) q.2)) =
        us.map fun q => (q.1.map (M.den ρ'), fun old => M.den (("@", .exp fun _ => old) :: ρ') q.2) := by
      rw [List.map_map]
      refine List.map_congr_left fun q hq => ?_
      have h1 : sizeOf q.1 < sizeOf q := by cases q; simp; omega
      have h2 : sizeOf q.2 < sizeOf q := by cases q; simp; omega
      have h3 := List.sizeOf_lt_of_mem hq
      have hq' : ∀ z ∈ q.1.flatMap (fun k => k.binders) ++ q.2.binders, z ∈ f.binders ++
          us.flatMap fun u => u.1.flatMap (fun k => k.binders) ++ u.2.binders :=
        fun z hz => List.mem_append_right _ (List.mem_flatMap.2 ⟨q, hq, hz⟩)
      have hK : ∀ k ∈ q.1, M.den ρ (k.rename (renamer r) B) = M.den ρ' k := fun k hk =>
        have h4 := List.sizeOf_lt_of_mem hk
        den_rename hc k h hB (hU.mono fun z hz =>
          hq' z (List.mem_append_left _ (List.mem_flatMap.2 ⟨k, hk, hz⟩))) fun x hx => hI x (.exceptKey hq hk hx)
      simp only [Function.comp, List.map_map]
      congr 1
      · exact List.map_congr_left hK
      · funext old
        exact den_rename hc q.2 (h.cons "@" _ hat hat') hB (hU.mono fun z hz => hq' z (List.mem_append_right _ hz))
          fun x hx => hI x (.exceptVal hq hx)
    rw [Expr.rename, den, den, denUpdates_eq, denUpdates_eq, hUs, hf]
  | .letIn x ps d body, ρ, ρ', B, h, hB, hU, hI => by
    have hb : (Expr.letIn x ps d body).binders = x :: ps ++ d.binders ++ body.binders := by rw [Expr.binders]
    rw [hb] at hU
    have hx : r x = none := hU.1 x (.head _)
    have hx' : ∀ y y', r y = some y' → y' ≠ x := fun y y' hr he => hU.2 y y' hr (he ▸ .head _)
    have hBp : ∀ y ∈ ps ++ B, r y = none := fun y hy => by
      rcases List.mem_append.1 hy with hy | hy
      · exact hU.1 y (by simp [hy])
      · exact hB y hy
    have hBx : ∀ y ∈ x :: B, r y = none := fun y hy => by
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hx
      · exact hB y hy
    have hUd : Untouched r d.binders := hU.mono fun z hz => by simp [hz]
    have hUb : Untouched r body.binders := hU.mono fun z hz => by simp [hz]
    have hUp : Untouched r ps := hU.mono fun z hz => by simp [hz]
    have hId : ∀ z, Mentions z d → r z = none → ∀ w, r w ≠ some z := fun z hz => hI z (.letDef hz)
    have hIb : ∀ z, Mentions z body → r z = none → ∀ w, r w ≠ some z := fun z hz hn w hw => by
      by_cases hzx : z = x
      · exact hx' w z hw hzx
      · exact hI z (.letBody hzx hz) hn w hw
    have hdA : ∀ as, M.den (M.bindParams ps as ++ ρ) (d.rename (renamer r) (ps ++ B)) =
        M.den (M.bindParams ps as ++ ρ') d := fun as =>
      den_rename hc d (h.push _ (hUp.mono fun y hy => keys_zip hy)) hBp hUd hId
    rw [Expr.rename, den, den]
    by_cases hp : ps.isEmpty
    · simp only [hp, if_true]
      rw [den_rename hc d h hBp hUd hId]
      exact den_rename hc body (h.cons x _ hx hx') hBx hUb hIb
    · simp only [hp, Bool.false_eq_true, if_false]
      rw [show (fun as => M.den (M.bindParams ps as ++ ρ) (d.rename (renamer r) (ps ++ B))) =
        fun as => M.den (M.bindParams ps as ++ ρ') d from funext hdA]
      exact den_rename hc body (h.cons x _ hx hx') hBx hUb hIb
  | .case arms o, ρ, ρ', B, h, hB, hU, hI => by
    have hb : (Expr.case arms o).binders = arms.flatMap (fun pa => pa.1.binders ++ pa.2.binders) ++
        (o.attach.map fun ⟨e, _⟩ => e.binders).getD [] := by rw [Expr.binders]
    rw [hb] at hU
    have hA : (arms.map fun pe => (pe.1.rename (renamer r) B, pe.2.rename (renamer r) B)).map
        (fun a => (M.den ρ a.1, M.den ρ a.2)) = arms.map fun a => (M.den ρ' a.1, M.den ρ' a.2) := by
      rw [List.map_map]
      refine List.map_congr_left fun q hq => ?_
      have h1 : sizeOf q.1 < sizeOf q := by cases q; simp; omega
      have h2 : sizeOf q.2 < sizeOf q := by cases q; simp; omega
      have h3 := List.sizeOf_lt_of_mem hq
      have hq' : ∀ z ∈ q.1.binders ++ q.2.binders, z ∈ arms.flatMap (fun pa => pa.1.binders ++ pa.2.binders) ++
          (o.attach.map fun ⟨e, _⟩ => e.binders).getD [] :=
        fun z hz => List.mem_append_left _ (List.mem_flatMap.2 ⟨q, hq, hz⟩)
      simp only [Function.comp]
      rw [den_rename hc q.1 h hB (hU.mono fun z hz => hq' z (List.mem_append_left _ hz)) (fun z hz => hI z (.guard hq hz)),
        den_rename hc q.2 h hB (hU.mono fun z hz => hq' z (List.mem_append_right _ hz)) (fun z hz => hI z (.arm hq hz))]
    cases ho0 : o with
    | none =>
      rw [Expr.rename]
      simp only [Option.attach_none, Option.map_none]
      rw [den, den, denArms_eq, denArms_eq, hA]
    | some o =>
      rw [Expr.rename]
      simp only [Option.attach_some, Option.map_some]
      have ho := den_rename hc o h hB (hU.mono fun z hz => List.mem_append_right _ (by subst ho0; simpa using hz))
        fun z hz => hI z (by subst ho0; exact .other hz)
      rw [den, den, denArms_eq, denArms_eq, hA, ho]
termination_by e => sizeOf e
decreasing_by all_goals (subst_vars; simp_wf; omega)

end Manyanlib.Ref.Spec.Model

namespace Manyanlib.Ref

/-- What renaming `f` writes for `x`, alone (`none`) or applied: `x` as
it is where `f` leaves it. -/
def renameAct (f : String → Option (Option (List Expr) → Expr)) (x : String) : Option (List Expr) → Expr :=
  fun a => match f x, a with
    | some h, a => h a
    | none, none => .name x
    | none, some args => .op x args

theorem renameAct_of_eq {f g : String → Option (Option (List Expr) → Expr)} {x : String} (h : f x = g x) :
    renameAct f x = renameAct g x := by
  funext a; simp only [renameAct, h]

/-- Renamings that write alike what `e` uses, alone and applied, rename it alike. -/
theorem rename_congr {f g : String → Option (Option (List Expr) → Expr)} :
    ∀ (e : Expr) (B : List String),
      (∀ x, x ∉ B → Spec.Model.Mentions x e → ∀ a, renameAct f x a = renameAct g x a) →
      e.rename f B = e.rename g B
  | .bool _, _, _ | .int _, _, _ | .str _, _, _ => by rw [Expr.rename, Expr.rename] <;> simp
  | .name x, B, h => by
    rw [Expr.rename, Expr.rename]
    by_cases hb : x ∈ B
    · simp [hb]
    · have := h x hb .name none
      simp only [renameAct] at this
      simp only [hb, List.contains_iff_mem, decide_false, Bool.false_eq_true, if_false]
      cases hf : f x <;> cases hg : g x <;> simp_all
  | .op o args, B, h => by
    have hA : args.map (·.rename f B) = args.map (·.rename g B) := List.map_congr_left fun a ha =>
      have := List.sizeOf_lt_of_mem ha
      rename_congr a B fun x hx hm => h x hx (.arg ha hm)
    rw [Expr.rename, Expr.rename]
    simp only [hA]
    by_cases hb : o ∈ B
    · simp [hb]
    · have := h o hb .op (some (args.map (·.rename g B)))
      simp only [renameAct] at this
      simp only [hb, List.contains_iff_mem, decide_false, Bool.false_eq_true, if_false]
      cases hf : f o <;> cases hg : g o <;> simp_all
  | .bind b y s body, B, h => by
    rw [Expr.rename, Expr.rename, rename_congr s B fun x hx hm => h x hx (.bindSet hm),
      rename_congr body (y :: B) fun x hx hm => h x (fun h' => hx (.tail _ h')) (.bindBody (fun e => hx (e ▸ .head _)) hm)]
  | .lambda ps body, B, h => by
    rw [Expr.rename, Expr.rename, rename_congr body (ps ++ B) fun x hx hm =>
      h x (fun h' => hx (List.mem_append_right _ h')) (.lamBody hm)]
  | .record fs, B, h => by
    rw [Expr.rename, Expr.rename]
    congr 1
    refine List.map_congr_left fun fe hfe => ?_
    have : sizeOf fe.2 < sizeOf fe := by cases fe; simp; omega
    have := List.sizeOf_lt_of_mem hfe
    rw [rename_congr fe.2 B fun x hx hm => h x hx (.field hfe hm)]
  | .recordSet fs, B, h => by
    rw [Expr.rename, Expr.rename]
    congr 1
    refine List.map_congr_left fun fe hfe => ?_
    have : sizeOf fe.2 < sizeOf fe := by cases fe; simp; omega
    have := List.sizeOf_lt_of_mem hfe
    rw [rename_congr fe.2 B fun x hx hm => h x hx (.fieldSet hfe hm)]
  | .except f0 us, B, h => by
    rw [Expr.rename, Expr.rename, rename_congr f0 B fun x hx hm => h x hx (.exceptFcn hm)]
    congr 1
    refine List.map_congr_left fun q hq => ?_
    have h1 : sizeOf q.1 < sizeOf q := by cases q; simp; omega
    have h2 : sizeOf q.2 < sizeOf q := by cases q; simp; omega
    have h3 := List.sizeOf_lt_of_mem hq
    have hK : q.1.map (·.rename f B) = q.1.map (·.rename g B) := List.map_congr_left fun k hk =>
      have := List.sizeOf_lt_of_mem hk
      rename_congr k B fun x hx hm => h x hx (.exceptKey hq hk hm)
    rw [hK, rename_congr q.2 B fun x hx hm => h x hx (.exceptVal hq hm)]
  | .letIn y ps d body, B, h => by
    rw [Expr.rename, Expr.rename, rename_congr d (ps ++ B) fun x hx hm =>
        h x (fun h' => hx (List.mem_append_right _ h')) (.letDef hm),
      rename_congr body (y :: B) fun x hx hm => h x (fun h' => hx (.tail _ h')) (.letBody (fun e => hx (e ▸ .head _)) hm)]
  | .case arms o, B, h => by
    have hA : (arms.map fun pe => (pe.1.rename f B, pe.2.rename f B)) = arms.map fun pe => (pe.1.rename g B, pe.2.rename g B) :=
      List.map_congr_left fun q hq => by
        have h1 : sizeOf q.1 < sizeOf q := by cases q; simp; omega
        have h2 : sizeOf q.2 < sizeOf q := by cases q; simp; omega
        have h3 := List.sizeOf_lt_of_mem hq
        rw [rename_congr q.1 B fun x hx hm => h x hx (.guard hq hm), rename_congr q.2 B fun x hx hm => h x hx (.arm hq hm)]
    cases ho : o with
    | none => rw [Expr.rename, Expr.rename, hA]; simp
    | some o' =>
      rw [Expr.rename, Expr.rename, hA]
      simp only [Option.attach_some, Option.map_some]
      rw [rename_congr o' B fun x hx hm => h x hx (by subst ho; exact .other hm)]
termination_by e => sizeOf e
decreasing_by all_goals (subst_vars; simp_wf; omega)

end Manyanlib.Ref
