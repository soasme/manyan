import Ref.Spec.Correct
import Ref.Check

/-!
# A module's definitions

`den` reads of its scope only the names an expression mentions
(`den_agree`). So a module's definitions, each mentioning only those
made before it, mean in `sem`'s scope what they mean where they are made
(`defsRep_scopeOf`), and what ref gives an expression of the fragment in
the module every model gives it, as `sem` means it (`module_sound`), in
the world ref makes of the module and a model's constants and
substitutions (`mkWorld_substs`).
-/
namespace Ref.Spec.Model
open Ref

variable {U : Type _} {M : Model U} {θ : Kinds}

/-- `den` reads of its scope only the names `e` mentions. -/
theorem den_agree : ∀ (e : Expr) {ρ ρ' : Scope U}, Agree ρ ρ' e → M.den ρ e = M.den ρ' e
  | .bool _, _, _, _ | .int _, _, _, _ | .str _, _, _, _ => rfl
  | .lambda .., _, _, _ => by rw [den, den]
  | .name x, _, _, a => by rw [den, den, a _ .name]
  | .op o args, _, _, a =>
    den_op_congr_lam (a o .op) (fun g hg => a g (.arg hg .name))
      (fun e he => have := List.sizeOf_lt_of_mem he; den_agree e fun x hx => a x (.arg he hx))
      fun ps b hm _ =>
        have : sizeOf b < sizeOf (Expr.lambda ps b) := by simp; omega
        have := List.sizeOf_lt_of_mem hm
        den_agree b ((show Agree _ _ b from fun x hx => a x (.arg hm (.lamBody hx))).append _)
  | .bind b y s body, ρ, ρ', a => by
    have hS := den_agree s fun x hx => a x (.bindSet hx)
    have hB : ∀ (u : U), M.den ((y, .exp fun _ => u) :: ρ) body = M.den ((y, .exp fun _ => u) :: ρ') body :=
      fun u => den_agree body (Agree.unders [(y, _)] fun x hx hn => a x (.bindBody (by simpa using hn) hx))
    have hR : ∀ (F u : U), M.den ((y, .exp fun _ => u) :: ("$self", .exp fun _ => F) :: ρ) body =
        M.den ((y, .exp fun _ => u) :: ("$self", .exp fun _ => F) :: ρ') body := fun F u =>
      den_agree body (Agree.unders [(y, _), ("$self", _)] fun x hx hn => a x (.bindBody (by simp at hn; exact hn.1) hx))
    cases b
    case select => rw [den, den]; simp only [hS, hB, a _ (.select rfl)]
    all_goals
      by_cases hs : s = .name "$any"
      · subst hs
        conv => lhs; rw [den]
        conv => rhs; rw [den]
        simp only [hB, hS, hR]
      · rw [den, den] <;> first | exact hs | simp only [hS, hB, hR]
  | .record fs, ρ, ρ', a => by
    have hF : fs.map (M.den ρ ·.2) = fs.map (M.den ρ' ·.2) := List.map_congr_left fun (fe : _root_.String × Expr) hfe =>
      have : sizeOf fe.2 < sizeOf fe := by cases fe; simp; omega
      have := List.sizeOf_lt_of_mem hfe
      den_agree fe.2 fun x hx => a x (.field hfe hx)
    rw [den, den, denFields_eq, denFields_eq, hF]
  | .recordSet fs, ρ, ρ', a => by
    have hF : fs.map (M.den ρ ·.2) = fs.map (M.den ρ' ·.2) := List.map_congr_left fun (fe : _root_.String × Expr) hfe =>
      have : sizeOf fe.2 < sizeOf fe := by cases fe; simp; omega
      have := List.sizeOf_lt_of_mem hfe
      den_agree fe.2 fun x hx => a x (.fieldSet hfe hx)
    rw [den, den, denFields_eq, denFields_eq, hF]
  | .except f us, _, _, a => by
    rw [den, den, denUpdates_eq, denUpdates_eq, den_agree f fun x hx => a x (.exceptFcn hx)]
    congr 1; funext m; congr 1
    refine List.map_congr_left fun q hq => ?_
    have h1 : sizeOf q.1 < sizeOf q := by cases q; simp; omega
    have h2 : sizeOf q.2 < sizeOf q := by cases q; simp; omega
    have h3 := List.sizeOf_lt_of_mem hq
    rw [List.map_congr_left fun k hk => have h4 := List.sizeOf_lt_of_mem hk
      den_agree k fun x hx => a x (.exceptKey hq hk hx)]
    congr 1; funext old
    rw [den_agree q.2 ((show Agree _ _ q.2 from fun x hx => a x (.exceptVal hq hx)).cons _ _)]
  | .letIn y ps d body, ρ, ρ', a => by
    have hB : ∀ m : Meaning U, M.den ((y, m) :: ρ) body = M.den ((y, m) :: ρ') body := fun m =>
      den_agree body (Agree.unders [(y, _)] fun x hx hn => a x (.letBody (by simpa using hn) hx))
    have hD : ∀ l : Scope U, M.den (l ++ ρ) d = M.den (l ++ ρ') d := fun l =>
      den_agree d ((show Agree _ _ d from fun x hx => a x (.letDef hx)).append l)
    have hD0 := hD []
    simp only [List.nil_append] at hD0
    rw [den, den]; simp only [hB, hD, hD0]
  | .case arms other, ρ, ρ', a => by
    have hA := List.map_congr_left (l := arms) (f := fun q => (M.den ρ q.1, M.den ρ q.2))
      (g := fun q => (M.den ρ' q.1, M.den ρ' q.2)) fun q hq => by
        have h1 : sizeOf q.1 < sizeOf q := by cases q; simp; omega
        have h2 : sizeOf q.2 < sizeOf q := by cases q; simp; omega
        have := List.sizeOf_lt_of_mem hq
        rw [den_agree q.1 fun x hx => a x (.guard hq hx), den_agree q.2 fun x hx => a x (.arm hq hx)]
    cases other with
    | none => rw [den, den, denArms_eq, denArms_eq, hA]
    | some o => rw [den, den, denArms_eq, denArms_eq, hA, den_agree o fun x hx => a x (.other hx)]
termination_by e => sizeOf e
decreasing_by all_goals first | (simp_wf; omega) | (decreasing_tactic <;> omega)

/-- A definition's meaning in scope `ρ`. -/
noncomputable def meaningOf (M : Model U) (ρ : Scope U) (x : _root_.String) (ps : List _root_.String) (d : Expr) :
    Meaning U :=
  if ps.isEmpty then .exp (M.den ρ d) else .op (M.opOf ρ x ps d)

theorem scopeOf_cons (ρ : Scope U) (x : _root_.String) (ps : List _root_.String) (d : Expr)
    (defs : List (_root_.String × List _root_.String × Expr)) :
    M.scopeOf ρ ((x, ps, d) :: defs) = M.scopeOf ((x, M.meaningOf ρ x ps d) :: ρ) defs := rfl

theorem scopeOf_append (ρ : Scope U) (pre post : List (_root_.String × List _root_.String × Expr)) :
    M.scopeOf ρ (pre ++ post) = M.scopeOf (M.scopeOf ρ pre) post := by
  unfold scopeOf; rw [List.foldl_append]

/-- A name no definition makes is looked up beneath them. -/
theorem scopeOf_lookup {y : _root_.String} : ∀ {ρ : Scope U} {defs : List (_root_.String × List _root_.String × Expr)},
    y ∉ defs.map (·.1) → (M.scopeOf ρ defs).lookup y = ρ.lookup y
  | _, [], _ => rfl
  | ρ, (x, ps, d) :: defs, hy => by
    rw [scopeOf_cons, scopeOf_lookup fun h => hy (.tail _ h)]
    have : (y == x) = false := by
      rw [beq_eq_false_iff_ne]; rintro rfl; exact hy (.head _)
    simp only [List.lookup, this]

omit M in
/-- A module's definitions as ref has them (`mkWorld`, of no model's
values): each closed but for the module's. -/
def defsEnv (defs : List (_root_.String × List _root_.String × Expr)) : Env :=
  defs.map fun (x, ps, e) => (x, if ps.isEmpty then .expr e [] else .op ps e [])

omit M in
omit M in
/-- Its operators, and the definitions `S` names, of set expressions. -/
def opsOf (defs : List (_root_.String × List _root_.String × Expr)) (S : List _root_.String) : List _root_.String :=
  (defs.filter fun q => !q.2.1.isEmpty || S.contains q.1).map (·.1)

omit M in
theorem defsEnv_none {y : _root_.String} : ∀ {defs : List (_root_.String × List _root_.String × Expr)},
    y ∉ defs.map (·.1) → (defsEnv defs).lookup y = none
  | [], _ => rfl
  | (x, ps, d) :: defs, hy => by
    have : (y == x) = false := by
      rw [beq_eq_false_iff_ne]; rintro rfl; exact hy (.head _)
    simp only [defsEnv, List.map_cons, List.lookup, this]
    exact defsEnv_none fun h => hy (.tail _ h)

omit M in
theorem defsEnv_some {x : _root_.String} {ps : List _root_.String} {d : Expr} :
    ∀ {defs : List (_root_.String × List _root_.String × Expr)}, (defs.map (·.1)).Nodup → (x, ps, d) ∈ defs →
    (defsEnv defs).lookup x = some (if ps.isEmpty then .expr d [] else .op ps d [])
  | (y, qs, e) :: defs, hn, hq => by
    rcases List.mem_cons.1 hq with he | ht
    · cases he; simp [defsEnv]
    · have hy : (x == y) = false := by
        rw [beq_eq_false_iff_ne]; intro e
        exact (List.nodup_cons.1 hn).1 (e ▸ List.mem_map_of_mem (f := fun q => q.1) ht)
      simp only [defsEnv, List.map_cons, List.lookup, hy]
      exact defsEnv_some (List.nodup_cons.1 hn).2 ht

omit M in
/-- A module's definitions in the order `order` names them. -/
def reorder (defs : List (_root_.String × List _root_.String × Expr)) (order : List _root_.String) :
    List (_root_.String × List _root_.String × Expr) :=
  order.filterMap fun x => defs.find? (·.1 == x)

omit M in
theorem defsEnv_lookup (x : _root_.String) : ∀ defs : List (_root_.String × List _root_.String × Expr),
    (defsEnv defs).lookup x = (defs.find? (·.1 == x)).map fun q => if q.2.1.isEmpty then .expr q.2.2 [] else .op q.2.1 q.2.2 []
  | [] => rfl
  | (y, ps, d) :: defs => by
    simp only [defsEnv, List.map_cons, List.lookup, List.find?_cons]
    by_cases e : x = y
    · subst e; simp
    · have h1 : (x == y) = false := by simpa using e
      have h2 : (y == x) = false := by simpa using Ne.symm e
      simp only [h1, h2]
      exact defsEnv_lookup x defs

omit M in
theorem reorder_find (defs : List (_root_.String × List _root_.String × Expr)) (x : _root_.String) :
    ∀ order : List _root_.String,
    (reorder defs order).find? (·.1 == x) = if x ∈ order then defs.find? (·.1 == x) else none
  | [] => by simp [reorder]
  | y :: order => by
    have ih := reorder_find defs x order
    simp only [reorder, List.filterMap_cons] at ih ⊢
    cases hy : defs.find? (·.1 == y) with
    | none =>
      simp only
      rw [ih]
      by_cases e : x = y
      · subst e; simp [hy]
      · simp [e]
    | some q =>
      have hq : q.1 = y := by simpa using List.find?_some hy
      simp only [List.find?_cons]
      by_cases e : x = y
      · subst e; simp [hq, hy]
      · have : (q.1 == x) = false := by simpa [hq] using Ne.symm e
        simp only [this]
        rw [ih]; simp [e]

omit M in
/-- Of a definition's name the order names, it gives the definition ref looks up. -/
theorem reorder_lookup {defs : List (_root_.String × List _root_.String × Expr)} {order : List _root_.String}
    {x : _root_.String} (h : ∀ q ∈ defs, q.1 = x → x ∈ order) :
    (defsEnv (reorder defs order)).lookup x = (defsEnv defs).lookup x := by
  rw [defsEnv_lookup, defsEnv_lookup, reorder_find]
  split
  · rfl
  · rename_i hx
    cases e : defs.find? (·.1 == x) with
    | none => rfl
    | some q =>
      have := List.find?_some e
      simp only [beq_iff_eq] at this
      exact absurd (h q (List.mem_of_find?_eq_some e) this) hx

omit M in
theorem lookup_map_snd {α β} (g : α → β) (x : _root_.String) : ∀ l : List (_root_.String × α),
    (l.map fun p => (p.1, g p.2)).lookup x = (l.lookup x).map g
  | [] => rfl
  | (y, a) :: l => by
    simp only [List.map_cons, List.lookup]
    split <;> first | rfl | exact lookup_map_snd g x l

omit M in
theorem lookup_of_not_mem {α} {x : _root_.String} : ∀ {l : List (_root_.String × α)}, x ∉ l.map (·.1) → l.lookup x = none
  | [], _ => rfl
  | (y, a) :: l, h => by
    have : (x == y) = false := by
      rw [beq_eq_false_iff_ne]; rintro rfl; exact h (.head _)
    simp only [List.lookup, this]; exact lookup_of_not_mem fun h' => h (.tail _ h')

omit M in
theorem lookup_some_of_mem {α} {x : _root_.String} : ∀ {l : List (_root_.String × α)}, x ∈ l.map (·.1) → ∃ a, l.lookup x = some a
  | (y, a) :: l, h => by
    by_cases e : x = y
    · subst e; exact ⟨a, by simp [List.lookup]⟩
    · have : (x == y) = false := by simp [e]
      simp only [List.lookup, this]
      exact lookup_some_of_mem (by simpa [e] using h)

omit M in
/-- A model's constants' values, as ref has them. -/
def constEnv (Γ : List (_root_.String × Val)) : Env := Γ.map fun p => (p.1, .val p.2)

/-- As `sem`'s scope has them: each its value's element. -/
noncomputable def constScope (M : Model U) (ι : _root_.String → U) (Γ : List (_root_.String × Val)) : Scope U :=
  Γ.map fun p => (p.1, .exp fun _ => M.ofVal ι p.2)

omit M in
theorem map_ok {α β} {f : α → β} {x : Ref.M α} {w : β} (e : f <$> x = .ok w) : ∃ a, x = .ok a ∧ w = f a := by
  rcases x with _ | a
  · cases e
  · cases e; exact ⟨a, rfl, rfl⟩

omit M in
theorem mapM_vals {α} {f : α → Ref.M (_root_.String × Def)} (hf : ∀ a r, f a = .ok r → ∃ v, r.2 = .val v) :
    ∀ {l : List α} {r : Env}, l.mapM f = .ok r → ∃ Γ : List (_root_.String × Val), r = constEnv Γ
  | [], r, e => by cases e; exact ⟨[], rfl⟩
  | a :: l, r, e => by
    rw [List.mapM_cons] at e
    obtain ⟨b, eb, e⟩ := bind_ok e
    obtain ⟨r', er, e⟩ := bind_ok e
    cases e
    obtain ⟨v, hv⟩ := hf a b eb
    obtain ⟨Γ, rfl⟩ := mapM_vals hf er
    obtain ⟨x, d⟩ := b
    cases hv
    exact ⟨(x, v) :: Γ, rfl⟩

omit M in
/-- The definitions `C <- D` gives: `C` defined as `D` is. -/
def substDefs (substs : List (_root_.String × _root_.String)) (defs : List (_root_.String × List _root_.String × Expr)) :
    List (_root_.String × List _root_.String × Expr) :=
  substs.filterMap fun p => (defs.find? (·.1 == p.2)).map fun q => (p.1, q.2)

omit M in
theorem mapM_fst {α β} {f : α × β → Ref.M (α × Def)} (hf : ∀ a r, f a = .ok r → r.1 = a.1) :
    ∀ {l : List (α × β)} {r}, l.mapM f = .ok r → r.map (·.1) = l.map (·.1)
  | [], r, e => by cases e; rfl
  | a :: l, r, e => by
    rw [List.mapM_cons] at e
    obtain ⟨b, eb, e⟩ := bind_ok e
    obtain ⟨r', er, e⟩ := bind_ok e
    cases e
    simp [hf a b eb, mapM_fst hf er]

omit M in
theorem lookup_map_find {α} (F : _root_.String × List _root_.String × Expr → α) (y : _root_.String) :
    ∀ l : List (_root_.String × List _root_.String × Expr), (l.map fun x => (x.1, F x)).lookup y = (l.find? (·.1 == y)).map F
  | [] => rfl
  | (x, q) :: l => by
    simp only [List.map_cons, List.lookup, List.find?_cons]
    by_cases e : y = x
    · subst e; simp
    · have h1 : (y == x) = false := by simpa using e
      have h2 : (x == y) = false := by simpa using Ne.symm e
      simp only [h1, h2]
      exact lookup_map_find F y l

omit M in
theorem mapM_pure {α β} {f : α → Ref.M β} {g : α → β} : ∀ {l : List α}, (∀ a ∈ l, f a = .ok (g a)) →
    l.mapM f = .ok (l.map g)
  | [], _ => rfl
  | a :: l, h => by
    rw [List.mapM_cons, h a (.head _), mapM_pure fun b hb => h b (.tail _ hb)]; rfl

omit M in
/-- Ref's world of a module, of a model that gives constants values and
substitutes for constants or definitions `C <- D` only definitions `D` of
the module: the constants' values, then `C` defined as `D`, then the
module's definitions as `defsEnv` has them, and its variables. -/
theorem mkWorld_substs (m : Module) (cfg : Config) (h2 : cfg.modConsts = []) (h3 : cfg.rows = [])
    (hs : ∀ p ∈ cfg.allSubsts, p.2 ∉ cfg.consts.map (·.1) ∧ p.2 ∈ m.defs.map (·.1))
    {w : World} (hw : mkWorld m cfg = .ok w) :
    ∃ Γ : List (_root_.String × Val), Γ.map (·.1) = cfg.consts.map (·.1) ∧
      w = { defs := constEnv Γ ++ defsEnv (substDefs cfg.allSubsts m.defs ++ m.defs), vars := m.vars } := by
  have hd : (m.defs.map fun x => (x.1, if x.2.1 = [] then Def.expr x.2.2 [] else Def.op x.2.1 x.2.2 [])) = defsEnv m.defs := by
    simp [defsEnv]
  unfold mkWorld at hw
  simp [h2, h3] at hw
  obtain ⟨consts, ec, hw⟩ := bind_ok hw
  obtain ⟨subs, es, rfl⟩ := map_ok hw
  have hn : consts.map (·.1) = cfg.consts.map (·.1) := mapM_fst (fun a r e => by
    obtain ⟨v, -, rfl⟩ := map_ok e; rfl) ec
  obtain ⟨Γ, rfl⟩ := mapM_vals (fun a r e => by
    obtain ⟨v, -, rfl⟩ := map_ok e
    exact ⟨v, rfl⟩) ec
  have hn' : (constEnv Γ).map (·.1) = cfg.consts.map (·.1) := hn
  refine ⟨Γ, by rw [← hn']; simp [constEnv, Function.comp_def], ?_⟩
  let F : _root_.String × List _root_.String × Expr → Def := fun x => if x.2.1 = [] then Def.expr x.2.2 [] else Def.op x.2.1 x.2.2 []
  let G := fun p : _root_.String × _root_.String => (p.1, ((m.defs.find? (·.1 == p.2)).map F).getD (.val (.bool true)))
  obtain rfl : subs = cfg.allSubsts.map G := by
    rw [mapM_pure (g := G) (fun p hp => ?_)] at es
    · exact (Except.ok.inj es).symm
    have hl : List.lookup p.2 (constEnv Γ ++ List.map (fun x => (x.1, F x)) m.defs) = (m.defs.find? (·.1 == p.2)).map F := by
      rw [List.lookup_append, lookup_of_not_mem (by rw [hn']; exact (hs p hp).1), lookup_map_find]; rfl
    obtain ⟨q, hq, eq⟩ := List.mem_map.1 (hs p hp).2
    have hf : (m.defs.find? (·.1 == p.2)).isSome := List.find?_isSome.2 ⟨q, hq, by simpa using eq⟩
    obtain ⟨q', e'⟩ := Option.isSome_iff_exists.1 hf
    show (match List.lookup p.2 (constEnv Γ ++ List.map (fun x => (x.1, F x)) m.defs) with
      | some d => pure (p.1, d) | none => _) = _
    rw [hl, e']
    simp only [Option.map_some, G, e', Option.getD_some]
    rfl
  have hsub : ∀ l : List (_root_.String × _root_.String), (∀ p ∈ l, p.2 ∈ m.defs.map (·.1)) →
      l.map G = defsEnv (substDefs l m.defs) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons p l ih =>
      intro hl
      obtain ⟨q, hq, eq⟩ := List.mem_map.1 (hl p (.head _))
      have hf : (m.defs.find? (fun x => x.1 == p.2)).isSome := List.find?_isSome.2 ⟨q, hq, by simpa using eq⟩
      obtain ⟨q', e'⟩ := Option.isSome_iff_exists.1 hf
      have := ih fun p hp => hl p (.tail _ hp)
      simp only [substDefs, defsEnv] at this ⊢
      have e'' : List.find? (fun x => x.fst == p.snd) m.defs = some q' := e'
      simp only [List.map_cons, List.filterMap_cons, e'', Option.map_some, ← this, G, F, Option.getD_some]
      simp
  rw [hsub _ fun p hp => (hs p hp).2]
  simp [defsEnv, substDefs]

/-- A module's definitions, of distinct names none reserved, each of the
fragment and mentioning no definition made after it nor itself, above a
model's constants of values that stand for their elements, are as
`sem`'s scope gives them. Those `Rs` are recursive functions over `Nat`
(`natRec`), named only where they are applied, and definitions not read. -/
theorem defsRep_scopeOf {ι : _root_.String → U} {Γ : List (_root_.String × Val)}
    {defs : List (_root_.String × List _root_.String × Expr)}
    (hΓ : ∀ p ∈ Γ, p.1 ∉ reserved ∧ p.1 ∉ defs.map (·.1) ∧ Ground p.2 ∧ M.Wf ι p.2)
    (hn : (defs.map (·.1)).Nodup) {S Rs : List _root_.String}
    (hr : ∀ q ∈ defs, q.1 ∉ reserved ∧ ∀ p ∈ q.2.1, p ∉ reserved ∧ p ∉ Rs) (hRs : ∀ x ∈ Rs, x ∈ defs.map (·.1))
    (hc : ∀ q ∈ defs, ((Core θ (opsIn q.2.1 (θ q.1) ++ opsOf defs S) Rs q.2.2 ∨
      q.2.1 ≠ [] ∧ θ.sets q.1 = true ∧ SetE θ (opsIn q.2.1 (θ q.1) ++ opsOf defs S) Rs q.2.2) ∧
      (∀ p ∈ opsIn q.2.1 (θ q.1), ∀ j, kindAt θ p j = false) ∧ q.1 ∉ Rs) ∨
      (q.2.1 = [] ∧ q.1 ∈ S ∧ SetE θ (opsOf defs S) Rs q.2.2 ∧ q.1 ∉ Rs) ∨
      (q.2.1 = [] ∧ q.1 ∈ S ∧ q.1 ∈ Rs ∧ ∃ y a b, q.2.2 = natRec q.1 y a b ∧ NatRecOk θ (opsOf defs S) Rs q.1 y a b) ∨
      (q.1 ∈ Rs ∧ (q.2.1 = [] → q.1 ∉ S)))
    (hm : ∀ pre q post, defs = pre ++ q :: post → (∀ y ∈ post.map (·.1), ¬ Mentions y q.2.2) ∧
      (q.2.1 = [] → ¬ Mentions q.1 q.2.2))
    (hsol : M.Solvable (M.constScope ι Γ ++ M.preludeScope) defs) :
    DefsRep M ι θ (constEnv Γ ++ defsEnv defs) (M.scopeOf (M.constScope ι Γ ++ M.preludeScope) defs) (opsOf defs S)
      Rs := by
  have names : ∀ o ∈ reserved, o ∉ defs.map (·.1) := fun o ho h => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h; exact (hr q hq).1 ho
  have cnames : ∀ o ∈ reserved, o ∉ Γ.map (·.1) := fun o ho h => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h; exact (hΓ p hp).1 ho
  have ops : ∀ x ∈ opsOf defs S, x ∈ defs.map (·.1) := fun x hx => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx; exact List.mem_map_of_mem (List.mem_filter.1 hq).1
  have hΓl : ∀ x, (constEnv Γ).lookup x = (Γ.lookup x).map .val := fun x => lookup_map_snd _ x Γ
  have hκl : ∀ x, (M.constScope ι Γ).lookup x = (Γ.lookup x).map fun v => .exp fun _ => M.ofVal ι v :=
    fun x => lookup_map_snd (fun v => Meaning.exp fun _ => M.ofVal ι v) x Γ
  have hΓn : ∀ x, x ∉ Γ.map (·.1) → Γ.lookup x = none := fun x hx => lookup_of_not_mem hx
  refine ⟨fun o ho => ⟨?_, ?_⟩, fun x hx hxr => names x hxr (ops x hx), fun x hx => ?_⟩
  · rw [List.lookup_append, hΓl, hΓn o (cnames o ho), defsEnv_none (names o ho)]; rfl
  · rw [scopeOf_lookup (names o ho), List.lookup_append, hκl, hΓn o (cnames o ho)]; rfl
  by_cases hg : x ∈ Γ.map (·.1)
  · obtain ⟨v, hv⟩ := lookup_some_of_mem hg
    have hd : x ∉ defs.map (·.1) := by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hg; exact (hΓ p hp).2.1
    have hp := hΓ _ (mem_of_lookup hv)
    refine .inr (.inl ⟨v, M.ofVal ι v, ?_, ?_, ⟨hp.2.2.1, hp.2.2.2, rfl⟩, fun h => hd (hRs x h)⟩)
    · rw [List.lookup_append, hΓl, hv]; rfl
    · rw [scopeOf_lookup hd, List.lookup_append, hκl, hv]; rfl
  have base : ∀ y, y ∉ Γ.map (·.1) → (M.constScope ι Γ ++ M.preludeScope).lookup y = M.preludeScope.lookup y :=
    fun y hy => by rw [List.lookup_append, hκl, hΓn y hy]; rfl
  have henv : (constEnv Γ ++ defsEnv defs).lookup x = (defsEnv defs).lookup x := by
    rw [List.lookup_append, hΓl, hΓn x hg]; rfl
  rw [henv]
  rcases (Classical.em (x ∈ defs.map (·.1))).symm with hd | hd
  · have hp : x ∉ prelude.map (·.1) := fun h => hx (by simp [reserved, h])
    exact .inl ⟨defsEnv_none hd, by rw [scopeOf_lookup hd, base x hg, preludeScope_none hp], fun h => hd (ops x h)⟩
  obtain ⟨⟨x', ps, d⟩, hq, rfl⟩ := List.mem_map.1 hd
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hq
  have hn' := hsplit ▸ hn
  simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons, List.mem_cons] at hn'
  have hpost : x' ∉ post.map (·.1) := hn'.2.1.1
  generalize M.constScope ι Γ ++ M.preludeScope = κ at hsol
  have hl : (M.scopeOf κ defs).lookup x' = some (M.meaningOf (M.scopeOf κ pre) x' ps d) := by
    rw [hsplit, scopeOf_append, scopeOf_cons, scopeOf_lookup hpost]; simp [List.lookup]
  obtain ⟨hlater, hself⟩ := hm pre _ post hsplit
  -- `d` reads of the scope only `x'` and those before it.
  have agree' : Agree ((x', M.meaningOf (M.scopeOf κ pre) x' ps d) :: M.scopeOf κ pre) (M.scopeOf κ defs) d :=
    fun y hy => by rw [hsplit, scopeOf_append, scopeOf_cons, scopeOf_lookup fun h => hlater y h hy]
  have agree : ps = [] → Agree (M.scopeOf κ pre) (M.scopeOf κ defs) d := fun hps y hy => by
    rw [← agree' y hy]
    have : (y == x') = false := by
      rw [beq_eq_false_iff_ne]; rintro rfl; exact hself hps hy
    simp only [List.lookup, this]
  rcases hc _ hq with ⟨cd, hfo, hxR⟩ | ⟨hps, hS, cd, hxR⟩ | ⟨hps, hS, hxR, y, a, b, hdq, hnr⟩ | ⟨hxR, hS⟩
  rotate_left
  · simp only at hps hS cd hxR; subst hps
    refine .inr (.inr (.inr (.inr (.inl ⟨d, by rw [defsEnv_some hn hq]; rfl, ?_, cd, ?_, hxR⟩))))
    · rw [hl, meaningOf]; simp only [List.isEmpty_nil, ↓reduceIte, den_agree _ (agree rfl)]
    · exact List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hq, by simp [hS]⟩, rfl⟩
  · simp only at hps hS hxR hdq hnr; subst hps hdq
    refine .inr (.inr (.inr (.inr (.inr (.inl ⟨y, a, b, by rw [defsEnv_some hn hq]; rfl, ?_, hnr, ?_, hxR⟩)))))
    · rw [hl, meaningOf]; simp only [List.isEmpty_nil, ↓reduceIte, den_agree _ (agree rfl)]
    · exact List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hq, by simp [hS]⟩, rfl⟩
  · simp only at hS hxR
    have hd' := defsEnv_some hn hq
    have hcase : ((defsEnv defs).lookup x' = some (.expr d []) ∧ ps = []) ∨
        ((defsEnv defs).lookup x' = some (.op ps d []) ∧ ps ≠ []) := by
      cases ps with
      | nil => exact .inl ⟨by simpa using hd', rfl⟩
      | cons => exact .inr ⟨by simpa using hd', nofun⟩
    refine .inr (.inr (.inr (.inr (.inr (.inr ⟨d, hcase.elim (fun h => .inl h.1) fun h => .inr ⟨ps, h.1⟩,
      fun ho => ?_, hxR⟩)))))
    rcases hcase with ⟨h0, rfl⟩ | ⟨h1, hne⟩
    · obtain ⟨⟨x'', ps', d'⟩, hq', e⟩ := List.mem_map.1 ho
      obtain ⟨hq', hf⟩ := List.mem_filter.1 hq'
      simp only at e hf; subst e
      have h2 := defsEnv_some hn hq'
      rw [h0] at h2
      cases ps' with
      | nil => exact absurd (by simpa using hf) (hS rfl)
      | cons => simp at h2
    · exact ⟨ps, hne, h1⟩
  by_cases hps : ps = []
  · subst hps
    replace cd : Core θ (opsOf defs S) Rs d := cd.resolve_right fun h => h.1 rfl
    refine .inr (.inr (.inl ⟨d, by rw [defsEnv_some hn hq]; rfl, ?_, cd, hxR⟩))
    rw [hl, meaningOf]; simp only [List.isEmpty_nil, ↓reduceIte, den_agree _ (agree rfl)]
  · have hne : ps.isEmpty = false := by cases ps; exact absurd rfl hps; rfl
    replace cd : OpBody θ x' (opsIn ps (θ x') ++ opsOf defs S) Rs d :=
      cd.elim .of_core fun ⟨_, hs, c⟩ => by unfold OpBody; simpa [hs] using c
    refine .inr (.inr (.inr (.inl ⟨ps, d, M.opOf (M.scopeOf κ pre) x' ps d, by rw [defsEnv_some hn hq, hne]; rfl,
      by rw [hl, meaningOf, hne]; rfl, fun as => ?_, hps, fun p hp => ((hr _ hq).2 p hp).1,
      fun p hp => ((hr _ hq).2 p hp).2, hfo, cd, ?_⟩)))
    · -- The operator satisfies its definition, which reads `x'` as it.
      have hex := hsol pre x' ps d post hsplit hps
      have e : M.opOf (M.scopeOf κ pre) x' ps d = Classical.choose hex := by unfold opOf; rw [dif_pos hex]
      have ag : Agree ((x', .op (M.opOf (M.scopeOf κ pre) x' ps d)) :: M.scopeOf κ pre) (M.scopeOf κ defs) d := by
        simpa only [meaningOf, hne, Bool.false_eq_true, ↓reduceIte] using agree'
      rw [← den_agree _ (ag.append (M.bindParams ps as)), e]
      exact Classical.choose_spec hex as
    · exact List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hq, by simp [hne]⟩, rfl⟩

/-- A module of the fragment: its definitions have distinct names none
reserved, are of the fragment (those `S` names, without parameters, may
be set expressions), and mention no definition made after them nor
themselves (those `Rs`, recursive functions over `Nat`, are named only
where applied; the rest of `Rs`, as a temporal formula or an operator
none applies, are not read); its constants, of values with nothing kept unevaluated,
are named apart from them. -/
structure ModOk (θ : Kinds) (Γ : List (_root_.String × Val)) (defs : List (_root_.String × List _root_.String × Expr))
    (vars S Rs : List _root_.String) : Prop where
  hv : ∀ x ∈ ["BOOLEAN", "Nat", "Int", "STRING"], x ∉ vars
  hΓ : ∀ p ∈ Γ, p.1 ∉ reserved ∧ p.1 ∉ defs.map (·.1) ∧ Ground p.2
  hn : (defs.map (·.1)).Nodup
  hr : ∀ q ∈ defs, q.1 ∉ reserved ∧ ∀ p ∈ q.2.1, p ∉ reserved ∧ p ∉ Rs
  hRs : ∀ x ∈ Rs, x ∈ defs.map (·.1)
  hc : ∀ q ∈ defs, ((Core θ (opsIn q.2.1 (θ q.1) ++ opsOf defs S) Rs q.2.2 ∨
      q.2.1 ≠ [] ∧ θ.sets q.1 = true ∧ SetE θ (opsIn q.2.1 (θ q.1) ++ opsOf defs S) Rs q.2.2) ∧
      (∀ p ∈ opsIn q.2.1 (θ q.1), ∀ j, kindAt θ p j = false) ∧ q.1 ∉ Rs) ∨
    (q.2.1 = [] ∧ q.1 ∈ S ∧ SetE θ (opsOf defs S) Rs q.2.2 ∧ q.1 ∉ Rs) ∨
    (q.2.1 = [] ∧ q.1 ∈ S ∧ q.1 ∈ Rs ∧ ∃ y a b, q.2.2 = natRec q.1 y a b ∧ NatRecOk θ (opsOf defs S) Rs q.1 y a b) ∨
    (q.1 ∈ Rs ∧ (q.2.1 = [] → q.1 ∉ S))
  hm : ∀ pre q post, defs = pre ++ q :: post → (∀ y ∈ post.map (·.1), ¬ Mentions y q.2.2) ∧
    (q.2.1 = [] → ¬ Mentions q.1 q.2.2)

/-- The world ref makes of a module (`mkWorld_substs`). -/
def modWorld (Γ : List (_root_.String × Val)) (defs : List (_root_.String × List _root_.String × Expr))
    (vars : List _root_.String) : World :=
  { defs := constEnv Γ ++ defsEnv defs, vars }

theorem ModOk.defsRep {ι : _root_.String → U} {Γ : List (_root_.String × Val)}
    {defs : List (_root_.String × List _root_.String × Expr)} {vars S Rs : List _root_.String}
    (mo : ModOk θ Γ defs vars S Rs) (hw : ∀ p ∈ Γ, M.Wf ι p.2)
    (hsol : M.Solvable (M.constScope ι Γ ++ M.preludeScope) defs) :
    DefsRep M ι θ (modWorld Γ defs vars).defs (M.scopeOf (M.constScope ι Γ ++ M.preludeScope) defs) (opsOf defs S) Rs :=
  defsRep_scopeOf (fun p hp => ⟨(mo.hΓ p hp).1, (mo.hΓ p hp).2.1, (mo.hΓ p hp).2.2, hw p hp⟩) mo.hn mo.hr mo.hRs mo.hc
    mo.hm hsol

/-- A definition without parameters: ref reads its name as its body, and
the module's scope gives the name the body's meaning in a scope that
agrees with it on what the body mentions. -/
theorem ModOk.lookup_def {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {y : _root_.String} {d : Expr}
    (hq : (y, [], d) ∈ defs) (κ : Scope U) :
    (modWorld Γ defs vars).defs.lookup y = some (.expr d []) ∧
      ∃ Δ₀, (M.scopeOf κ defs).lookup y = some (.exp (M.den Δ₀ d)) ∧ Agree Δ₀ (M.scopeOf κ defs) d := by
  have hg : Γ.lookup y = none := lookup_of_not_mem fun h => by
    obtain ⟨p, hp, e⟩ := List.mem_map.1 h
    exact (mo.hΓ p hp).2.1 (e ▸ List.mem_map_of_mem (f := (·.1)) hq)
  refine ⟨?_, ?_⟩
  · rw [modWorld, List.lookup_append, constEnv, lookup_map_snd _ y Γ, hg, defsEnv_some mo.hn hq]; rfl
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hq
  have hn' := hsplit ▸ mo.hn
  simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons, List.mem_cons] at hn'
  obtain ⟨hlater, hself⟩ := mo.hm pre _ post hsplit
  refine ⟨M.scopeOf κ pre, ?_, fun x hx => ?_⟩
  · rw [hsplit, scopeOf_append, scopeOf_cons, scopeOf_lookup hn'.2.1.1]; simp [List.lookup, meaningOf]
  · rw [hsplit, scopeOf_append, scopeOf_cons, scopeOf_lookup fun h => hlater x h hx]
    have : (x == y) = false := by
      rw [beq_eq_false_iff_ne]; rintro rfl; exact hself rfl hx
    simp only [List.lookup, this]

/-- Definitions none of which applies itself are `Solvable`: each
operator's definition is satisfied by the operator it gives. -/
theorem solvable {defs : List (_root_.String × List _root_.String × Expr)} (hno : ∀ q ∈ defs, ¬ Mentions q.1 q.2.2)
    (κ : Scope U) : M.Solvable κ defs := by
  intro pre x ps d post e hps
  have hq : (x, ps, d) ∈ defs := e ▸ List.mem_append_right _ (.head _)
  refine ⟨fun as => M.den (M.bindParams ps as ++ M.scopeOf κ pre) d, fun as => den_agree _ (Agree.append ?_ _)⟩
  intro y hy
  have : (y == x) = false := by
    rw [beq_eq_false_iff_ne]; rintro rfl; exact hno _ hq hy
  simp only [List.lookup, this]

/-- Where ref gives a value of an expression of the fragment at a step
from `s` to `t`, or in `s` alone, in a module of definitions `defs` and variables `vars`,
its constants of values `Γ`, every model of TLAPS's axioms gives the
expression, as `sem` means it in the module, that value at the step: an
action ref finds TRUE holds in every model, one it finds FALSE in none.
The module is of the fragment (`ModOk`), its constants' values standing
for their elements, and each of its operators has one that satisfies its
definition (`Solvable`: so has each that does not apply itself). -/
theorem module_sound (h : M.Axioms) {ι : _root_.String → U} (hι : ∀ x y, ι x = ι y → x = y)
    {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) (hw : ∀ p ∈ Γ, M.Wf ι p.2)
    (hsol : M.Solvable (M.constScope ι Γ ++ M.preludeScope) defs)
    {s : State} {t : Option State} (hs : ∀ p ∈ s, p.1 ∈ vars ∧ Ground p.2 ∧ M.Wf ι p.2)
    (ht : ∀ t' ∈ t, ∀ p ∈ t', p.1 ∈ vars ∧ Ground p.2 ∧ M.Wf ι p.2)
    {e : Expr} (ce : Core θ (opsOf defs S) Rs e) {n : _root_.Nat} {v : Val}
    (ev : Ref.sem Oracle.exec (modWorld Γ defs vars) n (.mk s t false) [] e = .ok v) :
    Rep M ι v (M.sem (M.constScope ι Γ) defs e (M.moment ι s (t.getD s))) :=
  sem_sound h hι (w := modWorld Γ defs vars) mo.hv (mo.defsRep hw hsol) hs ht ce ev

end Ref.Spec.Model
