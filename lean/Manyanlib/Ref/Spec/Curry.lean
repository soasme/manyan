import Manyanlib.Ref.Spec.Fit

/-!
# Renaming with arguments first

`ref` flattens an instance with parameters, `I(p) == INSTANCE N`, by
writing each name `x` of `N` as `I!x` applied to fresh names for `p`
first (`instanceDefs`): `x(a)` as `I!x(#I0, a)` and `x` alone as
`I!x(#I0)`. Where those names mean the arguments `A` and `I!x` means an
operator `F`, that is what `x` means where it means `F` of `A` first
(`den_curry`).
-/

namespace Manyanlib.Ref

/-- Each name `r` maps to `x'` written as `x'` applied to `pre` first:
`x(a)` as `x'(pre, a)`, `x` alone as `x'(pre)`, or, where `k` gives
`x` arguments, as `LAMBDA q : x'(pre, q)`. -/
def curryRen (pre : List Expr) (r : String → Option String) (k : String → Nat) :
    String → Option (Option (List Expr) → Expr) :=
  fun x => (r x).map fun x' => fun
    | some args => .op x' (pre ++ args)
    | none => if k x = 0 then .op x' pre else
        let qs := (List.range (k x)).map (s!"#q{·}")
        .lambda qs (.op x' (pre ++ qs.map Expr.name))

end Manyanlib.Ref

namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref
variable {U : Type _} {M : Model U}

/-- `e` has `x` alone, not applied: as `Applies` finds an application. -/
inductive Bare (x : _root_.String) : Expr → Prop
  | name : Bare x (.name x)
  | arg {o : _root_.String} {args : List Expr} {a : Expr} : a ∈ args → Bare x a → Bare x (.op o args)
  | bindSet {b y s body} : Bare x s → Bare x (.bind b y s body)
  | bindBody {b y s body} : Bare x body → Bare x (.bind b y s body)
  | letDef {y ps d body} : Bare x d → Bare x (.letIn y ps d body)
  | letBody {y ps d body} : Bare x body → Bare x (.letIn y ps d body)
  | field {fs : List (_root_.String × Expr)} {fe} : fe ∈ fs → Bare x fe.2 → Bare x (.record fs)
  | fieldSet {fs : List (_root_.String × Expr)} {fe} : fe ∈ fs → Bare x fe.2 → Bare x (.recordSet fs)
  | exceptFcn {f us} : Bare x f → Bare x (.except f us)
  | exceptKey {f} {us : List (List Expr × Expr)} {q k} : q ∈ us → k ∈ q.1 → Bare x k → Bare x (.except f us)
  | exceptVal {f} {us : List (List Expr × Expr)} {q} : q ∈ us → Bare x q.2 → Bare x (.except f us)
  | guard {arms : List (Expr × Expr)} {other a} : a ∈ arms → Bare x a.1 → Bare x (.case arms other)
  | arm {arms : List (Expr × Expr)} {other a} : a ∈ arms → Bare x a.2 → Bare x (.case arms other)
  | other {arms o} : Bare x o → Bare x (.case arms (some o))
  | lamBody {ps e} : Bare x e → Bare x (.lambda ps e)

omit M in
/-- The names `e` has alone, not applied. -/
def bareNames : Expr → List _root_.String
  | .bool _ | .int _ | .str _ => []
  | .name y => [y]
  | .lambda _ e => bareNames e
  | .op _ args => args.attach.flatMap fun ⟨a, _⟩ => bareNames a
  | .bind _ _ s body => bareNames s ++ bareNames body
  | .letIn _ _ d body => bareNames d ++ bareNames body
  | .record fs => fs.attach.flatMap fun ⟨fe, _⟩ => bareNames fe.2
  | .recordSet fs => fs.attach.flatMap fun ⟨fe, _⟩ => bareNames fe.2
  | .except f us => bareNames f ++
      us.attach.flatMap fun ⟨q, _⟩ => (q.1.attach.flatMap fun ⟨k, _⟩ => bareNames k) ++ bareNames q.2
  | .case arms other => (arms.attach.flatMap fun ⟨a, _⟩ => bareNames a.1 ++ bareNames a.2) ++
      match other with
      | some o => bareNames o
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

omit M in
theorem bare_bareNames {x : _root_.String} {e : Expr} (h : Bare x e) : x ∈ bareNames e := by
  induction h with
  | name => unfold bareNames; simp
  | arg ha _ ih => unfold bareNames; simp only [List.mem_flatMap]; exact ⟨⟨_, ha⟩, by simp, ih⟩
  | bindSet _ ih => unfold bareNames; simp [ih]
  | bindBody _ ih => unfold bareNames; simp [ih]
  | letDef _ ih => unfold bareNames; simp [ih]
  | letBody _ ih => unfold bareNames; simp [ih]
  | field hm _ ih => unfold bareNames; simp only [List.mem_flatMap]; exact ⟨⟨_, hm⟩, by simp, ih⟩
  | fieldSet hm _ ih => unfold bareNames; simp only [List.mem_flatMap]; exact ⟨⟨_, hm⟩, by simp, ih⟩
  | exceptFcn _ ih => unfold bareNames; simp [ih]
  | exceptKey hq hk _ ih =>
    unfold bareNames; simp only [List.mem_append, List.mem_flatMap]
    exact .inr ⟨⟨_, hq⟩, by simp, .inl ⟨⟨_, hk⟩, by simp, ih⟩⟩
  | exceptVal hq _ ih =>
    unfold bareNames; simp only [List.mem_append, List.mem_flatMap]; exact .inr ⟨⟨_, hq⟩, by simp, .inr ih⟩
  | @guard arms other a ha _ ih =>
    have hA : x ∈ arms.attach.flatMap fun ⟨a, _⟩ => bareNames a.1 ++ bareNames a.2 := by
      simp only [List.mem_flatMap]; exact ⟨⟨_, ha⟩, by simp, by simp [ih]⟩
    cases other <;> (unfold bareNames; exact List.mem_append_left _ hA)
  | @arm arms other a ha _ ih =>
    have hA : x ∈ arms.attach.flatMap fun ⟨a, _⟩ => bareNames a.1 ++ bareNames a.2 := by
      simp only [List.mem_flatMap]; exact ⟨⟨_, ha⟩, by simp, by simp [ih]⟩
    cases other <;> (unfold bareNames; exact List.mem_append_left _ hA)
  | other _ ih => unfold bareNames; simp [ih]
  | lamBody _ ih => unfold bareNames; simp [ih]

variable (M) in
/-- `ρ` the scope of the renamed expression, `ρ'` of the original, as
`Ren`, but a name `r` renames means in `ρ'` its image's operator in `ρ`
applied to `A` first, and the names `fresh` mean `A` in `ρ`. -/
def Cur (r : _root_.String → Option _root_.String) (fresh : List _root_.String) (A : List (Arg U))
    (ρ ρ' : Scope U) : Prop :=
  (∀ x, r x = none → (∀ y, r y ≠ some x) → x ∉ fresh → ρ.lookup x = ρ'.lookup x) ∧
  (∀ x ∈ fresh, ρ.lookup x = (M.bindParams fresh A).lookup x) ∧
  ∀ x x', r x = some x' → ∃ F, ρ.lookup x' = some (.op F) ∧ match ρ'.lookup x with
    | some (.op G) => ∀ as, F (A ++ as) = G as
    | some (.exp v) => F A = v
    | none => False

/-- Names bound alike, none renamed, an image or fresh. -/
theorem Cur.push {r : _root_.String → Option _root_.String} {fresh : List _root_.String} {A : List (Arg U)}
    {ρ ρ' : Scope U} (h : M.Cur r fresh A ρ ρ') (l : Scope U) (hl : Untouched r (l.map (·.1)))
    (hf : ∀ x ∈ fresh, x ∉ l.map (·.1)) : M.Cur r fresh A (l ++ ρ) (l ++ ρ') := by
  refine ⟨fun x hx hi hfx => ?_, fun x hx => ?_, fun x x' hr => ?_⟩
  · by_cases hm : x ∈ l.map (·.1)
    · rw [lookup_app_mem hm, lookup_app_mem hm]
    · rw [lookup_app_not hm, lookup_app_not hm]; exact h.1 x hx hi hfx
  · rw [lookup_app_not (hf x hx)]; exact h.2.1 x hx
  · have hm : x ∉ l.map (·.1) := fun h' => by rw [hl.1 x h'] at hr; cases hr
    rw [lookup_app_not (hl.2 x x' hr), lookup_app_not hm]
    exact h.2.2 x x' hr

theorem Cur.cons {r : _root_.String → Option _root_.String} {fresh : List _root_.String} {A : List (Arg U)}
    {ρ ρ' : Scope U} (h : M.Cur r fresh A ρ ρ') (y : _root_.String) (μ : Meaning U) (hy : r y = none)
    (hx : ∀ x x', r x = some x' → x' ≠ y) (hf : y ∉ fresh) : M.Cur r fresh A ((y, μ) :: ρ) ((y, μ) :: ρ') :=
  h.push [(y, μ)] ⟨by simpa using hy, fun x x' hr => by simpa using hx x x' hr⟩
    fun x hx h' => hf (by simp at h'; exact h' ▸ hx)

theorem denArgs_append (ρ : Scope U) (l l' : List Expr) : M.denArgs ρ (l ++ l') = M.denArgs ρ l ++ M.denArgs ρ l' := by
  induction l with
  | nil => simp [denArgs]
  | cons e l ih =>
    rw [List.cons_append]
    conv => lhs; unfold denArgs
    conv => rhs; arg 1; unfold denArgs
    rw [ih]
    rfl

/-- An argument neither a name nor a `LAMBDA` is its value. -/
theorem denArgs_other (ρ : Scope U) {e : Expr} (hn : ∀ x, e ≠ .name x) (hl : ∀ ps b, e ≠ .lambda ps b) :
    M.denArgs ρ [e] = [.exp (M.den ρ e)] := by
  cases e with
  | name x => exact absurd rfl (hn x)
  | lambda ps b => exact absurd rfl (hl ps b)
  | _ => simp [denArgs]

theorem denArgs_cons (ρ : Scope U) (e : Expr) (l : List Expr) : M.denArgs ρ (e :: l) = M.denArgs ρ [e] ++ M.denArgs ρ l := by
  rw [show e :: l = [e] ++ l from rfl, denArgs_append]

theorem bindParams_cons (p : _root_.String) (ps : List _root_.String) (a : Arg U) (as : List (Arg U)) :
    M.bindParams (p :: ps) (a :: as) = (p, match a with
      | .exp e => .exp e
      | .op f => .op fun bs => f (bs.map (Arg.toExp M))) :: M.bindParams ps as := by
  cases a <;> simp [bindParams, Nat.add_sub_add_right]

/-- The fresh names, as arguments, mean `A`. -/
theorem denArgs_fresh {ρ : Scope U} {fresh : List _root_.String} {A : List (Arg U)} (hnd : fresh.Nodup)
    (hlen : fresh.length = A.length) (h : ∀ x ∈ fresh, ρ.lookup x = (M.bindParams fresh A).lookup x) :
    M.denArgs ρ (fresh.map Expr.name) = A := by
  induction fresh generalizing A with
  | nil => cases A with
    | nil => rfl
    | cons => cases hlen
  | cons x xs ih =>
    cases A with
    | nil => cases hlen
    | cons a as =>
      have hnd' := List.nodup_cons.1 hnd
      have hx := h x (.head _)
      have ih' := ih hnd'.2 (by simpa using hlen) fun y hy => by
        rw [h y (.tail _ hy), bindParams_cons]
        have hyx : (y == x) = false := beq_eq_false_iff_ne.2 fun e => hnd'.1 (e ▸ hy)
        simp only [List.lookup, hyx]
      rw [List.map_cons, denArgs_cons, ih']
      cases a with
      | exp e =>
        have hx' : ρ.lookup x = some (.exp e) := by rw [hx, bindParams_cons]; simp [List.lookup]
        simp [denArgs, den, hx']
      | op f =>
        have hx' : ρ.lookup x = some (.op fun bs => f (bs.map (Arg.toExp M))) := by rw [hx, bindParams_cons]; simp [List.lookup]
        simp only [denArgs, hx', List.cons_append, List.nil_append, List.map_map]
        congr 2
        funext as
        congr 1
        exact List.map_id' _ |>.symm ▸ (by simp [Function.comp_def, Arg.toExp])

/-- Arguments that make alike one by one make alike. -/
theorem denArgs_each {ρ ρ' : Scope U} (g : Expr → Expr) : ∀ args : List Expr,
    (∀ a ∈ args, M.denArgs ρ [g a] = M.denArgs ρ' [a]) → M.denArgs ρ (args.map g) = M.denArgs ρ' args
  | [], _ => by rw [List.map_nil, denArgs, denArgs]
  | a :: args, h => by
    rw [List.map_cons, denArgs_cons, denArgs_cons ρ' a, h a (.head _), denArgs_each g args fun b hb => h b (.tail _ hb)]

theorem curry_name {pre : List Expr} {r : _root_.String → Option _root_.String} {k : _root_.String → _root_.Nat}
    {B : List _root_.String} (hB : ∀ x ∈ B, r x = none) (x : _root_.String) :
    (Expr.name x).rename (curryRen pre r k) B = match r x with
      | none => .name x
      | some x' => if k x = 0 then .op x' pre else
          .lambda ((List.range (k x)).map (s!"#q{·}"))
            (.op x' (pre ++ ((List.range (k x)).map (s!"#q{·}")).map Expr.name)) := by
  rw [Expr.rename]
  by_cases hx : x ∈ B
  · simp [hx, hB x hx]
  · cases h : r x <;> simp [hx, curryRen, h]

theorem curry_op {pre : List Expr} {r : _root_.String → Option _root_.String} {k : _root_.String → _root_.Nat}
    {B : List _root_.String} (hB : ∀ x ∈ B, r x = none) (o : _root_.String) (args : List Expr) :
    (Expr.op o args).rename (curryRen pre r k) B = match r o with
      | none => .op o (args.map (·.rename (curryRen pre r k) B))
      | some o' => .op o' (pre ++ args.map (·.rename (curryRen pre r k) B)) := by
  rw [Expr.rename]
  by_cases hx : o ∈ B
  · simp [hx, hB o hx]
  · cases h : r o <;> simp [hx, curryRen, h]

theorem curry_eq_name {pre : List Expr} {r : _root_.String → Option _root_.String} {k : _root_.String → _root_.Nat}
    {B : List _root_.String} (hB : ∀ x ∈ B, r x = none) {e : Expr} {w : _root_.String}
    (h : e.rename (curryRen pre r k) B = .name w) : e = .name w ∧ r w = none := by
  cases e with
  | name z =>
    rw [curry_name hB] at h
    cases hr : r z with
    | none => rw [hr] at h; cases h; exact ⟨rfl, hr⟩
    | some z' => rw [hr] at h; by_cases hk : k z = 0 <;> simp [hk] at h
  | op o args => rw [curry_op hB] at h; split at h <;> cases h
  | _ => rw [Expr.rename] at h <;> simp_all

/-- The renamed expression of what is neither a name nor a `LAMBDA` is neither. -/
theorem curry_shape {pre : List Expr} {r : _root_.String → Option _root_.String} {k : _root_.String → _root_.Nat}
    {B : List _root_.String} (hB : ∀ x ∈ B, r x = none) (a : Expr) (hx : ∀ x, a ≠ .name x) (hl : ∀ ps b, a ≠ .lambda ps b) :
    (∀ x, a.rename (curryRen pre r k) B ≠ .name x) ∧ ∀ ps b, a.rename (curryRen pre r k) B ≠ .lambda ps b := by
  cases a with
  | name x => exact absurd rfl (hx x)
  | lambda ps b => exact absurd rfl (hl ps b)
  | op o as => rw [curry_op hB]; split <;> exact ⟨fun _ h => (by cases h), fun _ _ h => (by cases h)⟩
  | _ => rw [Expr.rename] <;> simp_all

variable (M) in
/-- What a name `curryRen` renames, alone, means where it is defined, `k`
its arguments: a value where it takes none, else an operator that reads
no argument past `k` and `default` for each missing, as a definition. -/
def BareIn (k : _root_.Nat) : Option (Meaning U) → Prop
  | some (.exp _) => k = 0
  | some (.op G) => k ≠ 0 ∧ ∀ as, G as = G (M.fitArgs k as)
  | none => False

omit M in
/-- The parameters `#q0, …` of the `LAMBDA` `curryRen` makes of a name
alone with `k` arguments: distinct, neither fresh nor an image. -/
def QFresh (r : _root_.String → Option _root_.String) (fresh : List _root_.String) (k : _root_.String → _root_.Nat)
    (x : _root_.String) : Prop :=
  ((List.range (k x)).map (s!"#q{·}")).Nodup ∧ ∀ q ∈ (List.range (k x)).map (s!"#q{·}"),
    q ∉ fresh ∧ ∀ y y', r y = some y' → y' ≠ q

omit M in
theorem QFresh.sub {r R : _root_.String → Option _root_.String} {fresh : List _root_.String}
    {k : _root_.String → _root_.Nat} {x : _root_.String} (hsub : ∀ y z, r y = some z → R y = some z)
    (h : QFresh R fresh k x) : QFresh r fresh k x :=
  ⟨h.1, fun q hq => ⟨(h.2 q hq).1, fun y y' hy => (h.2 q hq).2 y y' (hsub y y' hy)⟩⟩

/-- Renaming names to an operator applied to `A` first, none `e` binds,
nor the fresh names, each renamed name alone a value (`isOp` false) and
applied an operator (`isOp` true): `e` renamed means what `e` does where
each renamed name means its image's operator applied to `A` first. -/
theorem den_curry {r : _root_.String → Option _root_.String} {k : _root_.String → _root_.Nat}
    {fresh : List _root_.String} {A : List (Arg U)} (hnd : fresh.Nodup) (hlen : fresh.length = A.length)
    (hc : Untouched r ["@", "$self", "$any", "SelectSeq"]) (hcf : ∀ y ∈ ["@", "$self", "$any", "SelectSeq"], y ∉ fresh) :
    ∀ (e : Expr) {ρ ρ' : Scope U} {B : List _root_.String}, M.Cur r fresh A ρ ρ' → (∀ x ∈ B, r x = none) →
      Untouched r e.binders → (∀ y ∈ e.binders, y ∉ fresh) →
      (∀ x, Mentions x e → r x = none → (∀ y, r y ≠ some x) ∧ x ∉ fresh) →
      (∀ x, Bare x e → r x ≠ none → M.BareIn (k x) (ρ'.lookup x) ∧ QFresh r fresh k x) →
      (∀ x, Applies x e → r x ≠ none → ∃ G, ρ'.lookup x = some (.op G)) →
      M.den ρ (e.rename (curryRen (fresh.map .name) r k) B) = M.den ρ' e
  | .bool _, _, _, _, _, _, _, _, _, _, _ | .int _, _, _, _, _, _, _, _, _, _, _
  | .str _, _, _, _, _, _, _, _, _, _, _ => by rw [Expr.rename] <;> first | rfl | simp
  | .lambda .., _, _, _, _, _, _, _, _, _, _ => by rw [Expr.rename, den, den]
  | .name x, ρ, ρ', B, h, hB, _, _, hI, hBare, _ => by
    rw [curry_name hB]
    cases hr : r x with
    | none =>
      simp only []
      rw [den, den, h.1 x hr (hI x .name hr).1 (hI x .name hr).2]
    | some x' =>
      have hb := (hBare x .name (by rw [hr]; simp)).1
      obtain ⟨F, hF, hFG⟩ := h.2.2 x x' hr
      cases hv : ρ'.lookup x with
      | none => rw [hv] at hb; exact hb.elim
      | some μ =>
        rw [hv] at hb hFG
        cases μ with
        | exp v =>
          simp only [BareIn] at hb
          simp only [hb, ite_true]
          rw [den, den, hF, hv, denArgs_fresh hnd hlen h.2.1, ← hFG]
        | op G =>
          simp only [BareIn] at hb
          simp only [hb.1, ite_false]
          rw [den, den, hv]
  | .op o args, ρ, ρ', B, h, hB, hU, hUf, hI, hBare, hApp => by
    have hU' : ∀ a ∈ args, Untouched r a.binders := fun a ha =>
      hU.mono fun y hy => by rw [Expr.binders]; exact List.mem_flatMap.2 ⟨a, ha, hy⟩
    have hUf' : ∀ a ∈ args, ∀ y ∈ a.binders, y ∉ fresh := fun a ha y hy =>
      hUf y (by rw [Expr.binders]; exact List.mem_flatMap.2 ⟨a, ha, hy⟩)
    have IH : ∀ a ∈ args, M.den ρ (a.rename (curryRen (fresh.map .name) r k) B) = M.den ρ' a := fun a ha =>
      have := List.sizeOf_lt_of_mem ha
      den_curry hnd hlen hc hcf a h hB (hU' a ha) (hUf' a ha) (fun x hx => hI x (.arg ha hx))
        (fun x hx => hBare x (.arg ha hx)) (fun x hx => hApp x (.arg ha hx))
    have other : ∀ a ∈ args, (∀ x, a ≠ .name x) → (∀ ps b, a ≠ .lambda ps b) →
        M.denArgs ρ [a.rename (curryRen (fresh.map .name) r k) B] = M.denArgs ρ' [a] := fun a ha hn hl => by
      obtain ⟨n1, n2⟩ := curry_shape (pre := fresh.map .name) (k := k) hB a hn hl
      rw [denArgs_other ρ n1 n2, denArgs_other ρ' hn hl, IH a ha]
    -- each argument makes alike
    have hA : M.denArgs ρ (args.map (·.rename (curryRen (fresh.map .name) r k) B)) = M.denArgs ρ' args := by
      refine denArgs_each _ args fun a ha => ?_
      have e1 := IH a ha
      cases a with
      | name x =>
        rw [curry_name hB] at e1 ⊢
        cases hr : r x with
        | none =>
          rw [hr] at e1
          have hl : ρ.lookup x = ρ'.lookup x :=
            h.1 x hr (hI x (.arg ha .name) hr).1 (hI x (.arg ha .name) hr).2
          simp only [denArgs, hl, e1]
        | some x' =>
          obtain ⟨hb, hq⟩ := hBare x (.arg ha .name) (by rw [hr]; simp)
          rw [hr] at e1
          cases hv : ρ'.lookup x with
          | none => rw [hv] at hb; exact hb.elim
          | some μ =>
            rw [hv] at hb
            cases μ with
            | exp v =>
              simp only [BareIn] at hb
              simp only [hb, ite_true] at e1 ⊢
              simp only [denArgs, hv, e1]
            | op G =>
              simp only [BareIn] at hb
              obtain ⟨F, hF, hFG⟩ := h.2.2 x x' hr
              rw [hv] at hFG
              simp only [hb.1, ite_false]
              have hx' : x' ∉ (M.bindParams ((List.range (k x)).map (s!"#q{·}")) [] ).map (·.1) := by
                rw [bindParams_keys]; exact fun hm => (hq.2 _ hm).2 x x' hr rfl
              simp only [denArgs, hv]
              congr 2
              funext as
              rw [den, lookup_app_not (by rw [bindParams_keys] at hx' ⊢; exact hx'), hF]
              dsimp only
              rw [denArgs_append, denArgs_fresh hnd hlen fun y hy => by
                  rw [lookup_app_not (by rw [bindParams_keys]; exact fun hm => (hq.2 _ hm).1 hy)]; exact h.2.1 y hy,
                denArgs_params hq.1, show ((List.range (k x)).map (s!"#q{·}")).length = k x by simp, hFG, ← hb.2]
      | lambda ps b =>
        rw [Expr.rename]
        simp only [denArgs]
        congr 2
        · funext as
          have hsz : sizeOf b < sizeOf (Expr.lambda ps b) := by simp; omega
          have := List.sizeOf_lt_of_mem ha
          have hUl := hU' _ ha
          rw [Expr.binders] at hUl
          have hUfl : ∀ y ∈ ps ++ b.binders, y ∉ fresh := fun y hy => hUf' _ ha y (by rw [Expr.binders]; exact hy)
          refine den_curry hnd hlen hc hcf b (h.push _ (hUl.mono fun y hy => List.mem_append_left _ (keys_zip hy))
            fun y hy h' => hUfl y (List.mem_append_left _ (keys_zip h')) hy) (fun x hx => ?_)
            (hUl.mono fun y hy => List.mem_append_right _ hy) (fun y hy => hUfl y (List.mem_append_right _ hy))
            (fun x hx => hI x (.arg ha (.lamBody hx))) (fun x hx hn => ?_) (fun x hx hn => ?_)
          · rcases List.mem_append.1 hx with hx | hx
            · exact hUl.1 x (List.mem_append_left _ hx)
            · exact hB x hx
          · have hxl : x ∉ (M.bindParams ps (as.map .exp)).map (·.1) := fun h' =>
              hn (hUl.1 x (List.mem_append_left _ (keys_zip h')))
            rw [lookup_app_not hxl]; exact hBare x (.arg ha (.lamBody hx)) hn
          · obtain ⟨G, hG⟩ := hApp x (.arg ha (.lamBody hx)) hn
            refine ⟨G, ?_⟩
            have hxl : x ∉ (M.bindParams ps (as.map .exp)).map (·.1) := fun h' =>
              hn (hUl.1 x (List.mem_append_left _ (keys_zip h')))
            rw [lookup_app_not hxl]; exact hG
      | _ => exact other _ ha (fun _ h => by cases h) (fun _ _ h => by cases h)
    rw [curry_op hB]
    cases hr : r o with
    | none =>
      simp only []
      have hl : ρ.lookup o = ρ'.lookup o := h.1 o hr (hI o .op hr).1 (hI o .op hr).2
      rw [den, den, hl]
      cases hl' : ρ'.lookup o with
      | none => simp only [denList_eq, List.map_map]; congr 1; exact List.map_congr_left fun a ha => IH a ha
      | some μ => cases μ with
        | exp e => simp only [List.isEmpty_map]
        | op f => simp only [hA]
    | some o' =>
      simp only []
      obtain ⟨F, hF, hFG⟩ := h.2.2 o o' hr
      obtain ⟨G, hG⟩ := hApp o .op (by rw [hr]; simp)
      rw [hG] at hFG
      rw [den, den, hF, hG]
      dsimp only
      rw [denArgs_append, denArgs_fresh hnd hlen h.2.1, hA, hFG]
  | .bind b y s body, ρ, ρ', B, h, hB, hU, hUf, hI, hBare, hApp => by
    have hb : (Expr.bind b y s body).binders = y :: s.binders ++ body.binders := by rw [Expr.binders]
    rw [hb] at hU hUf
    have hy : r y = none := hU.1 y (.head _)
    have hy' : ∀ x x', r x = some x' → x' ≠ y := fun x x' hr he => hU.2 x x' hr (he ▸ .head _)
    have hyf : y ∉ fresh := hUf y (.head _)
    have hS := den_curry hnd hlen hc hcf s h hB (hU.mono fun z hz => by simp [hz]) (fun z hz => hUf z (by simp [hz]))
      (fun x hx => hI x (.bindSet hx)) (fun x hx => hBare x (.bindSet hx)) (fun x hx => hApp x (.bindSet hx))
    have hB' : ∀ x ∈ y :: B, r x = none := fun x hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hy
      · exact hB x hx
    have hUb : Untouched r body.binders := hU.mono fun z hz => by simp [hz]
    have hUfb : ∀ z ∈ body.binders, z ∉ fresh := fun z hz => hUf z (by simp [hz])
    have hIb : ∀ x, Mentions x body → r x = none → (∀ z, r z ≠ some x) ∧ x ∉ fresh := fun x hx hn => by
      by_cases hxy : x = y
      · subst hxy; exact ⟨fun z hz => hy' z x hz rfl, hyf⟩
      · exact hI x (.bindBody hxy hx) hn
    have look : ∀ (l : Scope U) x, x ∉ l.map (·.1) → (l ++ ρ').lookup x = ρ'.lookup x := fun l x hx => lookup_app_not hx
    have hself : r "$self" = none := hc.1 _ (by simp)
    have hself' : ∀ x x', r x = some x' → x' ≠ "$self" := fun x x' hr he => hc.2 x x' hr (by simp [he])
    have hselff : "$self" ∉ fresh := hcf _ (by simp)
    have hBb : ∀ (l : Scope U), (∀ z ∈ l.map (·.1), r z = none) → ∀ x, Bare x body → r x ≠ none →
        M.BareIn (k x) ((l ++ ρ').lookup x) ∧ QFresh r fresh k x := fun l hl x hx hn => by
      rw [look l x fun h' => hn (hl x h')]; exact hBare x (.bindBody hx) hn
    have hAb : ∀ (l : Scope U), (∀ z ∈ l.map (·.1), r z = none) → ∀ x, Applies x body → r x ≠ none →
        ∃ G, (l ++ ρ').lookup x = some (.op G) := fun l hl x hx hn => by
      obtain ⟨G, hG⟩ := hApp x (.bindBody hx) hn
      exact ⟨G, by rw [look l x fun h' => hn (hl x h')]; exact hG⟩
    have hBd : ∀ u : U, M.den ((y, .exp fun _ => u) :: ρ) (body.rename (curryRen (fresh.map .name) r k) (y :: B)) =
        M.den ((y, .exp fun _ => u) :: ρ') body := fun u =>
      den_curry hnd hlen hc hcf body (h.cons y _ hy hy' hyf) hB' hUb hUfb hIb
        (hBb [(y, _)] (by simpa using hy)) (hAb [(y, _)] (by simpa using hy))
    have hR : ∀ F u : U, M.den ((y, .exp fun _ => u) :: ("$self", .exp fun _ => F) :: ρ)
        (body.rename (curryRen (fresh.map .name) r k) (y :: B)) =
        M.den ((y, .exp fun _ => u) :: ("$self", .exp fun _ => F) :: ρ') body := fun F u =>
      den_curry hnd hlen hc hcf body ((h.cons "$self" _ hself hself' hselff).cons y _ hy hy' hyf) hB' hUb hUfb hIb
        (hBb [(y, _), ("$self", _)] (by simp [hy, hself])) (hAb [(y, _), ("$self", _)] (by simp [hy, hself]))
    have hsel : ρ.lookup "SelectSeq" = ρ'.lookup "SelectSeq" :=
      h.1 _ (hc.1 _ (by simp)) (fun z hz => hc.2 z _ hz (by simp)) (hcf _ (by simp))
    rw [Expr.rename]
    cases b
    case select => rw [den, den]; simp only [hS, hBd, hsel]
    all_goals
      by_cases hs : s = .name "$any"
      · subst hs
        have hS0 : M.den ρ (.name "$any") = M.den ρ' (.name "$any") := by
          rw [← hS, curry_name hB, hc.1 _ (by simp)]
        rw [curry_name hB, hc.1 _ (by simp)]
        simp only []
        conv => lhs; rw [den]
        conv => rhs; rw [den]
        simp only [hBd, hR, hS0]
      · have hs' : s.rename (curryRen (fresh.map .name) r k) B ≠ .name "$any" := fun he => hs (curry_eq_name hB he).1
        rw [den, den] <;> first | exact hs | exact hs' | simp only [hS, hBd, hR]
  | .record fs, ρ, ρ', B, h, hB, hU, hUf, hI, hBare, hApp => by
    have hF : (fs.map fun ke => (ke.1, ke.2.rename (curryRen (fresh.map .name) r k) B)).map (M.den ρ ·.2) =
        fs.map (M.den ρ' ·.2) := by
      rw [List.map_map]
      exact List.map_congr_left fun (fe : _root_.String × Expr) hfe =>
        have : sizeOf fe.2 < sizeOf fe := by cases fe; simp; omega
        have := List.sizeOf_lt_of_mem hfe
        den_curry hnd hlen hc hcf fe.2 h hB (hU.mono fun z hz => by rw [Expr.binders]; exact List.mem_flatMap.2 ⟨fe, hfe, hz⟩)
          (fun z hz => hUf z (by rw [Expr.binders]; exact List.mem_flatMap.2 ⟨fe, hfe, hz⟩))
          (fun x hx => hI x (.field hfe hx)) (fun x hx => hBare x (.field hfe hx)) (fun x hx => hApp x (.field hfe hx))
    rw [Expr.rename, den, den, denFields_eq, denFields_eq, hF, List.map_map]
    rfl
  | .recordSet fs, ρ, ρ', B, h, hB, hU, hUf, hI, hBare, hApp => by
    have hF : (fs.map fun ke => (ke.1, ke.2.rename (curryRen (fresh.map .name) r k) B)).map (M.den ρ ·.2) =
        fs.map (M.den ρ' ·.2) := by
      rw [List.map_map]
      exact List.map_congr_left fun (fe : _root_.String × Expr) hfe =>
        have : sizeOf fe.2 < sizeOf fe := by cases fe; simp; omega
        have := List.sizeOf_lt_of_mem hfe
        den_curry hnd hlen hc hcf fe.2 h hB (hU.mono fun z hz => by rw [Expr.binders]; exact List.mem_flatMap.2 ⟨fe, hfe, hz⟩)
          (fun z hz => hUf z (by rw [Expr.binders]; exact List.mem_flatMap.2 ⟨fe, hfe, hz⟩))
          (fun x hx => hI x (.fieldSet hfe hx)) (fun x hx => hBare x (.fieldSet hfe hx))
          (fun x hx => hApp x (.fieldSet hfe hx))
    rw [Expr.rename, den, den, denFields_eq, denFields_eq, hF, List.map_map]
    rfl
  | .except f us, ρ, ρ', B, h, hB, hU, hUf, hI, hBare, hApp => by
    have hb : (Expr.except f us).binders = f.binders ++ us.flatMap fun u => u.1.flatMap (fun k => k.binders) ++ u.2.binders := by
      rw [Expr.binders]
    rw [hb] at hU hUf
    have hf := den_curry hnd hlen hc hcf f h hB (hU.mono fun z hz => List.mem_append_left _ hz)
      (fun z hz => hUf z (List.mem_append_left _ hz)) (fun x hx => hI x (.exceptFcn hx))
      (fun x hx => hBare x (.exceptFcn hx)) (fun x hx => hApp x (.exceptFcn hx))
    have hat : r "@" = none := hc.1 _ (by simp)
    have hat' : ∀ x x', r x = some x' → x' ≠ "@" := fun x x' hr he => hc.2 x x' hr (by simp [he])
    have hatf : "@" ∉ fresh := hcf _ (by simp)
    have hUs : ((us.map fun u => (u.1.map (·.rename (curryRen (fresh.map .name) r k) B),
        u.2.rename (curryRen (fresh.map .name) r k) B)).map fun q =>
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
      have hK : ∀ k' ∈ q.1, M.den ρ (k'.rename (curryRen (fresh.map .name) r k) B) = M.den ρ' k' := fun k' hk =>
        have h4 := List.sizeOf_lt_of_mem hk
        den_curry hnd hlen hc hcf k' h hB (hU.mono fun z hz =>
          hq' z (List.mem_append_left _ (List.mem_flatMap.2 ⟨k', hk, hz⟩)))
          (fun z hz => hUf z (hq' z (List.mem_append_left _ (List.mem_flatMap.2 ⟨k', hk, hz⟩))))
          (fun x hx => hI x (.exceptKey hq hk hx)) (fun x hx => hBare x (.exceptKey hq hk hx))
          (fun x hx => hApp x (.exceptKey hq hk hx))
      simp only [Function.comp, List.map_map]
      congr 1
      · exact List.map_congr_left hK
      · funext old
        have hl : ∀ z ∈ [("@", (Meaning.exp fun _ => old : Meaning U))].map (·.1), r z = none := by simp [hat]
        refine den_curry hnd hlen hc hcf q.2 (h.cons "@" _ hat hat' hatf) hB
          (hU.mono fun z hz => hq' z (List.mem_append_right _ hz)) (fun z hz => hUf z (hq' z (List.mem_append_right _ hz)))
          (fun x hx => hI x (.exceptVal hq hx)) (fun x hx hn => ?_) (fun x hx hn => ?_)
        · rw [show (("@", Meaning.exp fun _ => old) :: ρ') = [("@", Meaning.exp fun _ => old)] ++ ρ' from rfl,
            lookup_app_not fun h' => hn (hl x h')]; exact hBare x (.exceptVal hq hx) hn
        · obtain ⟨G, hG⟩ := hApp x (.exceptVal hq hx) hn
          exact ⟨G, by
            rw [show (("@", Meaning.exp fun _ => old) :: ρ') = [("@", Meaning.exp fun _ => old)] ++ ρ' from rfl,
              lookup_app_not fun h' => hn (hl x h')]; exact hG⟩
    rw [Expr.rename, den, den, denUpdates_eq, denUpdates_eq, hUs, hf]
  | .letIn x ps d body, ρ, ρ', B, h, hB, hU, hUf, hI, hBare, hApp => by
    have hb : (Expr.letIn x ps d body).binders = x :: ps ++ d.binders ++ body.binders := by rw [Expr.binders]
    rw [hb] at hU hUf
    have hx : r x = none := hU.1 x (.head _)
    have hx' : ∀ y y', r y = some y' → y' ≠ x := fun y y' hr he => hU.2 y y' hr (he ▸ .head _)
    have hxf : x ∉ fresh := hUf x (.head _)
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
    have hfd : ∀ z ∈ d.binders, z ∉ fresh := fun z hz => hUf z (by simp [hz])
    have hfb : ∀ z ∈ body.binders, z ∉ fresh := fun z hz => hUf z (by simp [hz])
    have hfp : ∀ z ∈ ps, z ∉ fresh := fun z hz => hUf z (by simp [hz])
    have hId : ∀ z, Mentions z d → r z = none → (∀ w, r w ≠ some z) ∧ z ∉ fresh := fun z hz => hI z (.letDef hz)
    have hIb : ∀ z, Mentions z body → r z = none → (∀ w, r w ≠ some z) ∧ z ∉ fresh := fun z hz hn => by
      by_cases hzx : z = x
      · subst hzx; exact ⟨fun w hw => hx' w z hw rfl, hxf⟩
      · exact hI z (.letBody hzx hz) hn
    have look : ∀ (l : Scope U), (∀ z ∈ l.map (·.1), r z = none) → ∀ z, r z ≠ none → (l ++ ρ').lookup z = ρ'.lookup z :=
      fun l hl z hz => lookup_app_not fun h' => hz (hl z h')
    have hBd : ∀ (l : Scope U), (∀ z ∈ l.map (·.1), r z = none) → ∀ z, Bare z d → r z ≠ none →
        M.BareIn (k z) ((l ++ ρ').lookup z) ∧ QFresh r fresh k z := fun l hl z hz hn => by
      rw [look l hl z hn]; exact hBare z (.letDef hz) hn
    have hAd : ∀ (l : Scope U), (∀ z ∈ l.map (·.1), r z = none) → ∀ z, Applies z d → r z ≠ none →
        ∃ G, (l ++ ρ').lookup z = some (.op G) := fun l hl z hz hn => by
      obtain ⟨G, hG⟩ := hApp z (.letDef hz) hn; exact ⟨G, by rw [look l hl z hn]; exact hG⟩
    have hBb : ∀ (l : Scope U), (∀ z ∈ l.map (·.1), r z = none) → ∀ z, Bare z body → r z ≠ none →
        M.BareIn (k z) ((l ++ ρ').lookup z) ∧ QFresh r fresh k z := fun l hl z hz hn => by
      rw [look l hl z hn]; exact hBare z (.letBody hz) hn
    have hAb : ∀ (l : Scope U), (∀ z ∈ l.map (·.1), r z = none) → ∀ z, Applies z body → r z ≠ none →
        ∃ G, (l ++ ρ').lookup z = some (.op G) := fun l hl z hz hn => by
      obtain ⟨G, hG⟩ := hApp z (.letBody hz) hn; exact ⟨G, by rw [look l hl z hn]; exact hG⟩
    have hpl : ∀ as, ∀ z ∈ (M.bindParams ps as).map (·.1), r z = none := fun as z hz => hUp.1 z (keys_zip hz)
    have hdA : ∀ as, M.den (M.bindParams ps as ++ ρ) (d.rename (curryRen (fresh.map .name) r k) (ps ++ B)) =
        M.den (M.bindParams ps as ++ ρ') d := fun as =>
      den_curry hnd hlen hc hcf d (h.push _ (hUp.mono fun y hy => keys_zip hy) fun y hy h' => hfp y (keys_zip h') hy)
        hBp hUd hfd hId (hBd _ (hpl as)) (hAd _ (hpl as))
    rw [Expr.rename, den, den]
    by_cases hp : ps.isEmpty
    · have hps : ps = [] := List.isEmpty_iff.1 hp
      subst hps
      simp only [List.isEmpty_nil, if_true]
      have hd0 := hdA []
      simp only [bindParams, List.zip_nil_left, List.nil_append, List.map_nil] at hd0
      simp only [List.nil_append]
      rw [hd0]
      exact den_curry hnd hlen hc hcf body (h.cons x _ hx hx' hxf) hBx hUb hfb hIb
        (hBb [(x, _)] (by simpa using hx)) (hAb [(x, _)] (by simpa using hx))
    · simp only [hp, Bool.false_eq_true, if_false]
      rw [show (fun as => M.den (M.bindParams ps as ++ ρ) (d.rename (curryRen (fresh.map .name) r k) (ps ++ B))) =
        fun as => M.den (M.bindParams ps as ++ ρ') d from funext hdA]
      exact den_curry hnd hlen hc hcf body (h.cons x _ hx hx' hxf) hBx hUb hfb hIb
        (hBb [(x, _)] (by simpa using hx)) (hAb [(x, _)] (by simpa using hx))
  | .case arms o, ρ, ρ', B, h, hB, hU, hUf, hI, hBare, hApp => by
    have hb : (Expr.case arms o).binders = arms.flatMap (fun pa => pa.1.binders ++ pa.2.binders) ++
        (o.attach.map fun ⟨e, _⟩ => e.binders).getD [] := by rw [Expr.binders]
    rw [hb] at hU hUf
    have hA : (arms.map fun pe => (pe.1.rename (curryRen (fresh.map .name) r k) B,
        pe.2.rename (curryRen (fresh.map .name) r k) B)).map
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
      rw [den_curry hnd hlen hc hcf q.1 h hB (hU.mono fun z hz => hq' z (List.mem_append_left _ hz))
          (fun z hz => hUf z (hq' z (List.mem_append_left _ hz))) (fun z hz => hI z (.guard hq hz))
          (fun z hz => hBare z (.guard hq hz)) (fun z hz => hApp z (.guard hq hz)),
        den_curry hnd hlen hc hcf q.2 h hB (hU.mono fun z hz => hq' z (List.mem_append_right _ hz))
          (fun z hz => hUf z (hq' z (List.mem_append_right _ hz))) (fun z hz => hI z (.arm hq hz))
          (fun z hz => hBare z (.arm hq hz)) (fun z hz => hApp z (.arm hq hz))]
    cases ho0 : o with
    | none =>
      rw [Expr.rename]
      simp only [Option.attach_none, Option.map_none]
      rw [den, den, denArms_eq, denArms_eq, hA]
    | some o =>
      rw [Expr.rename]
      simp only [Option.attach_some, Option.map_some]
      have ho := den_curry hnd hlen hc hcf o h hB (hU.mono fun z hz => List.mem_append_right _ (by subst ho0; simpa using hz))
        (fun z hz => hUf z (List.mem_append_right _ (by subst ho0; simpa using hz)))
        (fun z hz => hI z (by subst ho0; exact .other hz)) (fun z hz => hBare z (by subst ho0; exact .other hz))
        (fun z hz => hApp z (by subst ho0; exact .other hz))
      rw [den, den, denArms_eq, denArms_eq, hA, ho]
termination_by e => sizeOf e
decreasing_by all_goals (subst_vars; simp_wf; omega)

end Manyanlib.Ref.Spec.Model
