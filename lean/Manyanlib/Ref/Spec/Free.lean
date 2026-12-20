import Manyanlib.Ref.Spec.Rename
import Manyanlib.Ref.Spec.Instance

/-!
# Unbound names

A name no scope binds means `M.free x`, as a variable does. A scope that
binds it to `M.free x` gives each expression the same meaning, where the
expression never applies it to arguments (`den_agreeF`).
-/

namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref

variable {U : Type _} {M : Model U}

/-- `e` applies `x` to arguments somewhere, as `Mentions` finds it but not
as a bare name. -/
inductive Applies (x : _root_.String) : Expr → Prop
  | op {args : List Expr} : Applies x (.op x args)
  | arg {o : _root_.String} {args : List Expr} {a : Expr} : a ∈ args → Applies x a → Applies x (.op o args)
  | bindSet {b y s body} : Applies x s → Applies x (.bind b y s body)
  | bindBody {b y s body} : Applies x body → Applies x (.bind b y s body)
  | letDef {y ps d body} : Applies x d → Applies x (.letIn y ps d body)
  | letBody {y ps d body} : Applies x body → Applies x (.letIn y ps d body)
  | field {fs : List (_root_.String × Expr)} {fe} : fe ∈ fs → Applies x fe.2 → Applies x (.record fs)
  | fieldSet {fs : List (_root_.String × Expr)} {fe} : fe ∈ fs → Applies x fe.2 → Applies x (.recordSet fs)
  | exceptFcn {f us} : Applies x f → Applies x (.except f us)
  | exceptKey {f} {us : List (List Expr × Expr)} {q k} : q ∈ us → k ∈ q.1 → Applies x k → Applies x (.except f us)
  | exceptVal {f} {us : List (List Expr × Expr)} {q} : q ∈ us → Applies x q.2 → Applies x (.except f us)
  | guard {arms : List (Expr × Expr)} {other a} : a ∈ arms → Applies x a.1 → Applies x (.case arms other)
  | arm {arms : List (Expr × Expr)} {other a} : a ∈ arms → Applies x a.2 → Applies x (.case arms other)
  | other {arms o} : Applies x o → Applies x (.case arms (some o))
  | lamBody {ps e} : Applies x e → Applies x (.lambda ps e)

variable (M) in
/-- Scopes that look up alike each name `e` mentions, but a name of `S`
that `ρ` does not bind and `ρ'` binds to its free reading, and `e` never
applies. -/
def AgreeF (S : _root_.String → Prop) (ρ ρ' : Scope U) (e : Expr) : Prop :=
  ∀ x, Mentions x e → ρ.lookup x = ρ'.lookup x ∨
    (S x ∧ ρ.lookup x = none ∧ ρ'.lookup x = some (.exp (M.free x)) ∧ ¬ Applies x e)

theorem AgreeF.sub {S : _root_.String → Prop} {ρ ρ' : Scope U} {e e' : Expr} (a : AgreeF M S ρ ρ' e)
    (hm : ∀ x, Mentions x e' → Mentions x e) (ha : ∀ x, Applies x e' → Applies x e) : AgreeF M S ρ ρ' e' :=
  fun x hx => (a x (hm x hx)).imp id fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, fun h => h4 (ha x h)⟩

/-- Alike beneath the same bindings `l`. -/
theorem AgreeF.unders {S : _root_.String → Prop} {ρ ρ' : Scope U} {e : Expr} (l : Scope U)
    (a : ∀ x, Mentions x e → x ∉ l.map (·.1) → ρ.lookup x = ρ'.lookup x ∨
      (S x ∧ ρ.lookup x = none ∧ ρ'.lookup x = some (.exp (M.free x)) ∧ ¬ Applies x e)) :
    AgreeF M S (l ++ ρ) (l ++ ρ') e := fun x hx => by
  by_cases hl : x ∈ l.map (·.1)
  · exact .inl (by rw [lookup_app_mem hl, lookup_app_mem hl])
  · rw [lookup_app_not hl, lookup_app_not hl]; exact a x hx hl

/-- `denArgs` alike where the arguments mean alike, each name looked up
alike or bound to no operator on either side, and a `LAMBDA`'s body means
alike of any arguments. -/
theorem denArgs_congrF {ρ ρ' : Scope U} : ∀ {args : List Expr}, (∀ a ∈ args, M.den ρ a = M.den ρ' a) →
    (∀ g, .name g ∈ args → ρ.lookup g = ρ'.lookup g ∨
      (ρ.lookup g = none ∧ ρ'.lookup g = some (.exp (M.free g)))) →
    (∀ ps b, .lambda ps b ∈ args → ∀ es : List (Exp U),
      M.den (M.bindParams ps (es.map .exp) ++ ρ) b = M.den (M.bindParams ps (es.map .exp) ++ ρ') b) →
    M.denArgs ρ args = M.denArgs ρ' args
  | [], _, _, _ => by rw [denArgs, denArgs]
  | a :: args, hd, hl, hb => by
    have ih := denArgs_congrF (args := args) (fun b hb => hd b (.tail _ hb))
      (fun g hg => hl g (.tail _ hg)) (fun ps b hm => hb ps b (.tail _ hm))
    have e1 := hd a (.head _)
    cases a with
    | name g =>
      rcases hl g (.head _) with h | ⟨h1, h2⟩
      · simp only [denArgs, h, ih, e1]
      · simp only [denArgs, h1, h2, ih, e1]
    | lambda ps b =>
      have := hb ps b (.head _)
      simp only [denArgs, ih, this]
    | _ => simp only [denArgs, ih, e1]

/-- `den` alike of scopes `AgreeF` relates, `SelectSeq` not of `S`. -/
theorem den_agreeF {S : _root_.String → Prop} (hS : ¬ S "SelectSeq") :
    ∀ (e : Expr) {ρ ρ' : Scope U}, AgreeF M S ρ ρ' e → M.den ρ e = M.den ρ' e
  | .bool _, _, _, _ | .int _, _, _, _ | .str _, _, _, _ => rfl
  | .lambda .., _, _, _ => by rw [den, den]
  | .name x, ρ, ρ', a => by
    rcases a x .name with h | ⟨-, h1, h2, -⟩
    · rw [den, den, h]
    · rw [den, den, h1, h2]
  | .op o args, ρ, ρ', a => by
    have ho : ρ.lookup o = ρ'.lookup o := (a o .op).resolve_right fun ⟨_, _, _, h⟩ => h .op
    have hd : ∀ e ∈ args, M.den ρ e = M.den ρ' e := fun e he =>
      have := List.sizeOf_lt_of_mem he
      den_agreeF hS e (a.sub (fun x hx => .arg he hx) fun x hx => .arg he hx)
    have hb : ∀ ps b, .lambda ps b ∈ args → ∀ es : List (Exp U),
        M.den (M.bindParams ps (es.map .exp) ++ ρ) b = M.den (M.bindParams ps (es.map .exp) ++ ρ') b := fun ps b hm es =>
      have : sizeOf b < sizeOf (Expr.lambda ps b) := by simp; omega
      have := List.sizeOf_lt_of_mem hm
      den_agreeF hS b (AgreeF.unders _ fun x hx _ => (a x (.arg hm (.lamBody hx))).imp id
        fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, fun h => h4 (.arg hm (.lamBody h))⟩)
    have hl : ∀ g, .name g ∈ args → ρ.lookup g = ρ'.lookup g ∨
        (ρ.lookup g = none ∧ ρ'.lookup g = some (.exp (M.free g))) := fun g hg =>
      (a g (.arg hg .name)).imp id fun ⟨_, h2, h3, _⟩ => ⟨h2, h3⟩
    rw [den, den, ho, denArgs_congrF hd hl hb, denList_eq, denList_eq, List.map_congr_left hd]
  | .bind b y s body, ρ, ρ', a => by
    have hS' := den_agreeF hS s (a.sub (fun x hx => .bindSet hx) fun x hx => .bindSet hx)
    have hB : ∀ (u : U), M.den ((y, .exp fun _ => u) :: ρ) body = M.den ((y, .exp fun _ => u) :: ρ') body :=
      fun u => den_agreeF hS body (AgreeF.unders [(y, _)] fun x hx hn =>
        (a x (.bindBody (by simpa using hn) hx)).imp id fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, fun h => h4 (.bindBody h)⟩)
    have hR : ∀ (F u : U), M.den ((y, .exp fun _ => u) :: ("$self", .exp fun _ => F) :: ρ) body =
        M.den ((y, .exp fun _ => u) :: ("$self", .exp fun _ => F) :: ρ') body := fun F u =>
      den_agreeF hS body (AgreeF.unders [(y, _), ("$self", _)] fun x hx hn =>
        (a x (.bindBody (by simp at hn; exact hn.1) hx)).imp id
          fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, fun h => h4 (.bindBody h)⟩)
    cases b
    case select =>
      have hsel : ρ.lookup "SelectSeq" = ρ'.lookup "SelectSeq" :=
        (a _ (.select rfl)).resolve_right fun ⟨h, _⟩ => hS h
      rw [den, den]; simp only [hS', hB, hsel]
    all_goals
      by_cases hs : s = .name "$any"
      · subst hs
        conv => lhs; rw [den]
        conv => rhs; rw [den]
        simp only [hB, hS', hR]
      · rw [den, den] <;> first | exact hs | simp only [hS', hB, hR]
  | .record fs, ρ, ρ', a => by
    have hF : fs.map (M.den ρ ·.2) = fs.map (M.den ρ' ·.2) := List.map_congr_left fun (fe : _root_.String × Expr) hfe =>
      have : sizeOf fe.2 < sizeOf fe := by cases fe; simp; omega
      have := List.sizeOf_lt_of_mem hfe
      den_agreeF hS fe.2 (a.sub (fun x hx => .field hfe hx) fun x hx => .field hfe hx)
    rw [den, den, denFields_eq, denFields_eq, hF]
  | .recordSet fs, ρ, ρ', a => by
    have hF : fs.map (M.den ρ ·.2) = fs.map (M.den ρ' ·.2) := List.map_congr_left fun (fe : _root_.String × Expr) hfe =>
      have : sizeOf fe.2 < sizeOf fe := by cases fe; simp; omega
      have := List.sizeOf_lt_of_mem hfe
      den_agreeF hS fe.2 (a.sub (fun x hx => .fieldSet hfe hx) fun x hx => .fieldSet hfe hx)
    rw [den, den, denFields_eq, denFields_eq, hF]
  | .except f us, ρ, ρ', a => by
    rw [den, den, denUpdates_eq, denUpdates_eq,
      den_agreeF hS f (a.sub (fun x hx => .exceptFcn hx) fun x hx => .exceptFcn hx)]
    congr 1; funext m; congr 1
    refine List.map_congr_left fun q hq => ?_
    have h1 : sizeOf q.1 < sizeOf q := by cases q; simp; omega
    have h2 : sizeOf q.2 < sizeOf q := by cases q; simp; omega
    have h3 := List.sizeOf_lt_of_mem hq
    rw [List.map_congr_left fun k hk => have h4 := List.sizeOf_lt_of_mem hk
      den_agreeF hS k (a.sub (fun x hx => .exceptKey hq hk hx) fun x hx => .exceptKey hq hk hx)]
    congr 1; funext old
    exact den_agreeF hS q.2 (AgreeF.unders [("@", _)] fun x hx _ => (a x (.exceptVal hq hx)).imp id
      fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, fun h => h4 (.exceptVal hq h)⟩)
  | .letIn y ps d body, ρ, ρ', a => by
    have hB : ∀ m : Meaning U, M.den ((y, m) :: ρ) body = M.den ((y, m) :: ρ') body := fun m =>
      den_agreeF hS body (AgreeF.unders [(y, _)] fun x hx hn =>
        (a x (.letBody (by simpa using hn) hx)).imp id fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, fun h => h4 (.letBody h)⟩)
    have hD : ∀ l : Scope U, M.den (l ++ ρ) d = M.den (l ++ ρ') d := fun l =>
      den_agreeF hS d (AgreeF.unders l fun x hx _ => (a x (.letDef hx)).imp id
        fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, fun h => h4 (.letDef h)⟩)
    have hD0 := hD []
    simp only [List.nil_append] at hD0
    rw [den, den]; simp only [hB, hD, hD0]
  | .case arms other, ρ, ρ', a => by
    have hA := List.map_congr_left (l := arms) (f := fun q => (M.den ρ q.1, M.den ρ q.2))
      (g := fun q => (M.den ρ' q.1, M.den ρ' q.2)) fun q hq => by
        have h1 : sizeOf q.1 < sizeOf q := by cases q; simp; omega
        have h2 : sizeOf q.2 < sizeOf q := by cases q; simp; omega
        have := List.sizeOf_lt_of_mem hq
        rw [den_agreeF hS q.1 (a.sub (fun x hx => .guard hq hx) fun x hx => .guard hq hx),
          den_agreeF hS q.2 (a.sub (fun x hx => .arm hq hx) fun x hx => .arm hq hx)]
    cases other with
    | none => rw [den, den, denArms_eq, denArms_eq, hA]
    | some o => rw [den, den, denArms_eq, denArms_eq, hA,
        den_agreeF hS o (a.sub (fun x hx => .other hx) fun x hx => .other hx)]
termination_by e => sizeOf e
decreasing_by all_goals first | (simp_wf; omega) | (decreasing_tactic <;> omega)

variable (M) in
/-- Scopes alike at each name, but names of `S` that `ρ` does not bind and
`ρ'` binds to their free reading. -/
def RelF (S : _root_.String → Prop) (ρ ρ' : Scope U) : Prop :=
  ∀ x, ρ.lookup x = ρ'.lookup x ∨ (S x ∧ ρ.lookup x = none ∧ ρ'.lookup x = some (.exp (M.free x)))

theorem RelF.agreeF {S : _root_.String → Prop} {ρ ρ' : Scope U} (h : RelF M S ρ ρ') {e : Expr}
    (he : ∀ x, S x → ¬ Applies x e) : AgreeF M S ρ ρ' e := fun x _ =>
  (h x).imp id fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3, he x h1⟩

theorem RelF.cons {S : _root_.String → Prop} {ρ ρ' : Scope U} (h : RelF M S ρ ρ') (x : _root_.String) (m : Meaning U) :
    RelF M S ((x, m) :: ρ) ((x, m) :: ρ') := fun y => by
  simp only [List.lookup]
  split
  · exact .inl rfl
  · exact h y

/-- Definitions none of which applies a name of `S` mean alike over scopes
`RelF` relates, and keep them so related. -/
theorem scopeOf_relF {S : _root_.String → Prop} (hS : ¬ S "SelectSeq") :
    ∀ {defs : List (_root_.String × List _root_.String × Expr)} {ρ ρ' : Scope U},
      (∀ q ∈ defs, ∀ x, S x → ¬ Applies x q.2.2) → RelF M S ρ ρ' → RelF M S (M.scopeOf ρ defs) (M.scopeOf ρ' defs)
  | [], _, _, _, h => h
  | (x, ps, d) :: defs, ρ, ρ', hd, h => by
    rw [scopeOf_cons, scopeOf_cons]
    refine scopeOf_relF hS (fun q hq => hd q (.tail _ hq)) ?_
    have hna : ∀ y, S y → ¬ Applies y d := hd _ (.head _)
    have hden : ∀ l : Scope U, M.den (l ++ ρ) d = M.den (l ++ ρ') d := fun l =>
      den_agreeF hS d (AgreeF.unders l fun y _ _ => (h y).imp id fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3, hna y h1⟩)
    have hm : M.meaningOf ρ x ps d = M.meaningOf ρ' x ps d := by
      unfold meaningOf
      split
      · simpa using hden []
      · congr 1
        exact M.opOf_ext fun G as => by
          have := hden (M.bindParams ps as ++ [(x, .op G)])
          simp only [List.append_assoc, List.singleton_append] at this; exact this
    rw [hm]
    exact h.cons x _

omit M in
/-- The names `e` applies to arguments. -/
def opNames : Expr → List _root_.String
  | .bool _ | .int _ | .str _ | .name _ => []
  | .lambda _ e => opNames e
  | .op o args => o :: args.attach.flatMap fun ⟨a, _⟩ => opNames a
  | .bind _ _ s body => opNames s ++ opNames body
  | .letIn _ _ d body => opNames d ++ opNames body
  | .record fs => fs.attach.flatMap fun ⟨fe, _⟩ => opNames fe.2
  | .recordSet fs => fs.attach.flatMap fun ⟨fe, _⟩ => opNames fe.2
  | .except f us => opNames f ++
      us.attach.flatMap fun ⟨q, _⟩ => (q.1.attach.flatMap fun ⟨k, _⟩ => opNames k) ++ opNames q.2
  | .case arms other => (arms.attach.flatMap fun ⟨a, _⟩ => opNames a.1 ++ opNames a.2) ++
      match other with
      | some o => opNames o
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
theorem applies_opNames {x : _root_.String} {e : Expr} (h : Applies x e) : x ∈ opNames e := by
  induction h with
  | op => unfold opNames; simp
  | arg ha _ ih => unfold opNames; simp only [List.mem_cons, List.mem_flatMap]; exact .inr ⟨⟨_, ha⟩, by simp, ih⟩
  | bindSet _ ih => unfold opNames; simp [ih]
  | bindBody _ ih => unfold opNames; simp [ih]
  | letDef _ ih => unfold opNames; simp [ih]
  | letBody _ ih => unfold opNames; simp [ih]
  | field hm _ ih => unfold opNames; simp only [List.mem_flatMap]; exact ⟨⟨_, hm⟩, by simp, ih⟩
  | fieldSet hm _ ih => unfold opNames; simp only [List.mem_flatMap]; exact ⟨⟨_, hm⟩, by simp, ih⟩
  | exceptFcn _ ih => unfold opNames; simp [ih]
  | exceptKey hq hk _ ih =>
    unfold opNames; simp only [List.mem_append, List.mem_flatMap]
    exact .inr ⟨⟨_, hq⟩, by simp, .inl ⟨⟨_, hk⟩, by simp, ih⟩⟩
  | exceptVal hq _ ih =>
    unfold opNames; simp only [List.mem_append, List.mem_flatMap]; exact .inr ⟨⟨_, hq⟩, by simp, .inr ih⟩
  | @guard arms other a ha _ ih =>
    have hA : x ∈ arms.attach.flatMap fun ⟨a, _⟩ => opNames a.1 ++ opNames a.2 := by
      simp only [List.mem_flatMap]; exact ⟨⟨_, ha⟩, by simp, by simp [ih]⟩
    cases other <;> (unfold opNames; exact List.mem_append_left _ hA)
  | @arm arms other a ha _ ih =>
    have hA : x ∈ arms.attach.flatMap fun ⟨a, _⟩ => opNames a.1 ++ opNames a.2 := by
      simp only [List.mem_flatMap]; exact ⟨⟨_, ha⟩, by simp, by simp [ih]⟩
    cases other <;> (unfold opNames; exact List.mem_append_left _ hA)
  | other _ ih => unfold opNames; simp [ih]
  | lamBody _ ih => unfold opNames; simp [ih]

/-- An argument means alike over scopes `RelF` relates where it applies
no name of `S`. -/
theorem argMeaning_relF {S : _root_.String → Prop} (hS : ¬ S "SelectSeq") {ρ ρ' : Scope U} (h : RelF M S ρ ρ')
    {e : Expr} (he : ∀ x, S x → ¬ Applies x e) : M.argMeaning ρ e = M.argMeaning ρ' e := by
  have hden : ∀ l : Scope U, M.den (l ++ ρ) e = M.den (l ++ ρ') e := fun l =>
    den_agreeF hS e (AgreeF.unders l fun y _ _ => (h y).imp id fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3, he y h1⟩)
  have hargs : M.denArgs ρ [e] = M.denArgs ρ' [e] := by
    refine denArgs_congrF (fun a ha => ?_) (fun g hg => ?_) (fun ps b hm es => ?_)
    · rw [List.mem_singleton.1 ha]; simpa using hden []
    · exact (h g).imp id fun ⟨_, h2, h3⟩ => ⟨h2, h3⟩
    · rw [← List.mem_singleton.1 hm] at he
      exact den_agreeF hS b (AgreeF.unders _ fun y _ _ => (h y).imp id
        fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3, fun ha => he y h1 (.lamBody ha)⟩)
  unfold argMeaning
  rw [hargs]
  split <;> first | rfl | (congr 1; simpa using hden [])

/-- A definition that applies no name of `S` means alike over scopes
`RelF` relates. -/
theorem plainMeaning_relF {S : _root_.String → Prop} (hS : ¬ S "SelectSeq") {ρ ρ' : Scope U} (h : RelF M S ρ ρ')
    {ps : List _root_.String} {d : Expr} (he : ∀ x, S x → ¬ Applies x d) : M.plainMeaning ρ ps d = M.plainMeaning ρ' ps d := by
  have hden : ∀ l : Scope U, M.den (l ++ ρ) d = M.den (l ++ ρ') d := fun l =>
    den_agreeF hS d (AgreeF.unders l fun y _ _ => (h y).imp id fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3, he y h1⟩)
  unfold plainMeaning
  split
  · simpa using congrArg Meaning.exp (hden [])
  · exact congrArg Meaning.op (funext fun as => hden _)

end Manyanlib.Ref.Spec.Model
