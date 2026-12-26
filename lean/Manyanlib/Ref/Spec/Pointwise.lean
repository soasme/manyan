import Manyanlib.Ref.Spec.Correct
import Manyanlib.Ref.Spec.Induction

/-!
# An operator that reads its arguments where it is applied

An operator `D(ps) == body` whose body does not prime (no `'`, `ENABLED`,
`UNCHANGED`, `[A]_v`, nor a temporal operator), and applies only operators
that are alike, reads each argument only at the moment it is applied at:
arguments that mean the same there give the same value (`plainMeaning_pointwise`).
It reads of the moment only its state variables (`PwScope.agree`): the same
value at two moments of one state, and, where the body reads no variable
(`GCD`), at any two (`PwScope.val`). `pw?` checks the body, so that `kdecide`
can (`PwScope.op`).
-/
namespace Manyanlib.Ref.Spec
variable {U : Type _}

/-- Arguments that mean the same at the moments `m` and `m'`: expressions of
the same value there, operators of the same value of arguments that are alike. -/
def ArgAt (m m' : Moment U) : Arg U → Arg U → Prop
  | .exp e, .exp e' => e m = e' m'
  | .op f, .op f' => ∀ es es', es.map (· m) = es'.map (· m') → f es m = f' es' m'
  | _, _ => False

/-- Lists of the same length, each of the first related by `R` to that of the second. -/
@[reducible] def All2 {α : Type _} (R : α → α → Prop) : List α → List α → Prop
  | [], [] => True
  | a :: as, a' :: as' => R a a' ∧ All2 R as as'
  | _, _ => False

/-- Each argument of one list means the same at `m` and `m'` as that of the other. -/
abbrev ArgsAt (m m' : Moment U) : List (Arg U) → List (Arg U) → Prop := All2 (ArgAt m m')

/-- Meanings that are the same at `m` and `m'`: an expression's value, an operator's
of arguments that mean the same. -/
def MeanAt (m m' : Moment U) : Meaning U → Meaning U → Prop
  | .exp e, .exp e' => e m = e' m'
  | .op f, .op f' => ∀ as as', ArgsAt m m' as as' → f as m = f' as' m'
  | _, _ => False

/-- What two scopes give a name is the same at `m` and `m'`, or nothing. -/
def LookAt (m m' : Moment U) : Option (Meaning U) → Option (Meaning U) → Prop
  | none, none => True
  | some a, some b => MeanAt m m' a b
  | _, _ => False

/-- Scopes that give each name of `G` a meaning that is the same at `m` and `m'`, and
nothing for a name neither `G` nor `B` has: the names of a module, which `G` is some of. -/
def ScopeAt (m m' : Moment U) (B G : List _root_.String) (ρ ρ' : Scope U) : Prop :=
  (∀ x, G.contains x = true → ∃ a a', ρ.lookup x = some a ∧ ρ'.lookup x = some a' ∧ MeanAt m m' a a') ∧
  ∀ x, G.contains x = false → B.contains x = false → ρ.lookup x = none ∧ ρ'.lookup x = none

/-- The operators of actions and of time, which read other moments. -/
def pwBan : List _root_.String := Model.actOps ++ ["[]", "<>", "~>", "WF_", "SF_"]

/-- The names that have one meaning at every moment. -/
def stdNames : List _root_.String := ["Nat", "Int", "BOOLEAN", "STRING"]

/-- A name of `G`, or one `B` does not have and the moments may differ at (`fr`:
none, any; some `l`, those of `l`). -/
def pwFree (B G : List _root_.String) (fr : Option (List _root_.String)) (x : _root_.String) : Bool :=
  G.contains x || (!B.contains x && match fr with | none => true | some l => l.contains x)

/-- `e` reads each name of `G`, and each variable `fr` has, no other: it applies no
operator of actions or time, and the others that it names are `G`'s or none of `B`'s. -/
def pw? (B : List _root_.String) (fr : Option (List _root_.String)) (G : List _root_.String) : Expr → Bool
  | .bool _ | .int _ | .str _ => true
  | .name x => pwFree B G fr x
  | .op o args => !pwBan.contains o && (G.contains o || !B.contains o) && args.attach.all fun ⟨a, _⟩ => pw? B fr G a
  | .bind b y s body => b != .select && pw? B fr G s && pw? B fr (y :: if b == .recfcn then "$self" :: G else G) body
  | .lambda ps body => pw? B fr (ps ++ G) body
  | .record fs => fs.attach.all fun ⟨fe, _⟩ => pw? B fr G fe.2
  | .recordSet fs => fs.attach.all fun ⟨fe, _⟩ => pw? B fr G fe.2
  | .except f us => pw? B fr G f &&
      us.attach.all fun ⟨q, _⟩ => (q.1.attach.all fun ⟨k, _⟩ => pw? B fr G k) && pw? B fr ("@" :: G) q.2
  | .letIn y ps d body => pw? B fr (ps ++ G) d && pw? B fr (y :: G) body
  | .case arms other => (arms.attach.all fun ⟨a, _⟩ => pw? B fr G a.1 && pw? B fr G a.2) &&
      match other with
      | some o => pw? B fr G o
      | none => true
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

theorem All2.length_eq {α : Type _} {R : α → α → Prop} : ∀ {l l' : List α}, All2 R l l' → l.length = l'.length
  | [], [], _ => rfl
  | _ :: l, _ :: l', h => by simp [All2.length_eq (l := l) (l' := l') h.2]

theorem All2.append {α : Type _} {R : α → α → Prop} : ∀ {l l' k k' : List α}, All2 R l l' → All2 R k k' →
    All2 R (l ++ k) (l' ++ k')
  | [], [], _, _, _, h => h
  | _ :: _, _ :: _, _, _, h, hk => ⟨h.1, All2.append h.2 hk⟩

theorem All2.replicate {α : Type _} {R : α → α → Prop} {a : α} (h : R a a) : ∀ n, All2 R (List.replicate n a) (List.replicate n a)
  | 0 => trivial
  | n + 1 => ⟨h, All2.replicate h n⟩

theorem All2.map {α β : Type _} {R : α → α → Prop} {S : β → β → Prop} {f : α → β} (hf : ∀ a a', R a a' → S (f a) (f a')) :
    ∀ {l l' : List α}, All2 R l l' → All2 S (l.map f) (l'.map f)
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => ⟨hf _ _ h.1, All2.map hf h.2⟩

/-- Each name of a scope's `G` or not `B`'s, looked up alike. -/
theorem ScopeAt.look {m m' : Moment U} {B G : List _root_.String} {ρ ρ' : Scope U} (h : ScopeAt m m' B G ρ ρ')
    {x : _root_.String} (hx : (G.contains x || !B.contains x) = true) : LookAt m m' (ρ.lookup x) (ρ'.lookup x) := by
  by_cases hg : G.contains x = true
  · obtain ⟨a, a', h1, h2, h3⟩ := h.1 x hg
    rw [h1, h2]; exact h3
  · have hg' : G.contains x = false := by simpa using hg
    have hb : B.contains x = false := by
      rw [hg'] at hx; cases hb : B.contains x <;> simp_all
    rw [(h.2 x hg' hb).1, (h.2 x hg' hb).2]; trivial

namespace Model
variable {M : Model U} {m m' : Moment U} {B G : List _root_.String} {ρ ρ' : Scope U}

theorem ScopeAt.cons {y : _root_.String} {μ μ' : Meaning U} (h : ScopeAt m m' B G ρ ρ') (hμ : MeanAt m m' μ μ') :
    ScopeAt m m' B (y :: G) ((y, μ) :: ρ) ((y, μ') :: ρ') := by
  refine ⟨fun x hx => ?_, fun x hg hb => ?_⟩
  · simp only [List.lookup]
    by_cases e : x = y
    · subst e; exact ⟨μ, μ', by simp, by simp, hμ⟩
    · rw [beq_false_of_ne e]
      exact h.1 x (by simpa [e] using hx)
  · have e : x ≠ y := fun e => by simp [e] at hg
    simp only [List.lookup, beq_false_of_ne e]
    exact h.2 x (by simpa [e] using hg) hb

/-- The arguments' expressions agree where the arguments do. -/
theorem toExp_at : ∀ {as as' : List (Arg U)}, ArgsAt m m' as as' →
    (as.map (Arg.toExp M)).map (· m) = (as'.map (Arg.toExp M)).map (· m')
  | [], [], _ => rfl
  | a :: as, a' :: as', h => by
    simp only [List.map_cons, List.cons.injEq]
    refine ⟨?_, toExp_at h.2⟩
    obtain ⟨ha, _⟩ := h
    cases a <;> cases a' <;> first | exact ha | rfl | exact ha.elim

theorem exp_at : ∀ {es es' : List (Exp U)}, es.map (· m) = es'.map (· m') →
    ArgsAt m m' (es.map .exp) (es'.map .exp)
  | [], [], _ => trivial
  | e :: es, e' :: es', h => by
    simp only [List.map_cons, List.cons.injEq] at h
    exact ⟨h.1, exp_at h.2⟩
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- Parameters bound to meanings that are the same at `m` and `m'`: names they bind are looked up alike. -/
theorem lookup_zip_at {ps : List _root_.String} {x : _root_.String} (hx : x ∈ ps) :
    ∀ {bs bs' : List (Meaning U)}, All2 (MeanAt m m') bs bs' → ps.length ≤ bs.length →
      ∃ a a', (ps.zip bs).lookup x = some a ∧ (ps.zip bs').lookup x = some a' ∧ MeanAt m m' a a' := by
  induction ps with
  | nil => cases hx
  | cons p ps ih =>
    intro bs bs' h hl
    cases bs with
    | nil => simp at hl
    | cons b bs =>
      cases bs' with
      | nil => exact h.elim
      | cons b' bs' =>
        simp only [List.zip_cons_cons, List.lookup]
        by_cases e : x = p
        · subst e; rw [beq_self_eq_true]; exact ⟨b, b', rfl, rfl, h.1⟩
        · rw [beq_false_of_ne e]
          exact ih ((List.mem_cons.1 hx).resolve_left e) h.2 (by simpa using hl)

/-- What a parameter means, bound to this argument (`bindParams`). -/
def paramMeaning (M : Model U) : Arg U → Meaning U
  | .exp e => .exp e
  | .op f => .op fun bs => f (bs.map (Arg.toExp M))

theorem MeanAt.conv {a a' : Arg U} (h : ArgAt m m' a a') : MeanAt m m' (paramMeaning M a) (paramMeaning M a') := by
  cases a <;> cases a' <;> first | exact h.elim | exact h | skip
  intro as as' has
  exact h _ _ (toExp_at has)

/-- Parameters bound to arguments that mean the same, above scopes that look up alike, look up alike. -/
theorem ScopeAt.params (hρ : ScopeAt m m' B G ρ ρ') {as as' : List (Arg U)} (h : ArgsAt m m' as as')
    (ps : List _root_.String) : ScopeAt m m' B (ps ++ G) (M.bindParams ps as ++ ρ) (M.bindParams ps as' ++ ρ') := by
  refine ⟨fun x hx => ?_, fun x hg hb => ?_⟩
  · rw [List.lookup_append, List.lookup_append]
    by_cases hxp : x ∈ ps
    · have hpad : ArgsAt m m' (as ++ List.replicate (ps.length - as.length) (Arg.exp fun _ => M.default))
          (as' ++ List.replicate (ps.length - as'.length) (Arg.exp fun _ => M.default)) := by
        rw [← h.length_eq]
        exact h.append (All2.replicate (by exact (rfl : M.default = M.default)) _)
      have hmap := hpad.map (S := MeanAt m m') (f := paramMeaning M) fun _ _ ha => MeanAt.conv ha
      have := lookup_zip_at hxp hmap (by simp only [List.length_map, List.length_append, List.length_replicate]; omega)
      obtain ⟨a, a', h1, h2, h3⟩ := this
      have e1 : M.bindParams ps as = ps.zip (List.map (paramMeaning M)
          (as ++ List.replicate (ps.length - as.length) (Arg.exp fun _ => M.default))) := rfl
      have e2 : M.bindParams ps as' = ps.zip (List.map (paramMeaning M)
          (as' ++ List.replicate (ps.length - as'.length) (Arg.exp fun _ => M.default))) := rfl
      rw [e1, e2, h1, h2]
      exact ⟨a, a', rfl, rfl, h3⟩
    · unfold bindParams
      rw [lookup_zip_none hxp, lookup_zip_none hxp]
      simp only [Option.none_or]
      refine hρ.1 x ?_
      simp only [List.contains_append, Bool.or_eq_true] at hx
      exact hx.resolve_left fun h => hxp (List.contains_iff_mem.1 h)
  · simp only [List.contains_append, Bool.or_eq_false_iff] at hg
    have hxp : x ∉ ps := fun hm => by rw [List.contains_iff_mem.2 hm] at hg; cases hg.1
    rw [List.lookup_append, List.lookup_append]
    unfold bindParams
    rw [lookup_zip_none hxp, lookup_zip_none hxp]
    simp only [Option.none_or]
    exact hρ.2 x hg.2 hb

/-- `denArgs` of the same arguments gives arguments that mean the same at `m` and `m'`, where each means the same,
each operator's name is looked up alike, and each `LAMBDA`'s body means the same of arguments that do. -/
theorem denArgs_at : ∀ {args : List Expr}, (∀ a ∈ args, M.den ρ a m = M.den ρ' a m') →
    (∀ g, .name g ∈ args → LookAt m m' (ρ.lookup g) (ρ'.lookup g)) →
    (∀ ps b, .lambda ps b ∈ args → ∀ es es' : List (Exp U), es.map (· m) = es'.map (· m') →
      M.den (M.bindParams ps (es.map .exp) ++ ρ) b m = M.den (M.bindParams ps (es'.map .exp) ++ ρ') b m') →
    ArgsAt m m' (M.denArgs ρ args) (M.denArgs ρ' args)
  | [], _, _, _ => by rw [denArgs, denArgs]; trivial
  | a :: args, hd, hl, hb => by
    have ih := denArgs_at (args := args) (fun b hb => hd b (.tail _ hb)) (fun g hg => hl g (.tail _ hg))
      (fun ps b hm => hb ps b (.tail _ hm))
    have e1 := hd a (.head _)
    cases a with
    | name g =>
      have := hl g (.head _)
      rw [denArgs, denArgs]
      refine ⟨?_, ih⟩
      cases h1 : ρ.lookup g with
      | none =>
        cases h2 : ρ'.lookup g with
        | none => exact e1
        | some _ => rw [h1, h2] at this; exact this.elim
      | some μ =>
        cases h2 : ρ'.lookup g with
        | none => rw [h1, h2] at this; exact this.elim
        | some μ' =>
          rw [h1, h2] at this
          cases μ with
          | exp e =>
            cases μ' with
            | exp e' => exact e1
            | op f' => exact this.elim
          | op f =>
            cases μ' with
            | exp e' => exact this.elim
            | op f' =>
              intro es es' hes
              exact this _ _ (exp_at hes)
    | lambda ps b =>
      rw [denArgs, denArgs]
      exact ⟨fun es es' hes => hb ps b (.head _) es es' hes, ih⟩
    | _ => exact ⟨e1, ih⟩

/-- `[f EXCEPT ...]` means the same where `f`, each key and each update's value do. -/
theorem except_at {f : Expr} {us : List (List Expr × Expr)} (hf : M.den ρ f m = M.den ρ' f m')
    (hk : ∀ q ∈ us, ∀ k ∈ q.1, M.den ρ k m = M.den ρ' k m')
    (hv : ∀ q ∈ us, ∀ u : U, M.den (("@", .exp fun _ => u) :: ρ) q.2 m = M.den (("@", .exp fun _ => u) :: ρ') q.2 m') :
    M.den ρ (.except f us) m = M.den ρ' (.except f us) m' := by
  rw [den, den, denUpdates_eq, denUpdates_eq]
  dsimp only
  rw [hf, List.foldl_map, List.foldl_map]
  generalize M.den ρ' f m' = v
  induction us generalizing v with
  | nil => rfl
  | cons q us ih =>
    simp only [List.foldl_cons]
    have hq : (q.1.map (M.den ρ)).map (· m) = (q.1.map (M.den ρ')).map (· m') := by
      simp only [List.map_map]
      exact List.map_congr_left fun k hk' => hk q (.head _) k hk'
    have : (fun u => M.den (("@", Meaning.exp fun _ => u) :: ρ) q.2 m) =
        fun u => M.den (("@", Meaning.exp fun _ => u) :: ρ') q.2 m' := funext fun u => hv q (.head _) u
    rw [hq]
    exact ih (fun q hq => hk q (.tail _ hq)) (fun q hq => hv q (.tail _ hq)) _ |>.trans (by rw [this])

/-- Two moments where the names `fr` has mean the same. -/
def FreeAgree (M : Model U) (fr : Option (List _root_.String)) (m m' : Moment U) : Prop :=
  ∀ x, (match fr with | none => true | some l => l.contains x) = true → M.free x m = M.free x m'

/-- `den` of an expression that `pw?` accepts is the same at `m` and `m'` in scopes that look up the same there,
where the variables it reads (`fr`) are the same. -/
theorem den_pointwise {fr : Option (List _root_.String)} (hfr : FreeAgree M fr m m') :
    ∀ (e : Expr) {G : List _root_.String} {ρ ρ' : Scope U},
    pw? B fr G e = true → ScopeAt m m' B G ρ ρ' → M.den ρ e m = M.den ρ' e m'
  | .bool _, _, _, _, _, _ | .int _, _, _, _, _, _ | .str _, _, _, _, _, _ => rfl
  | .lambda .., _, _, _, _, _ => by rw [den, den]
  | .name x, G, ρ, ρ', h, hs => by
    rw [den, den]
    by_cases hg : G.contains x = true
    · obtain ⟨a, a', h1, h2, this⟩ := hs.1 x hg
      rw [h1, h2]
      cases a <;> cases a' <;> first | exact this.elim | exact this | rfl
    · have hg' : G.contains x = false := by simpa using hg
      simp only [pw?, pwFree, hg', Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at h
      rw [(hs.2 x hg' h.1).1, (hs.2 x hg' h.1).2]
      exact hfr x (by revert h; cases fr <;> simp)
  | .op o args, G, ρ, ρ', h, hs => by
    simp only [pw?, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_attach, forall_const,
      Subtype.forall] at h
    obtain ⟨⟨hban, hok⟩, hargs⟩ := h
    have hargs' : ∀ a ∈ args, pw? B fr G a = true := fun a ha => hargs a ha
    have hd : ∀ a ∈ args, M.den ρ a m = M.den ρ' a m' := fun a ha => by
      have := List.sizeOf_lt_of_mem ha
      exact den_pointwise hfr a (hargs' a ha) hs
    have hl : ∀ g, .name g ∈ args → LookAt m m' (ρ.lookup g) (ρ'.lookup g) := fun g hg => by
      have := hargs' _ hg
      simp only [pw?, pwFree] at this
      exact hs.look (by cases hG : G.contains g <;> simp_all)
    have hb : ∀ ps b, .lambda ps b ∈ args → ∀ es es' : List (Exp U), es.map (· m) = es'.map (· m') →
        M.den (M.bindParams ps (es.map .exp) ++ ρ) b m = M.den (M.bindParams ps (es'.map .exp) ++ ρ') b m' :=
      fun ps b hm es es' hes => by
        have : sizeOf b < sizeOf (Expr.lambda ps b) := by simp; omega
        have := List.sizeOf_lt_of_mem hm
        exact den_pointwise hfr b (by simpa [pw?] using hargs' _ hm) (ScopeAt.params hs (exp_at hes) ps)
    have hban' : o ∉ actOps := fun ho => by
      simp [pwBan, ho] at hban
    rw [den, den]
    by_cases hg : G.contains o = true
    · obtain ⟨a, a', h1, h2, hO⟩ := hs.1 o hg
      cases a with
      | exp e =>
        cases a' with
        | exp e' =>
          simp only [h1, h2]
          split <;> first | exact hO | rfl
        | op f' => exact hO.elim
      | op f =>
        cases a' with
        | exp e' => exact hO.elim
        | op f' =>
          simp only [h1, h2]
          exact hO _ _ (denArgs_at hd hl hb)
    · have hg' : G.contains o = false := by simpa using hg
      have hbo : B.contains o = false := by
        rw [hg'] at hok; cases hb : B.contains o <;> simp_all
      rw [(hs.2 o hg' hbo).1, (hs.2 o hg' hbo).2]
      simp only []
      rw [prim_other hban', prim_other hban', denList_eq, denList_eq]
      show M.op o (List.map (fun x => x m) (List.map (M.den ρ) args)) = M.op o (List.map (fun x => x m') (List.map (M.den ρ') args))
      rw [List.map_map, List.map_map]
      exact congrArg _ (List.map_congr_left hd)
  | .bind b y s body, G, ρ, ρ', h, hs => by
    have : sizeOf s < sizeOf (Expr.bind b y s body) := by simp; omega
    have : sizeOf body < sizeOf (Expr.bind b y s body) := by simp; omega
    cases b <;> simp (config := { decide := true }) [pw?] at h
    case recfcn =>
      have eS := den_pointwise hfr s h.1 hs
      have eR : ∀ F u : U, M.den ((y, .exp fun _ => u) :: ("$self", .exp fun _ => F) :: ρ) body m =
          M.den ((y, .exp fun _ => u) :: ("$self", .exp fun _ => F) :: ρ') body m' := fun F u =>
        den_pointwise hfr body h.2 (ScopeAt.cons (ScopeAt.cons hs (y := "$self") (μ := .exp fun _ => F)
          (μ' := .exp fun _ => F) rfl) (y := y) (μ := .exp fun _ => u) (μ' := .exp fun _ => u) rfl)
      simp only [den, eS, eR]
    all_goals
      have eS := den_pointwise hfr s h.1 hs
      have eB : ∀ u : U, M.den ((y, .exp fun _ => u) :: ρ) body m = M.den ((y, .exp fun _ => u) :: ρ') body m' :=
        fun u => den_pointwise hfr body h.2 (ScopeAt.cons hs (y := y) (μ := .exp fun _ => u) (μ' := .exp fun _ => u) rfl)
      simp only [den, eS, eB]
  | .record fs, G, ρ, ρ', h, hs => by
    simp only [pw?, List.all_eq_true, List.mem_attach, forall_const, Subtype.forall] at h
    have hF : (fs.map (M.den ρ ·.2)).map (· m) = (fs.map (M.den ρ' ·.2)).map (· m') := by
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun (fe : _root_.String × Expr) hfe => by
        have : sizeOf fe.2 < sizeOf fe := by cases fe; simp; omega
        have := List.sizeOf_lt_of_mem hfe
        exact den_pointwise hfr fe.2 (h fe hfe) hs
    rw [den, den, denFields_eq, denFields_eq]
    dsimp only
    rw [hF]
  | .recordSet fs, G, ρ, ρ', h, hs => by
    simp only [pw?, List.all_eq_true, List.mem_attach, forall_const, Subtype.forall] at h
    have hF : (fs.map (M.den ρ ·.2)).map (· m) = (fs.map (M.den ρ' ·.2)).map (· m') := by
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun (fe : _root_.String × Expr) hfe => by
        have : sizeOf fe.2 < sizeOf fe := by cases fe; simp; omega
        have := List.sizeOf_lt_of_mem hfe
        exact den_pointwise hfr fe.2 (h fe hfe) hs
    rw [den, den, denFields_eq, denFields_eq]
    dsimp only
    rw [hF]
  | .except f us, G, ρ, ρ', h, hs => by
    simp only [pw?, Bool.and_eq_true, List.all_eq_true, List.mem_attach, forall_const, Subtype.forall] at h
    have : sizeOf f < sizeOf (Expr.except f us) := by simp; omega
    refine except_at (den_pointwise hfr f h.1 hs) (fun q hq k hk => ?_) fun q hq u => ?_
    · have h1 : sizeOf q.1 < sizeOf q := by cases q; simp; omega
      have h3 := List.sizeOf_lt_of_mem hq
      have h4 := List.sizeOf_lt_of_mem hk
      exact den_pointwise hfr k ((h.2 q hq).1 k hk) hs
    · have h2 : sizeOf q.2 < sizeOf q := by cases q; simp; omega
      have h3 := List.sizeOf_lt_of_mem hq
      exact den_pointwise hfr q.2 (h.2 q hq).2
        (ScopeAt.cons hs (y := "@") (μ := .exp fun _ => u) (μ' := .exp fun _ => u) rfl)
  | .letIn y ps d body, G, ρ, ρ', h, hs => by
    simp only [pw?, Bool.and_eq_true] at h
    have : sizeOf d < sizeOf (Expr.letIn y ps d body) := by simp; omega
    have : sizeOf body < sizeOf (Expr.letIn y ps d body) := by simp; omega
    rw [den, den]
    by_cases hp : ps.isEmpty
    · have hp' : ps = [] := List.isEmpty_iff.1 hp
      subst hp'
      simp only [List.isEmpty_nil, ite_true, List.nil_append] at h ⊢
      exact den_pointwise hfr body h.2 (ScopeAt.cons hs (y := y) (μ := .exp (M.den ρ d)) (μ' := .exp (M.den ρ' d))
        (den_pointwise hfr d h.1 hs))
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      exact den_pointwise hfr body h.2 (ScopeAt.cons hs (y := y) (μ := .op fun as => M.den (M.bindParams ps as ++ ρ) d)
        (μ' := .op fun as => M.den (M.bindParams ps as ++ ρ') d) fun as as' has =>
          den_pointwise hfr d h.1 (ScopeAt.params hs has ps))
  | .case arms other, G, ρ, ρ', h, hs => by
    have hA : ∀ a ∈ arms, pw? B fr G a.1 = true ∧ pw? B fr G a.2 = true := by
      cases other <;> simp only [pw?, Bool.and_eq_true, List.all_eq_true, List.mem_attach, forall_const,
        Subtype.forall, Bool.and_true] at h <;> first | exact h | exact h.1
    have e1 : ∀ a ∈ arms, M.den ρ a.1 m = M.den ρ' a.1 m' := fun a ha => by
      have h1 : sizeOf a.1 < sizeOf a := by cases a; simp; omega
      have := List.sizeOf_lt_of_mem ha
      exact den_pointwise hfr a.1 (hA a ha).1 hs
    have e2 : ∀ a ∈ arms, M.den ρ a.2 m = M.den ρ' a.2 m' := fun a ha => by
      have h1 : sizeOf a.2 < sizeOf a := by cases a; simp; omega
      have := List.sizeOf_lt_of_mem ha
      exact den_pointwise hfr a.2 (hA a ha).2 hs
    have f1 : arms.map (fun a => M.den ρ a.1 m) = arms.map (fun a => M.den ρ' a.1 m') := List.map_congr_left e1
    have f2 : arms.map (fun a => M.den ρ a.2 m) = arms.map (fun a => M.den ρ' a.2 m') := List.map_congr_left e2
    cases other with
    | none =>
      rw [den, den, denArms_eq, denArms_eq]
      simp only [List.map_map, Function.comp_def, f1, f2]
    | some o =>
      have : sizeOf o < sizeOf (Expr.case arms (some o)) := by simp; omega
      simp only [pw?, Bool.and_eq_true] at h
      rw [den, den, denArms_eq, denArms_eq]
      simp only [List.map_map, Function.comp_def, f1, f2, den_pointwise hfr o h.2 hs]
termination_by e => sizeOf e
decreasing_by all_goals first | (simp_wf; omega) | (decreasing_tactic <;> omega)

end Model

/-- A scope whose names `P` mean the same at any two moments where the variables `fr` do, and that has nothing
for a name neither `P` nor `B` has: the operators `P` read their arguments where they are applied. -/
def PwScope (M : Model U) (fr : Option (List _root_.String)) (B P : List _root_.String) (ρ : Scope U) : Prop :=
  ∀ m m', Model.FreeAgree M fr m m' → ScopeAt m m' B P ρ ρ

/-- No name `B` does not have is one of the scope's. -/
theorem PwScope.nil {M : Model U} {fr : Option (List _root_.String)} {B : List _root_.String} {ρ : Scope U}
    (h : ∀ x, B.contains x = false → ρ.lookup x = none) : PwScope M fr B [] ρ := fun _ _ _ =>
  ⟨fun x hx => by simp at hx, fun x _ hb => ⟨h x hb, h x hb⟩⟩

/-- An operator whose body `pw?` accepts, applying only the operators `P`, is one more of them. -/
theorem PwScope.op {M : Model U} {fr : Option (List _root_.String)} {B P : List _root_.String} {ρ : Scope U}
    {x : _root_.String} {ps : List _root_.String} {d : Expr}
    (hP : PwScope M fr B P ρ) (hl : ρ.lookup x = some (.op fun as => M.den (M.bindParams ps as ++ ρ) d))
    (hd : pw? B fr (ps ++ P) d = true) : PwScope M fr B (x :: P) ρ := fun m m' hm => by
  refine ⟨fun y hy => ?_, fun y hg hb => ?_⟩
  · by_cases e : y = x
    · subst e
      exact ⟨_, _, hl, hl, fun as as' has => Model.den_pointwise hm d hd (Model.ScopeAt.params (hP m m' hm) has ps)⟩
    · exact (hP m m' hm).1 y (by simpa [e] using hy)
  · have e : y ≠ x := fun e => by simp [e] at hg
    exact (hP m m' hm).2 y (by simpa [e] using hg) hb

/-- Of an operator of `P`, its meaning at two moments is that of arguments that mean the same there. -/
theorem PwScope.agree {M : Model U} {fr : Option (List _root_.String)} {B P : List _root_.String} {ρ : Scope U}
    {x : _root_.String} {f : List (Arg U) → Exp U} (hP : PwScope M fr B P ρ) (hx : P.contains x = true)
    (hl : ρ.lookup x = some (.op f)) {m m' : Moment U} (hm : Model.FreeAgree M fr m m') :
    ∀ as as' : List (Arg U), ArgsAt m m' as as' → f as m = f as' m' := fun as as' has => by
  obtain ⟨a, a', h1, h2, h3⟩ := (hP m m' hm).1 x hx
  rw [hl] at h1 h2
  cases h1; cases h2
  exact h3 as as' has

namespace Model
variable {M : Model U}

/-- Two moments of one state mean the same at each variable. -/
theorem FreeAgree.refl (fr : Option (List _root_.String)) (m : Moment U) : FreeAgree M fr m m := fun _ _ => rfl

/-- `Nat`, `Int`, `BOOLEAN` and `STRING` mean the same at every moment. -/
theorem freeAgree_std (m m' : Moment U) : FreeAgree M (some stdNames) m m' := fun x hx => by
  have : x ∈ stdNames := List.contains_iff_mem.1 hx
  simp only [stdNames, List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl <;> rfl

end Model

/-- An operator whose body reads no state variable (`pw?` with `stdNames`) and `P` do the same: the value of its
arguments' values. -/
theorem PwScope.val {M : Model U} {B P : List _root_.String} {ρ : Scope U} {x : _root_.String}
    {f : List (Arg U) → Exp U} (hP : PwScope M (some stdNames) B P ρ) (hx : P.contains x = true)
    (hl : ρ.lookup x = some (.op f)) :
    ∃ g : List U → U, ∀ (es : List (Exp U)) (m : Moment U), f (es.map .exp) m = g (es.map (· m)) := by
  let m0 : Moment U := { cur := fun _ => M.default, nxt := fun _ => M.default }
  refine ⟨fun vs => f (vs.map fun v => .exp fun _ => v) m0, fun es m => ?_⟩
  refine hP.agree hx hl (Model.freeAgree_std m m0) _ _ ?_
  induction es with
  | nil => trivial
  | cons e es ih => exact ⟨rfl, ih⟩

/-- The meaning of an operator whose body reads its arguments where it is applied (`pw?`, `G` the operators it
applies, that look up alike in `ρ`) is the same at one moment of arguments that mean the same there. -/
theorem plainMeaning_pointwise {M : Model U} {B G : List _root_.String} {ρ : Scope U} {ps : List _root_.String}
    {d : Expr} {m : Moment U} (hd : pw? B none (ps ++ G) d = true) (hρ : ScopeAt m m B G ρ ρ)
    {as as' : List (Arg U)} (h : ArgsAt m m as as') :
    (M.plainMeaning ρ ps d).at (as, m) = (M.plainMeaning ρ ps d).at (as', m) := by
  unfold Model.plainMeaning
  split
  · rfl
  · exact Model.den_pointwise (Model.FreeAgree.refl none m) d hd (Model.ScopeAt.params hρ h ps)

end Manyanlib.Ref.Spec
