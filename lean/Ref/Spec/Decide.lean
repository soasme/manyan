import Ref.Spec.Complete
import Ref.Print

/-!
# Deciding the fragment

Checkers that decide whether an expression, a module, and what `ref
model` checks of it are of the fragment the proofs cover, each proved to
answer `true` only where they are (`predOnly?_sound`).
-/
namespace Ref.Spec.Model
open Ref

variable {θ : Kinds}

/-- Whether `e` is `f[x - 1]`. -/
def isPred (f x : _root_.String) : Expr → Bool
  | .op o [.name g, .op m [.name y, .int n]] => o == "app" && g == f && m == "-" && y == x && n == 1
  | _ => false

theorem isPred_eq {f x : _root_.String} {e : Expr} (h : isPred f x e = true) :
    e = .op "app" [.name f, .op "-" [.name x, .int 1]] := by
  unfold isPred at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
    rfl
  · cases h

/-- Whether `e` applies `f` only at `x - 1`, if `k`, or not at all
(`PredOnly`). -/
def predOnly? (f x : _root_.String) (k : Bool) : Expr → Bool
  | .bool _ | .int _ | .str _ => true
  | .name y => y != f && y != "$self"
  | .op o args => (k && isPred f x (.op o args)) ||
      (o != f && o != "$self" && args.attach.all fun ⟨a, _⟩ => predOnly? f x k a)
  | .bind b y s body =>
    y != f && y != x && predOnly? f x k s &&
      (predOnly? f x k body ||
        match b, body with
        | .recfcn, .letIn g ps (.name z) body' =>
          ps.isEmpty && z == "$self" && g != f && g != x && predOnly? f x k body'
        | _, _ => false)
  | .letIn y ps d body => y != f && y != x && !ps.contains f && !ps.contains x && predOnly? f x k d &&
      predOnly? f x k body
  | .record fs => fs.attach.all fun ⟨fe, _⟩ => predOnly? f x k fe.2
  | .recordSet fs => fs.attach.all fun ⟨fe, _⟩ => predOnly? f x k fe.2
  | .except g us => "@" != f && "@" != x && predOnly? f x k g &&
      (us.attach.all fun ⟨q, _⟩ => (q.1.attach.all fun ⟨a, _⟩ => predOnly? f x k a) && predOnly? f x k q.2)
  | .case arms other => (arms.attach.all fun ⟨a, _⟩ => predOnly? f x k a.1 && predOnly? f x k a.2) &&
      match other with
      | some o => predOnly? f x k o
      | none => true
  | .lambda ps b => !ps.contains f && !ps.contains x && predOnly? f x k b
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

theorem predOnly?_sound_n {f x : _root_.String} {k : Bool} :
    ∀ n {e : Expr}, sizeOf e < n → predOnly? f x k e = true → PredOnly f x k e
  | 0, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, e, hn, h => by
    have ih : ∀ e' : Expr, sizeOf e' < sizeOf e → predOnly? f x k e' = true → PredOnly f x k e' :=
      fun e' he' => predOnly?_sound_n n (by omega)
    cases e with
    | bool b => exact .bool b
    | int i => exact .int i
    | str t => exact .str t
    | name y =>
      rw [predOnly?] at h
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      exact .name h.1 h.2
    | op o args =>
      rw [predOnly?] at h
      simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, List.mem_attach,
        true_implies, Subtype.forall] at h
      rcases h with ⟨hk, hp⟩ | ⟨⟨ho1, ho2⟩, ha⟩
      · rw [isPred_eq hp]; cases hk; exact .pred
      · exact .op ho1 ho2 fun a hm => ih a (by have := List.sizeOf_lt_of_mem hm; simp; omega) (ha a hm)
    | bind b y s body =>
      unfold predOnly? at h
      simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      obtain ⟨⟨⟨hy1, hy2⟩, hs⟩, hb⟩ := h
      have ps : PredOnly f x k s := ih s (by simp; omega) hs
      rcases hb with hb | hb
      · exact .bind hy1 hy2 ps (ih body (by simp; omega) hb)
      · split at hb
        · rename_i g qs z body'
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, List.isEmpty_iff] at hb
          obtain ⟨⟨⟨⟨hq, rfl⟩, hg1⟩, hg2⟩, hb'⟩ := hb
          subst hq
          exact .recfcn hy1 hy2 hg1 hg2 ps (ih body' (by simp; omega) hb')
        · cases hb
    | letIn y ps d body =>
      rw [predOnly?] at h
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      obtain ⟨⟨⟨⟨⟨hy1, hy2⟩, hf⟩, hx⟩, hd⟩, hb⟩ := h
      exact .letIn hy1 hy2 (by simpa using hf) (by simpa using hx) (ih d (by simp; omega) hd)
        (ih body (by simp; omega) hb)
    | lambda ps body =>
      rw [predOnly?] at h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      exact .lambda (by simpa using h.1.1) (by simpa using h.1.2) (ih body (by simp; omega) h.2)
    | record fs =>
      rw [predOnly?] at h
      simp only [List.all_eq_true, List.mem_attach, true_implies, Subtype.forall] at h
      exact .record fun fe hm => ih fe.2 (by have := List.sizeOf_lt_of_mem hm; cases fe; simp at *; omega) (h fe hm)
    | recordSet fs =>
      rw [predOnly?] at h
      simp only [List.all_eq_true, List.mem_attach, true_implies, Subtype.forall] at h
      exact .recordSet fun fe hm => ih fe.2 (by have := List.sizeOf_lt_of_mem hm; cases fe; simp at *; omega) (h fe hm)
    | except g us =>
      rw [predOnly?] at h
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, List.mem_attach, true_implies,
        Subtype.forall] at h
      obtain ⟨⟨⟨h1, h2⟩, hg⟩, hu⟩ := h
      exact .except h1 h2 (ih g (by simp; omega) hg)
        (fun q hq a ha => ih a (by
          have := List.sizeOf_lt_of_mem hq; have := List.sizeOf_lt_of_mem ha; cases q; simp at *; omega)
          ((hu q hq).1 a ha))
        (fun q hq => ih q.2 (by have := List.sizeOf_lt_of_mem hq; cases q; simp at *; omega) (hu q hq).2)
    | case arms other =>
      have harms : (arms.attach.all fun ⟨a, _⟩ => predOnly? f x k a.1 && predOnly? f x k a.2) = true →
          (∀ a ∈ arms, PredOnly f x k a.1) ∧ ∀ a ∈ arms, PredOnly f x k a.2 := fun ha => by
        simp only [Bool.and_eq_true, List.all_eq_true, List.mem_attach, true_implies, Subtype.forall] at ha
        exact ⟨fun a hm => ih a.1 (by have := List.sizeOf_lt_of_mem hm; cases a; simp at *; omega) (ha a hm).1,
          fun a hm => ih a.2 (by have := List.sizeOf_lt_of_mem hm; cases a; simp at *; omega) (ha a hm).2⟩
      cases other with
      | none =>
        rw [predOnly?] at h
        simp only [Bool.and_true] at h
        exact .case (harms h).1 (harms h).2 nofun
      | some o =>
        rw [predOnly?] at h
        simp only [Bool.and_eq_true] at h
        exact .case (harms h.1).1 (harms h.1).2 fun o' ho => by cases ho; exact ih o (by simp; omega) h.2

theorem predOnly?_sound {f x : _root_.String} {k : Bool} {e : Expr} (h : predOnly? f x k e = true) :
    PredOnly f x k e :=
  predOnly?_sound_n _ (Nat.lt_succ_self _) h

/-- Whether `Core.quant` takes the binder `b`, over a set expression. -/
def quantB : Binder → Bool
  | .all | .ex | .choose | .map => true
  | _ => false

theorem quantB_eq : ∀ {b : Binder}, quantB b = true → b = .all ∨ b = .ex ∨ b = .choose ∨ b = .map
  | .all, _ => .inl rfl
  | .ex, _ => .inr (.inl rfl)
  | .choose, _ => .inr (.inr (.inl rfl))
  | .map, _ => .inr (.inr (.inr rfl))
  | .filter, h | .fcn, h | .recfcn, h | .select, h => nomatch h

/-- Whether `o`'s parameters are none of them operators. -/
def firstOrder? (θ : Kinds) (o : _root_.String) : Bool := (θ o).all (!·)

theorem firstOrder?_sound {θ : Kinds} {o : _root_.String} (h : firstOrder? θ o = true) :
    ∀ j, kindAt θ o j = false := fun j => by
  unfold kindAt
  rcases e : (θ o)[j]? with _ | k
  · simp [List.getD_eq_getElem?_getD, e]
  · simp only [firstOrder?, List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    simp [List.getD_eq_getElem?_getD, e, h k (List.mem_of_getElem? e)]

/-- Whether `a`, passed as an operator, is one (`OpArgOk`). -/
def opArgOk? (θ : Kinds) (R : List _root_.String) : Expr → Bool
  | .lambda ps _ => !ps.isEmpty && ps.all fun p => !decide (p ∈ reserved) && !decide (p ∈ R)
  | .name g => !decide (g ∈ reserved) && !decide (g ∈ ["Nat", "Int", "STRING", "$any", "TRUE", "FALSE"]) &&
      !decide (g ∈ R) && firstOrder? θ g && !θ.sets g
  | _ => false

theorem opArgOk?_sound {θ : Kinds} {R : List _root_.String} {a : Expr}
    (h : opArgOk? θ R a = true) : OpArgOk θ R a := by
  cases a with
  | lambda ps b =>
    simp only [opArgOk?, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true,
      decide_eq_false_iff_not] at h
    exact ⟨h.1, h.2⟩
  | name g =>
    simp only [opArgOk?, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
    exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, firstOrder?_sound h.1.2, h.2⟩
  | _ => simp [opArgOk?] at h

/-- Whether each argument passed as an operator is one, where `o` takes one. -/
def kindsFit? (θ : Kinds) (O R : List _root_.String) (o : _root_.String) (args : List Expr) :
    Bool :=
  (List.range args.length).all fun j => match args[j]? with
    | some a => !opArgLike O a || (kindAt θ o j && opArgOk? θ R a)
    | none => true

theorem kindsFit?_sound {θ : Kinds} {O R : List _root_.String} {o : _root_.String}
    {args : List Expr} (h : kindsFit? θ O R o args = true) :
    ∀ j a, args[j]? = some a → opArgLike O a = true → kindAt θ o j = true ∧ OpArgOk θ R a := by
  intro j a ha hl
  simp only [kindsFit?, List.all_eq_true, List.mem_range] at h
  have := h j (List.getElem?_eq_some_iff.1 ha).1
  rw [ha] at this
  simp only [hl, Bool.not_true, Bool.false_or, Bool.and_eq_true] at this
  exact ⟨this.1, opArgOk?_sound this.2⟩

/-- Whether `e` is `Nat`, `Int` or `STRING`, a subscript no state changes. -/
def builtinSet : Expr → Bool
  | .name x => decide (x ∈ ["Nat", "Int", "STRING"])
  | _ => false

theorem builtinSet_sound {e : Expr} (h : builtinSet e = true) : ∃ x ∈ ["Nat", "Int", "STRING"], e = .name x := by
  cases e with
  | name x => simp only [builtinSet, decide_eq_true_eq] at h; exact ⟨x, h, rfl⟩
  | _ => simp [builtinSet] at h

mutual
/-- Whether `e` is of the fragment `Core θ O R`. -/
def core? (θ : Kinds) (O R : List _root_.String) : Expr → Bool
  | .bool _ | .int _ | .str _ => true
  | .name x => !decide (x ∈ reserved) && !decide (x ∈ ["Nat", "Int", "STRING", "$any", "TRUE", "FALSE"]) &&
      !decide (x ∈ O) && !decide (x ∈ R)
  | .op o args =>
    ((decide (o ∈ coreOps) || decide ((o, args.length) ∈ preOps)) &&
      args.attach.all fun ⟨a, _⟩ => core? θ O R a) ||
    (decide (o ∈ O) && !decide (o ∈ R) && !θ.sets o && kindsFit? θ O R o args && args.attach.all fun ⟨a, _⟩ =>
      if opArgLike O a then (match a with | .lambda _ b => core? θ O R b | _ => true) else core? θ O R a) ||
    match args with
    | [a] => ((o == "'" || o == "UNCHANGED") && core? θ O R a) ||
        ((o == "Cardinality" || o == "IsFiniteSet") && setE? θ O R a)
    | [a, b] => ((o == "\\in" || o == "\\notin") && core? θ O R a && setE? θ O R b) ||
        (o == "\\subseteq" && setE? θ O R a && setE? θ O R b) ||
        ((o == "[A]_" || o == "<<A>>_") && core? θ O R a && (core? θ O R b || builtinSet b)) ||
        match a with
        | .name f => o == "app" && decide (f ∈ O) && decide (f ∈ R) && core? θ O R b
        | _ => false
    | _ => false
  | .bind b y s body => !decide (y ∈ reserved) && !decide (y ∈ R) &&
    match b with
    | .recfcn =>
      match body with
      | .letIn f ps (.name z) b' => ps.isEmpty && z == "$self" && !decide (f ∈ reserved) &&
          (core? θ O R s || (setE? θ O R s && !(Expr.letIn f [] (.name "$self") b').byPred y)) &&
          core? θ (f :: O) (f :: R) b'
      | _ => false
    | .select => core? θ O R s && core? θ O R body
    | _ => ((if quantB b then setE? θ O R s else core? θ O R s) ||
        (b == .fcn && match hs : s with
          | .op o Ss => o == "\\X" && Ss.attach.all fun ⟨a, _⟩ => core? θ O R a
          | _ => false)) && core? θ O R body
  | .letIn x ps d body => !decide (x ∈ reserved) &&
    if ps.isEmpty then
      (!decide (x ∈ R) && core? θ O R d && core? θ O R body) ||
      (!decide (x ∈ R) && setE? θ O R d && core? θ (x :: O) R body) ||
      match d with
      | .bind .recfcn y (.name nat) (.letIn g qs (.name self) i) =>
        nat == "Nat" && g == x && qs.isEmpty && self == "$self" && !decide (y ∈ reserved) && !decide (y ∈ R) &&
          y != x && core? θ (x :: O) (x :: R) i && core? θ (x :: O) (x :: R) body &&
          match i with
          | .op ifo [.op eqo [.name y', .int z], a, b] => ifo == "IF" && eqo == "=" && y' == y && z == 0 &&
              predOnly? x y false a && predOnly? x y true b
          | _ => false
      | _ => false
    else ps.all (fun p => !decide (p ∈ reserved) && !decide (p ∈ R)) && (opsIn ps (θ x)).all (firstOrder? θ) &&
      core? θ (opsIn ps (θ x) ++ O) R d && core? θ (x :: O) R body
  | .record fs => fs.attach.all fun ⟨fe, _⟩ => core? θ O R fe.2
  | .except f us => !decide ("@" ∈ R) && core? θ O R f &&
      us.attach.all fun ⟨q, _⟩ => (q.1.attach.all fun ⟨k, _⟩ => core? θ O R k) && core? θ O R q.2
  | .case arms other => (arms.attach.all fun ⟨a, _⟩ => core? θ O R a.1 && core? θ O R a.2) &&
      match other with
      | some o => core? θ O R o
      | none => true
  | .recordSet _ | .lambda _ _ => false
termination_by e => (sizeOf e, 0)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.left; have := List.sizeOf_lt_of_mem ‹_ ∈ args›; omega)
    | (apply Prod.Lex.left; have := List.sizeOf_lt_of_mem ‹_ ∈ args›; simp at *; omega)
    | (apply Prod.Lex.left; subst ‹_ = Expr.op _ _›; have := List.sizeOf_lt_of_mem ‹_ ∈ Ss›; simp at *; omega)
    | (apply Prod.Lex.left; have := List.sizeOf_lt_of_mem ‹_ ∈ fs›; cases fe; simp at *; omega)
    | (apply Prod.Lex.left; have h1 := List.sizeOf_lt_of_mem ‹_ ∈ us›; have h2 := List.sizeOf_lt_of_mem ‹_ ∈ q.1›;
       cases q; simp at *; omega)
    | (apply Prod.Lex.left; have := List.sizeOf_lt_of_mem ‹_ ∈ us›; cases q; simp at *; omega)
    | (apply Prod.Lex.left; have := List.sizeOf_lt_of_mem ‹_ ∈ arms›; cases a; simp at *; omega)

/-- Whether `e` is a set expression of the fragment, `SetE θ O R`. -/
def setE? (θ : Kinds) (O R : List _root_.String) : Expr → Bool
  | .name x => core? θ O R (.name x) ||
      (!decide (x ∈ reserved) && !decide (x ∈ ["Nat", "Int", "STRING", "$any", "TRUE", "FALSE"]) && !decide (x ∈ R)) ||
      x == "Nat" || x == "Int" || x == "STRING"
  | .op o args => core? θ O R (.op o args) || (o == "\\X" && args.attach.all fun ⟨a, _⟩ => setE? θ O R a) ||
    (decide (o ∈ O) && !decide (o ∈ R) && kindsFit? θ O R o args && args.attach.all fun ⟨a, _⟩ =>
      if opArgLike O a then (match a with | .lambda _ b => core? θ O R b | _ => true) else core? θ O R a) ||
    match args with
    | [a] => (o == "SUBSET" || o == "Seq") && setE? θ O R a
    | [a, b] => (o == "->" && core? θ O R a && setE? θ O R b) ||
        (decide (o ∈ ["\\cup", "\\cap", "\\"]) && setE? θ O R a && setE? θ O R b)
    | [p, a, b] => o == "IF" && core? θ O R p && setE? θ O R a && setE? θ O R b
    | _ => false
  | .recordSet fs => fs.attach.all fun ⟨fe, _⟩ => setE? θ O R fe.2
  | .bind b x s p => core? θ O R (.bind b x s p) ||
      (b matches .filter) && !decide (x ∈ reserved) && !decide (x ∈ R) && setE? θ O R s && core? θ O R p
  | e => core? θ O R e
termination_by e => (sizeOf e, 1)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.right; omega)
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.left; have := List.sizeOf_lt_of_mem ‹_ ∈ args›; omega)
    | (apply Prod.Lex.left; have := List.sizeOf_lt_of_mem ‹_ ∈ args›; simp at *; omega)
    | (apply Prod.Lex.left; have := List.sizeOf_lt_of_mem ‹_ ∈ fs›; cases fe; simp at *; omega)
end

theorem fragment?_sound_n : ∀ n, (∀ O R (e : Expr), sizeOf e < n → core? θ O R e = true → Core θ O R e) ∧
    (∀ O R (e : Expr), sizeOf e < n → setE? θ O R e = true → SetE θ O R e)
  | 0 => ⟨fun _ _ _ hn => absurd hn (Nat.not_lt_zero _), fun _ _ _ hn => absurd hn (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨ihc, ihs⟩ := fragment?_sound_n n
    have hc : ∀ O R (e : Expr), sizeOf e < n + 1 → core? θ O R e = true → Core θ O R e := by
      intro O R e hn h
      cases e with
      | bool b => exact .bool b
      | int i => exact .int i
      | str t => exact .str t
      | name x =>
        unfold core? at h
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
        exact .name h.1.1.1 h.1.1.2 h.1.2 h.2
      | op o args =>
        unfold core? at h
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_attach,
          true_implies, Subtype.forall] at h
        rcases h with (⟨ho, ha⟩ | ⟨⟨⟨⟨hO, hoR⟩, hos⟩, hkf⟩, ha⟩) | h
        · have hargs : ∀ a ∈ args, Core θ O R a := fun a hm =>
            ihc O R a (by have := List.sizeOf_lt_of_mem hm; simp at hn; omega) (ha a hm)
          rcases ho with ho | ho
          · exact .op ho hargs
          · exact .pre ho hargs
        · refine .call hO (fun a hm hl => ?_) (fun a hm qs b e => ?_) (kindsFit?_sound hkf) (by simpa using hoR)
            (by simpa using hos)
          · have := ha a hm
            simp only [hl, Bool.false_eq_true, ↓reduceIte] at this
            exact ihc O R a (by have := List.sizeOf_lt_of_mem hm; simp at hn; omega) this
          · subst e
            have := ha _ hm
            simp only [opArgLike, ↓reduceIte] at this
            exact ihc O R b (by have := List.sizeOf_lt_of_mem hm; simp at hn this ⊢; omega) this
        · split at h
          · rename_i a
            simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
            rcases h with ⟨ho | ho, ha⟩ | ⟨ho, ha⟩
            · subst ho; exact .prime (ihc O R a (by simp at hn; omega) ha)
            · subst ho; exact .unchanged (ihc O R a (by simp at hn; omega) ha)
            · exact .preSet ho (ihs O R a (by simp at hn; omega) ha)
          · rename_i a b
            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
            rcases h with ((⟨⟨ho, ha⟩, hb⟩ | ⟨⟨rfl, ha⟩, hb⟩) | ⟨⟨ho, ha⟩, hb⟩) | h
            · exact .memSet ho (ihc O R a (by simp at hn; omega) ha) (ihs O R b (by simp at hn; omega) hb)
            · exact .subSet (ihs O R a (by simp at hn; omega) ha) (ihs O R b (by simp at hn; omega) hb)
            · have ca := ihc O R a (by simp at hn; omega) ha
              rcases hb with hb | hb
              · have cb := ihc O R b (by simp at hn; omega) hb
                rcases ho with rfl | rfl
                · exact .boxAct ca cb
                · exact .angleAct ca cb
              · obtain ⟨x, hx, rfl⟩ := builtinSet_sound hb
                rcases ho with rfl | rfl
                · exact .boxSet ca hx
                · exact .angleSet ca hx
            · split at h
              · rename_i f
                simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
                obtain ⟨⟨⟨rfl, hfO⟩, hf⟩, hb⟩ := h
                exact .appSelf hfO hf (ihc O R b (by simp at hn; omega) hb)
              · cases h
          · cases h
      | bind b y s body =>
        unfold core? at h
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
        obtain ⟨⟨hy, hyR⟩, h⟩ := h
        have hs : sizeOf s < n := by simp at hn; omega
        have hb : sizeOf body < n := by simp at hn; omega
        split at h
        · split at h
          · rename_i f ps z b'
            simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, Bool.not_eq_true',
              decide_eq_false_iff_not] at h
            obtain ⟨⟨⟨⟨rfl, rfl⟩, hf⟩, hcs⟩, hcb⟩ := h
            rcases Bool.or_eq_true_iff.1 hcs with hcs | hcs
            · exact .recfcn hy hyR hf (ihc O R s hs hcs) (ihc _ _ b' (by simp at hb; omega) hcb)
            · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcs
              exact .recfcnSet hy hyR hf (ihs O R s hs hcs.1) hcs.2 (ihc _ _ b' (by simp at hb; omega) hcb)
          · cases h
        · simp only [Bool.and_eq_true] at h
          exact .select hy hyR (ihc O R s hs h.1) (ihc O R body hb h.2)
        · rename_i hb1 hb2
          simp only [Bool.and_eq_true, Bool.or_eq_true] at h
          obtain ⟨h1 | h1, h2⟩ := h
          · split at h1
            · rename_i hq
              have hq' : b = .all ∨ b = .ex ∨ b = .choose ∨ b = .map := quantB_eq hq
              exact .quant hq' hy hyR (ihs O R s hs h1) (ihc O R body hb h2)
            · exact .bind (fun e => hb1 e) (fun e => hb2 e) hy hyR (ihc O R s hs h1) (ihc O R body hb h2)
          · obtain ⟨hbf, h1⟩ := h1
            obtain rfl : b = .fcn := by cases b <;> first | rfl | exact absurd hbf (by decide)
            split at h1
            · rename_i o Ss
              simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_attach, true_implies,
                Subtype.forall] at h1
              obtain ⟨rfl, h1⟩ := h1
              exact .fcnX hy hyR (fun a ha => ihc O R a (by have := List.sizeOf_lt_of_mem ha; simp at hs; omega)
                (h1 a ha)) (ihc O R body hb h2)
            · cases h1
      | letIn x ps d body =>
        unfold core? at h
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
        obtain ⟨hx, h⟩ := h
        have hd : sizeOf d < n := by simp at hn; omega
        have hb : sizeOf body < n := by simp at hn; omega
        split at h
        · rename_i hps
          simp only [List.isEmpty_iff] at hps
          subst hps
          simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
          rcases h with (⟨⟨hxR, h1⟩, h2⟩ | ⟨⟨hxR, h1⟩, h2⟩) | h
          · exact .letIn hx hxR (ihc O R d hd h1) (ihc O R body hb h2)
          · exact .letSet hx hxR (ihs O R d hd h1) (ihc _ R body hb h2)
          · split at h
            · rename_i y nat g qs self i
              simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, Bool.not_eq_true',
                decide_eq_false_iff_not, bne_iff_ne, ne_eq] at h
              obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hy⟩, hyR⟩, hyx⟩, hci⟩, hcb⟩, h⟩ := h
              split at h
              · rename_i ifo eqo y' z a b
                simp only [Bool.and_eq_true, beq_iff_eq] at h
                obtain ⟨⟨⟨⟨⟨hifo, heqo⟩, hyy⟩, hz⟩, pa⟩, pb⟩ := h
                subst hifo heqo hz
                subst y'
                have hi : sizeOf (natIf y a b) < n := by unfold natIf; simp at hd ⊢; omega
                exact (Core.letRecNat hx hy hyR hyx (ihc _ _ (natIf y a b) hi hci) (predOnly?_sound pa)
                  (predOnly?_sound pb) (ihc _ _ body hb hcb) : Core θ O R (.letIn g [] (natRec g y a b) body))
              · cases h
            · cases h
        · rename_i hps
          simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
          obtain ⟨⟨⟨hp, hfo⟩, h1⟩, h2⟩ := h
          exact .letOp hx (by rintro rfl; exact hps rfl) (fun p hm => (hp p hm).1) (fun p hm => (hp p hm).2)
            (fun p hm => firstOrder?_sound (hfo p hm)) (ihc _ R d hd h1) (ihc _ R body hb h2)
      | record fs =>
        unfold core? at h
        simp only [List.all_eq_true, List.mem_attach, true_implies, Subtype.forall] at h
        exact .record fun fe hm => ihc O R fe.2 (by have := List.sizeOf_lt_of_mem hm; cases fe; simp at *; omega)
          (h fe hm)
      | except f us =>
        unfold core? at h
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.all_eq_true,
          List.mem_attach, true_implies, Subtype.forall] at h
        obtain ⟨⟨h1, hf⟩, hu⟩ := h
        exact .except h1 (ihc O R f (by simp at hn; omega) hf)
          (fun q hq k hk => ihc O R k (by
            have := List.sizeOf_lt_of_mem hq; have := List.sizeOf_lt_of_mem hk; cases q; simp at *; omega)
            ((hu q hq).1 k hk))
          (fun q hq => ihc O R q.2 (by have := List.sizeOf_lt_of_mem hq; cases q; simp at *; omega) (hu q hq).2)
      | case arms other =>
        unfold core? at h
        simp only [Bool.and_eq_true, List.all_eq_true, List.mem_attach, true_implies, Subtype.forall] at h
        obtain ⟨ha, ho⟩ := h
        refine .case (fun a hm => ihc O R a.1 ?_ (ha a hm).1) (fun a hm => ihc O R a.2 ?_ (ha a hm).2)
          fun o hoo => ?_
        · have := List.sizeOf_lt_of_mem hm; cases a; simp at *; omega
        · have := List.sizeOf_lt_of_mem hm; cases a; simp at *; omega
        · cases hoo; exact ihc O R o (by simp at hn; omega) ho
      | recordSet fs => unfold core? at h; cases h
      | lambda ps body => unfold core? at h; cases h
    refine ⟨hc, fun O R e hn h => ?_⟩
    cases e with
    | name x =>
      unfold setE? at h
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq] at h
      rcases h with (((h | ⟨⟨h1, h2⟩, h3⟩) | rfl) | rfl) | rfl
      · exact .core (hc O R _ hn h)
      · exact .name h1 h2 h3
      · exact .nat
      · exact .int
      · exact .string
    | op o args =>
      unfold setE? at h
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_attach, true_implies,
        Subtype.forall] at h
      rcases h with ((h | ⟨rfl, ha⟩) | ⟨⟨⟨hO, hoR⟩, hkf⟩, ha⟩) | h
      · exact .core (hc O R _ hn h)
      · exact .product fun a hm => ihs O R a (by have := List.sizeOf_lt_of_mem hm; simp at hn; omega) (ha a hm)
      · refine .call (by simpa using hO) (fun a hm hl => ?_) (fun a hm qs b e => ?_) (kindsFit?_sound hkf)
          (by simpa using hoR)
        · have := ha a hm
          simp only [hl, Bool.false_eq_true, ↓reduceIte] at this
          exact hc O R a (by have := List.sizeOf_lt_of_mem hm; simp at hn; omega) this
        · subst e
          have := ha _ hm
          simp only [opArgLike, ↓reduceIte] at this
          exact hc O R b (by have := List.sizeOf_lt_of_mem hm; simp at hn this ⊢; omega) this
      · split at h
        · rename_i a
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
          obtain ⟨ho | ho, ha⟩ := h <;> subst ho
          · exact .subset (ihs O R a (by simp at hn; omega) ha)
          · exact .seq (ihs O R a (by simp at hn; omega) ha)
        · rename_i a b
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
          rcases h with ⟨⟨rfl, ha⟩, hb⟩ | ⟨⟨ho, ha⟩, hb⟩
          · exact .funSet (hc O R a (by simp at hn; omega) ha) (ihs O R b (by simp at hn; omega) hb)
          · exact .setBin ho (ihs O R a (by simp at hn; omega) ha) (ihs O R b (by simp at hn; omega) hb)
        · rename_i p a b
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨⟨⟨rfl, hp⟩, ha⟩, hb⟩ := h
          exact .ite (hc O R p (by simp at hn; omega) hp) (ihs O R a (by simp at hn; omega) ha)
            (ihs O R b (by simp at hn; omega) hb)
        · cases h
    | recordSet fs =>
      unfold setE? at h
      simp only [List.all_eq_true, List.mem_attach, true_implies, Subtype.forall] at h
      exact .recordSet fun fe hm => ihs O R fe.2 (by have := List.sizeOf_lt_of_mem hm; cases fe; simp at *; omega)
        (h fe hm)
    | bind b x s p =>
      unfold setE? at h
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
      rcases h with h | ⟨⟨⟨⟨hb, h1⟩, h2⟩, hs⟩, hp⟩
      · exact .core (hc O R _ hn h)
      · cases b <;> simp at hb
        exact .filter h1 h2 (ihs O R s (by simp at hn; omega) hs) (hc O R p (by simp at hn; omega) hp)
    | _ => unfold setE? at h; exact .core (hc O R _ hn h)

theorem core?_sound {O R : List _root_.String} {e : Expr} (h : core? θ O R e = true) : Core θ O R e :=
  (fragment?_sound_n _).1 O R e (Nat.lt_succ_self _) h

theorem setE?_sound {O R : List _root_.String} {e : Expr} (h : setE? θ O R e = true) : SetE θ O R e :=
  (fragment?_sound_n _).2 O R e (Nat.lt_succ_self _) h

/-- Whether `e` mentions `x` (`Mentions`). -/
def mentions? (x : _root_.String) : Expr → Bool
  | .bool _ | .int _ | .str _ => false
  | .lambda ps e => decide (x ∈ ps) || mentions? x e
  | .name y => y == x
  | .op o args => o == x || args.attach.any fun ⟨a, _⟩ => mentions? x a
  | .bind b y s body => mentions? x s || (x != y && mentions? x body) || (b == .select && x == "SelectSeq")
  | .letIn y ps d body => decide (x ∈ ps) || mentions? x d || (x != y && mentions? x body)
  | .record fs => fs.attach.any fun ⟨fe, _⟩ => mentions? x fe.2
  | .recordSet fs => fs.attach.any fun ⟨fe, _⟩ => mentions? x fe.2
  | .except f us => mentions? x f ||
      us.attach.any fun ⟨q, _⟩ => (q.1.attach.any fun ⟨k, _⟩ => mentions? x k) || mentions? x q.2
  | .case arms other => (arms.attach.any fun ⟨a, _⟩ => mentions? x a.1 || mentions? x a.2) ||
      match other with
      | some o => mentions? x o
      | none => false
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

theorem mentions?_complete {x : _root_.String} {e : Expr} (h : Mentions x e) : mentions? x e = true := by
  induction h with
  | name => unfold mentions?; simp
  | op => unfold mentions?; simp
  | arg ha _ ih => unfold mentions?; simp only [Bool.or_eq_true, List.any_eq_true]; exact .inr ⟨⟨_, ha⟩, by simp, ih⟩
  | bindSet _ ih => unfold mentions?; simp [ih]
  | bindBody hne _ ih => unfold mentions?; simp [ih, hne]
  | select hx => unfold mentions?; subst hx; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]; exact .inr ⟨by decide, trivial⟩
  | param hx => unfold mentions?; simp [hx]
  | letDef _ ih => unfold mentions?; simp [ih]
  | letBody hne _ ih => unfold mentions?; simp [ih, hne]
  | field hm _ ih => unfold mentions?; simp only [List.any_eq_true]; exact ⟨⟨_, hm⟩, by simp, ih⟩
  | fieldSet hm _ ih => unfold mentions?; simp only [List.any_eq_true]; exact ⟨⟨_, hm⟩, by simp, ih⟩
  | exceptFcn _ ih => unfold mentions?; simp [ih]
  | exceptKey hq hk _ ih =>
    unfold mentions?; simp only [Bool.or_eq_true, List.any_eq_true]
    exact .inr ⟨⟨_, hq⟩, by simp, .inl ⟨⟨_, hk⟩, by simp, ih⟩⟩
  | exceptVal hq _ ih =>
    unfold mentions?; simp only [Bool.or_eq_true, List.any_eq_true]; exact .inr ⟨⟨_, hq⟩, by simp, .inr ih⟩
  | @guard arms other a ha _ ih =>
    have hA : (arms.attach.any fun ⟨a, _⟩ => mentions? x a.1 || mentions? x a.2) = true := by
      simp only [List.any_eq_true]; exact ⟨⟨_, ha⟩, by simp, by simp [ih]⟩
    cases other <;> (unfold mentions?; simp only [hA, Bool.true_or])
  | @arm arms other a ha _ ih =>
    have hA : (arms.attach.any fun ⟨a, _⟩ => mentions? x a.1 || mentions? x a.2) = true := by
      simp only [List.any_eq_true]; exact ⟨⟨_, ha⟩, by simp, by simp [ih]⟩
    cases other <;> (unfold mentions?; simp only [hA, Bool.true_or])
  | other _ ih => unfold mentions?; simp [ih]
  | lamParam hx => unfold mentions?; simp [hx]
  | lamBody _ ih => unfold mentions?; simp [ih]

/-- Whether each definition mentions none made after it nor itself. -/
def laterOk? : List (_root_.String × List _root_.String × Expr) → Bool
  | [] => true
  | q :: post => (post.map (·.1)).all (fun y => !mentions? y q.2.2) && (!q.2.1.isEmpty || !mentions? q.1 q.2.2) &&
      laterOk? post

theorem laterOk?_sound : ∀ {defs : List (_root_.String × List _root_.String × Expr)}, laterOk? defs = true →
    ∀ pre q post, defs = pre ++ q :: post → (∀ y ∈ post.map (·.1), ¬ Mentions y q.2.2) ∧
      (q.2.1 = [] → ¬ Mentions q.1 q.2.2)
  | [], _, pre, q, post, e => by cases pre <;> cases e
  | d :: defs, h, pre, q, post, e => by
    simp only [laterOk?, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
    cases pre with
    | nil =>
      cases e
      refine ⟨fun y hy hm => ?_, fun hps hm => ?_⟩
      · have := h.1.1 y hy; rw [mentions?_complete hm] at this; cases this
      rcases h.1.2 with h' | h'
      · rw [hps] at h'; cases h'
      · rw [mentions?_complete hm] at h'; cases h'
    | cons d' pre => cases e; exact laterOk?_sound h.2 pre q post rfl

/-- Whether `d` is `f[y \in Nat] == IF y = 0 THEN a ELSE b` as `NatRecOk` asks. -/
def natRecOk? (θ : Kinds) (O R : List _root_.String) (f : _root_.String) : Expr → Bool
  | .bind .recfcn y (.name nat) (.letIn g qs (.name self) i) =>
    nat == "Nat" && g == f && qs.isEmpty && self == "$self" && !decide (f ∈ reserved) && !decide (y ∈ reserved) &&
      !decide (y ∈ R) && y != f && core? θ (f :: O) (f :: R) i &&
      match i with
      | .op ifo [.op eqo [.name y', .int z], a, b] => ifo == "IF" && eqo == "=" && y' == y && z == 0 &&
          predOnly? f y false a && predOnly? f y true b
      | _ => false
  | _ => false

theorem natRecOk?_sound {O R : List _root_.String} {f : _root_.String} {d : Expr} (h : natRecOk? θ O R f d = true) :
    ∃ y a b, d = natRec f y a b ∧ NatRecOk θ O R f y a b := by
  unfold natRecOk? at h
  split at h
  · rename_i y nat g qs self i
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, Bool.not_eq_true', decide_eq_false_iff_not,
      bne_iff_ne, ne_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hn, hg⟩, hq⟩, hs⟩, hf⟩, hy⟩, hyR⟩, hyf⟩, hci⟩, h⟩ := h
    subst hn hg hq hs
    split at h
    · rename_i ifo eqo y' z a b
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨hifo, heqo⟩, hyy⟩, hz⟩, pa⟩, pb⟩ := h
      subst hifo heqo hz
      subst y'
      exact ⟨y, a, b, rfl, hf, hy, hyR, hyf, core?_sound hci, predOnly?_sound pa, predOnly?_sound pb⟩
    · cases h
  · cases h

/-- Whether a value has nothing kept unevaluated and is written its one way. -/
def groundCanon? (v : Val) : Bool := v.ground && v.canon.code == v.code

theorem groundCanon?_sound {v : Val} (h : groundCanon? v = true) : Ground v := by
  simp only [groundCanon?, Bool.and_eq_true, beq_iff_eq] at h
  have e : v.canon = v := code_inj (ground_canon v h.1) h.1 h.2
  exact ground_of_canon v (e ▸ canon_canon v) h.1

/-- Whether `ρ` binds only values, whole, to names the fragment may bind
(`ValsOk`). -/
def valsOk? (R : List _root_.String) (ρ : Env) : Bool :=
  ρ.all fun p => !decide (p.1 ∈ reserved) && !decide (p.1 ∈ R) && match p.2 with
    | .val v => groundCanon? v
    | _ => false

theorem valsOk?_sound {R : List _root_.String} {ρ : Env} (h : valsOk? R ρ = true) : ValsOk R ρ := by
  intro p hp
  have hp' := List.all_eq_true.1 h p hp
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hp'
  obtain ⟨⟨h1, h2⟩, h3⟩ := hp'
  refine ⟨h1, h2, ?_⟩
  obtain ⟨x, b⟩ := p
  cases b with
  | val v =>
    have g := groundCanon?_sound h3
    simp only [groundCanon?, Bool.and_eq_true, beq_iff_eq] at h3
    exact ⟨v, rfl, g, code_inj (ground_canon v h3.1) h3.1 h3.2 ▸ canon_canon v⟩
  | _ => simp at h3

/-- Whether a definition is of the fragment: an operator of it, a set,
`Nat`'s recursive function, or opaque. -/
def defOk? (θ : Kinds) (defs : List (_root_.String × List _root_.String × Expr))
    (S Rs : List _root_.String) (q : _root_.String × List _root_.String × Expr) : Bool :=
  ((core? θ (opsIn q.2.1 (θ q.1) ++ opsOf defs S) Rs q.2.2 ||
      !q.2.1.isEmpty && θ.sets q.1 && setE? θ (opsIn q.2.1 (θ q.1) ++ opsOf defs S) Rs q.2.2) &&
      (opsIn q.2.1 (θ q.1)).all (firstOrder? θ) && !decide (q.1 ∈ Rs)) ||
    (q.2.1.isEmpty && decide (q.1 ∈ S) && setE? θ (opsOf defs S) Rs q.2.2 && !decide (q.1 ∈ Rs)) ||
    (q.2.1.isEmpty && decide (q.1 ∈ S) && decide (q.1 ∈ Rs) && natRecOk? θ (opsOf defs S) Rs q.1 q.2.2) ||
    (decide (q.1 ∈ Rs) && (!q.2.1.isEmpty || !decide (q.1 ∈ S)))

/-- Whether a module is of the fragment, those `S` of its definitions set
expressions and those `Rs` recursive functions over `Nat` (`ModOk`). -/
def modOk? (θ : Kinds) (Γ : List (_root_.String × Val)) (defs : List (_root_.String × List _root_.String × Expr))
    (vars S Rs : List _root_.String) : Bool :=
  ["BOOLEAN", "Nat", "Int", "STRING"].all (fun x => !decide (x ∈ vars)) &&
  Γ.all (fun p => !decide (p.1 ∈ reserved) && !decide (p.1 ∈ defs.map (·.1)) && groundCanon? p.2) &&
  decide (defs.map (·.1)).Nodup &&
  defs.all (fun q => !decide (q.1 ∈ reserved) && q.2.1.all fun p => !decide (p ∈ reserved) && !decide (p ∈ Rs)) &&
  Rs.all (fun x => decide (x ∈ defs.map (·.1))) &&
  defs.all (defOk? θ defs S Rs) &&
  laterOk? defs

theorem modOk?_sound {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (h : modOk? θ Γ defs vars S Rs = true) : ModOk θ Γ defs vars S Rs := by
  simp only [modOk?, defOk?, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨hv, hΓ⟩, hn⟩, hr⟩, hRs⟩, hc⟩, hm⟩ := h
  refine ⟨hv, fun p hp => ⟨(hΓ p hp).1.1, (hΓ p hp).1.2, groundCanon?_sound (hΓ p hp).2⟩, hn,
    fun q hq => ⟨(hr q hq).1, fun p hp => (hr q hq).2 p hp⟩, hRs, fun q hq => ?_, laterOk?_sound hm⟩
  rcases hc q hq with ((⟨⟨h1, hfo⟩, h2⟩ | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩) | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩) | ⟨h1, h2⟩
  · refine .inl ⟨?_, fun p hp => firstOrder?_sound (hfo p hp), h2⟩
    rcases h1 with h1 | ⟨⟨hps, hs⟩, h1⟩
    · exact .inl (core?_sound h1)
    · exact .inr ⟨by simpa using hps, hs, setE?_sound h1⟩
  · exact .inr (.inl ⟨h1, h2, setE?_sound h3, h4⟩)
  · exact .inr (.inr (.inl ⟨h1, h2, h3, natRecOk?_sound h4⟩))
  · exact .inr (.inr (.inr ⟨h1, fun h0 => h2.resolve_left (by simp [h0])⟩))

/-- Whether an atom of a temporal formula is of `AtomE`. -/
def atomOk? (θ : Kinds) (O R : List _root_.String) (e : Expr) : Bool :=
  core? θ O R e || match e with
  | .op "ENABLED" [y] => core? θ O R y
  | .op "~" [a] => atomOk? θ O R a
  | .op "<=>" [a, b] => atomOk? θ O R a && atomOk? θ O R b
  | .op o [a, b] => ((o == "/\\" || o == "\\/" || o == "=>") && atomOk? θ O R a && atomOk? θ O R b) ||
      ((o == "[A]_" || o == "<<A>>_") && atomOk? θ O R a && (core? θ O R b || builtinSet b))
  | .bind b x s body => (b matches .all || b matches .ex) && !decide (x ∈ reserved) && !decide (x ∈ R) &&
      setE? θ O R s && atomOk? θ O R body
  | _ => false

theorem atomOk?_sound {O R : List _root_.String} {e : Expr} (h : atomOk? θ O R e = true) : AtomE θ O R e := by
  unfold atomOk? at h
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact .core (core?_sound h)
  split at h
  · exact .enabled (core?_sound h)
  · exact .not (atomOk?_sound h)
  · simp only [Bool.and_eq_true] at h
    exact .iff (atomOk?_sound h.1) (atomOk?_sound h.2)
  · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨ho, ha⟩, hb⟩ | ⟨⟨ho, ha⟩, hb⟩
    · exact .conn (by rcases ho with (h | h) | h <;> simp [h]) (atomOk?_sound ha) (atomOk?_sound hb)
    · exact .act (by rcases ho with h | h <;> simp [h]) (atomOk?_sound ha)
        (hb.imp core?_sound builtinSet_sound)
  · rename_i b x s body h
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
    obtain ⟨⟨⟨⟨hb, hx⟩, hxR⟩, hs⟩, hbody⟩ := h
    exact .quant (by cases b <;> simp_all) hx hxR (setE?_sound hs)
      (atomOk?_sound hbody)
  · cases h

/-- Whether a property's atom is of `PropAtom`. -/
def propAtomOk? (θ : Kinds) (O R vars : List _root_.String) (e : Expr) : Bool :=
  atomOk? θ O R e || match e with
  | .op "ENABLED" [y] => match enabledMarks y with
    | some (xs, t) => core? θ O R t && xs.all fun p => core? θ O R (.name p.2) && !decide (p.1 ∈ vars) &&
        !decide (p.1 ∈ ["BOOLEAN", "Nat", "Int", "STRING"])
    | none => false
  | _ => false

theorem propAtomOk?_sound {O R vars : List _root_.String} {e : Expr} (h : propAtomOk? θ O R vars e = true) :
    PropAtom θ O R vars e := by
  unfold propAtomOk? at h
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact .atom (atomOk?_sound h)
  split at h
  · split at h
    · rename_i hm
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
      exact .marked hm (core?_sound h.1) fun p hp => ⟨core?_sound (h.2 p hp).1.1, (h.2 p hp).1.2, (h.2 p hp).2⟩
    · cases h
  · cases h

/-- Whether an invariant is of `InvE`. -/
def invOk? (θ : Kinds) (O R : List _root_.String)
    (defs : List (_root_.String × List _root_.String × Expr)) (e : Expr) : Bool :=
  atomOk? θ O R e || match e with
  | .name y => match defs.lookup y with
    | some ([], d) => atomOk? θ O R d
    | _ => false
  | _ => false

theorem invOk?_sound {O R : List _root_.String} {defs : List (_root_.String × List _root_.String × Expr)} {e : Expr}
    (h : invOk? θ O R defs e = true) : InvE θ O R defs e := by
  unfold invOk? at h
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact .atom (atomOk?_sound h)
  split at h
  · split at h
    · exact .name (mem_of_lookup ‹_›) (atomOk?_sound h)
    · cases h
  · cases h

/-- Whether a part of the initial predicate is of the fragment. -/
def initOk? (θ : Kinds) (O R : List _root_.String) : Formula → Bool
  | .atom (e, ρ) _ => ρ.isEmpty && core? θ O R e
  | _ => false

/-- Whether what `ref model` checks of the module is of the fragment: its
initial predicate's conjuncts, its actions and constraints, with no
universe. -/
def specOk? (θ : Kinds) (O R : List _root_.String)
    (defs : List (_root_.String × List _root_.String × Expr)) (md : Ref.Model) : Bool :=
  md.univ.isNone &&
  md.init.all (initOk? θ O R) &&
  md.box.all (fun a => a.2.isEmpty && core? θ O R a.1) &&
  md.constraints.all (invOk? θ O R defs) && md.actionConstraints.all (invOk? θ O R defs)

theorem specOk?_sound {O R : List _root_.String} {defs : List (_root_.String × List _root_.String × Expr)}
    {md : Ref.Model} (h : specOk? θ O R defs md = true) :
    md.univ = none ∧ (∀ f ∈ md.init, ∃ e pos, f = .atom (e, []) pos ∧ Core θ O R e) ∧
    (∀ a ∈ md.box, a.2 = [] ∧ Core θ O R a.1) ∧
    (∀ e ∈ md.constraints, InvE θ O R defs e) ∧ (∀ e ∈ md.actionConstraints, InvE θ O R defs e) := by
  simp only [specOk?, initOk?, Bool.and_eq_true, List.all_eq_true, Option.isNone_iff_eq_none, List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨hu, hi⟩, hb⟩, hk⟩, hak⟩ := h
  refine ⟨hu, fun f hf => ?_, fun a ha => ⟨(hb a ha).1, core?_sound (hb a ha).2⟩,
    fun e h => invOk?_sound (hk e h), fun e h => invOk?_sound (hak e h)⟩
  have := hi f hf
  split at this
  · rename_i e ρ pos
    simp only [Bool.and_eq_true, List.isEmpty_iff] at this
    obtain ⟨rfl, hc⟩ := this
    exact ⟨e, pos, rfl, core?_sound hc⟩
  · cases this

/-- The next-state action `ref model` checks deadlock of, of the fragment. -/
def nextOk? (θ : Kinds) (O R : List _root_.String) (md : Ref.Model) : Bool :=
  md.next.all fun a => a.2.isEmpty && core? θ O R a.1

theorem nextOk?_sound {O R : List _root_.String} {md : Ref.Model} (h : nextOk? θ O R md = true) :
    ∀ a, md.next = some a → a.2 = [] ∧ Core θ O R a.1 := by
  intro a ha
  simp only [nextOk?, ha, Option.all_some, Bool.and_eq_true, List.isEmpty_iff] at h
  exact ⟨h.1, core?_sound h.2⟩

/-- The constants of a world `mkWorld` makes of a module of `k` definitions. -/
def constsOf (defs : Env) (k : _root_.Nat) : List (_root_.String × Val) :=
  (defs.take (defs.length - k)).filterMap fun (x, d) => match d with
    | .val v => some (x, v)
    | _ => none

theorem constsOf_eq (Γ : List (_root_.String × Val)) (defs : List (_root_.String × List _root_.String × Expr)) :
    constsOf (constEnv Γ ++ defsEnv defs) defs.length = Γ := by
  have hl : (defsEnv defs).length = defs.length := by simp [defsEnv]
  simp only [constsOf, List.length_append, hl, Nat.add_sub_cancel, constEnv]
  rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  induction Γ with
  | nil => rfl
  | cons p Γ ih => simp only [List.map_cons, List.filterMap_cons]; rw [ih]

/-- `mkModel` evaluates in the world `mkWorld` makes, with what ENABLED
enumerates added, and, of no universe, has none. -/
theorem mkModel_ctx {m : Module} {cfg : Config} {md : Ref.Model} (h : mkModel m cfg none = .ok md) :
    ∃ w w' : World, mkWorld m cfg = .ok w ∧ md.c = tie Oracle.exec w' fuel ∧ w'.defs = w.defs ∧
      w'.vars = w.vars ∧ md.univ = none ∧ w'.states = none ∧
      w'.enabled = some (enabledAt (tie Oracle.exec { w with states := none } fuel)) := by
  unfold mkModel at h
  obtain ⟨w, hw, h⟩ := bind_ok h
  obtain ⟨states, -, h⟩ := bind_ok h
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · obtain ⟨_, -, h⟩ := bind_ok h; cases h; exact ⟨w, _, hw, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · cases h; exact ⟨w, _, hw, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exfalso; revert h; simp [undef, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

/-- The world `ref model` evaluates in, of a configuration that gives
constants values and substitutes for constants or definitions `C <- D`
only definitions `D` of the module: its definitions are the module's,
each `C` defined as its `D` is, in an order `order` that names each, and
its constants `mkWorld`'s. -/
theorem model_world {m : Module} {cfg : Config} (h2 : cfg.modConsts = []) (h3 : cfg.rows = [])
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.consts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.consts.map (·.1))) = true) :
    ∃ w' n, md.c = tie Oracle.exec w' n ∧ w'.vars = m.vars ∧ md.univ = none ∧ ∀ y, w'.defs.lookup y =
      (modWorld (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)
        (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars).defs.lookup y := by
  have hs : ∀ p ∈ cfg.allSubsts, p.2 ∉ cfg.consts.map (·.1) ∧ p.2 ∈ m.defs.map (·.1) := by simpa using hsub
  obtain ⟨Γ, hΓ, rfl⟩ := mkWorld_substs m cfg h2 h3 hs hw
  rw [constsOf_eq]
  obtain ⟨w₀, w', hw₀, hc, hd, hv, hu, -⟩ := mkModel_ctx hmd
  rw [hw] at hw₀; cases hw₀
  refine ⟨w', _, hc, hv, hu, fun y => ?_⟩
  rw [hd]
  simp only [modWorld, List.lookup_append]
  by_cases hy : y ∈ Γ.map (·.1)
  · obtain ⟨v, hv⟩ := lookup_some_of_mem (show y ∈ (constEnv Γ).map (·.1) by simpa [constEnv, Function.comp_def] using hy)
    rw [hv]; rfl
  · rw [reorder_lookup fun q hq e => ?_]
    have := List.all_eq_true.1 hord q hq
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    rcases this with h' | h'
    · exact e ▸ h'
    · exact absurd (hΓ ▸ e ▸ h') hy

universe u in
/-- Where `ref model` reports an invariant of a module violated, of a
configuration that gives constants values and substitutes for constants
or definitions `C <- D` only definitions `D` of the module, and the
checkers find the module (its constants `Γ`, as `mkWorld` gives them; its
definitions, each `C` defined as its `D` is, in an order `order` that
names each) and what `ref model` checks of it of the fragment, a run of
the specification ends at a state the invariant is false of, in every
model of TLAPS's axioms where the constants and the run's states are as
ref has them. -/
theorem model_invariant_violated {m : Module} {cfg : Config} (h2 : cfg.modConsts = []) (h3 : cfg.rows = [])
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.consts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.consts.map (·.1))) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)
      (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true)
    {x d} (h : md.ReportsInvariant x d) (hinv : ∀ e, (x, e) ∈ md.invariants → invOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs
      (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) e = true) :
    ∃ e, (x, e) ∈ md.invariants ∧ ∃ (k : _root_.Nat) (p : _root_.Nat → State), ∀ (V : Type u) (M : Model V),
      M.Axioms → ∀ ι : _root_.String → V, (∀ a b, ι a = ι b → a = b) →
      (∀ q ∈ constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length, M.Wf ι q.2) →
      M.Solvable (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) ++ M.preludeScope)
        (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) →
      (∀ i ≤ k, ∀ q ∈ p i, M.Wf ι q.2) →
      (¬ Core θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs e → ∀ v, Ground v → Canon v → M.Wf ι v) →
      (specSys M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)
        (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md).init (p 0) ∧
      (∀ i < k, (specSys M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)
        (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md).step (p i) (p (i + 1))) ∧
      ¬ M.holds (M.sem (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length))
        (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) e (M.moment ι (p k) (p k))) := by
  obtain ⟨w', n, hc, hv, hu, hwd⟩ := model_world h2 h3 hsub hw hmd hord
  obtain ⟨w₁, w'', -, hc'', hd'', hv'', -, hst, hen⟩ := mkModel_ctx hmd
  obtain rfl : w' = w'' := by simpa [tie_w] using congrArg Ctx.w (hc.symm.trans hc'')
  obtain ⟨-, hi, hb, hk, hak⟩ := specOk?_sound hspec
  exact invariant_violated (modOk?_sound hok) hc hwd hv hu hst hen hd''.symm hv''.symm hi hb h fun e he => invOk?_sound (hinv e he)

universe u in
/-- Where `ref model` reports an invariant of a module not violated, of
such a configuration and the checkers find the
module and what `ref model` checks of it of the fragment, the invariant
holds at every state of every behavior of the specification, in every
model of TLAPS's axioms where the constants are as ref has them. -/
theorem model_invariant_holds {m : Module} {cfg : Config} (h2 : cfg.modConsts = []) (h3 : cfg.rows = [])
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.consts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.consts.map (·.1))) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)
      (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true)
    {r} (h : md.check = .ok r) {x e} (hxe : (x, e) ∈ md.invariants)
    (hinv : invOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) e = true) (hx : ∀ d, (x, d) ∉ r.invariants) :
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, (∀ a b, ι a = ι b → a = b) →
      (∀ q ∈ constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length, M.Wf ι q.2) →
      M.Solvable (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) ++ M.preludeScope)
        (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) →
      (∀ e ∈ md.constraints ++ md.actionConstraints, ¬ Core θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs e → ∀ v, Ground v → Canon v → M.Wf ι v) →
      (¬ Core θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs e → ∀ v, Ground v → Canon v → M.Wf ι v) →
      ∀ b : _root_.Nat → _root_.String → V,
      modelInit M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)
        (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars md (b 0) →
      (∀ i, b (i + 1) = b i ∨ modelStep M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)
        (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars md (b i) (b (i + 1))) →
      ∀ k, M.holds (M.sem (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length))
        (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) e ⟨b k, b k, false⟩) := by
  obtain ⟨w', n, hc, hv, hu, hwd⟩ := model_world h2 h3 hsub hw hmd hord
  obtain ⟨w₁, w'', -, hc'', hd'', hv'', -, hst, hen⟩ := mkModel_ctx hmd
  obtain rfl : w' = w'' := by simpa [tie_w] using congrArg Ctx.w (hc.symm.trans hc'')
  obtain ⟨-, hi, hb, hk, hak⟩ := specOk?_sound hspec
  exact invariant_holds (modOk?_sound hok) hc hwd hv hu hst hen hd''.symm hv''.symm hk hak hi hb h hxe (invOk?_sound hinv) hx

universe u in
/-- Where `ref model` reports a deadlock, of such a configuration, and the
checkers find the module, what `ref model` checks of it and its
next-state action of the fragment, a run of the specification ends at a
state from which the action allows no step, in every model where the
constants and the run's states are as ref has them. -/
theorem model_deadlock_reached {m : Module} {cfg : Config} (h2 : cfg.modConsts = []) (h3 : cfg.rows = [])
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.consts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.consts.map (·.1))) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true) (hnext : nextOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs md = true)
    {d} (h : md.ReportsDeadlock d) :
    ∃ a, md.next = some a ∧ ∃ (k : _root_.Nat) (p : _root_.Nat → State), ∀ (V : Type u) (M : Model V),
      M.Axioms → ∀ ι : _root_.String → V, (∀ a b, ι a = ι b → a = b) → (∀ q ∈ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length), M.Wf ι q.2) →
      M.Solvable (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) ++ M.preludeScope)
        (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) →
      (∀ i ≤ k, ∀ q ∈ p i, M.Wf ι q.2) →
      (specSys M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md).init (p 0) ∧ (∀ i < k, (specSys M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md).step (p i) (p (i + 1))) ∧
      ∀ m' : _root_.String → V, (∀ x ∉ m.vars, m' x = M.default) →
        ¬ M.holds (M.sem (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) a.1 ⟨(M.moment ι (p k) (p k)).cur, m', false⟩) := by
  obtain ⟨w', n, hc, hv, hu, hwd⟩ := model_world h2 h3 hsub hw hmd hord
  obtain ⟨-, hi, hb, hk, hak⟩ := specOk?_sound hspec
  exact deadlock_reached (modOk?_sound hok) hc hwd hv hu hi hb (nextOk?_sound hnext) h

universe u in
/-- Where `ref model` checks deadlock and reports none, of such a
configuration and the checkers find the module,
what `ref model` checks of it and its next-state action of the fragment,
the action allows a step from each state of each behavior of the
specification, in every model where the constants, and the states ref
enumerates as the action's steps, are as ref has them. -/
theorem model_deadlock_free {m : Module} {cfg : Config} (h2 : cfg.modConsts = []) (h3 : cfg.rows = [])
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.consts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.consts.map (·.1))) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true) (hnext : nextOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs md = true)
    (hdl : md.deadlock = true) {r} (h : md.check = .ok r) (hd : r.deadlock = none) {a} (hna : md.next = some a) :
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, (∀ a b, ι a = ι b → a = b) →
      (∀ q ∈ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length), M.Wf ι q.2) →
      M.Solvable (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) ++ M.preludeScope)
        (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) →
      (∀ e ∈ md.constraints ++ md.actionConstraints, ¬ Core θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs e → ∀ v, Ground v → Canon v → M.Wf ι v) → (∀ s cs, md.candidates (some s) a = .ok cs → ∀ t ∈ cs, ∀ q ∈ t, M.Wf ι q.2) →
      ∀ b : _root_.Nat → _root_.String → V, modelInit M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars md (b 0) →
      (∀ i, b (i + 1) = b i ∨ modelStep M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars md (b i) (b (i + 1))) →
      ∀ k, ∃ m' : _root_.String → V, (∀ x ∉ m.vars, m' x = M.default) ∧
        M.holds (M.sem (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) a.1 ⟨b k, m', false⟩) := by
  obtain ⟨w', n, hc, hv, hu, hwd⟩ := model_world h2 h3 hsub hw hmd hord
  obtain ⟨w₁, w'', -, hc'', hd'', hv'', -, hst, hen⟩ := mkModel_ctx hmd
  obtain rfl : w' = w'' := by simpa [tie_w] using congrArg Ctx.w (hc.symm.trans hc'')
  obtain ⟨-, hi, hb, hk, hak⟩ := specOk?_sound hspec
  exact deadlock_free (modOk?_sound hok) hc hwd hv hu hst hen hd''.symm hv''.symm hk hak hi hb (nextOk?_sound hnext) hdl h hd hna

universe u in
/-- Where `ref model` reports a property holds, of such a configuration
and the checkers find the module and what `ref
model` checks of it of the fragment: each behavior of the specification
in a model of TLAPS's axioms, where the constants are as ref has them, is
a run of ref's search, of which the property holds as *Specifying
Systems* defines its temporal operators where the fairness holds. -/
theorem model_property_holds {m : Module} {cfg : Config} (h2 : cfg.modConsts = []) (h3 : cfg.rows = [])
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.consts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.consts.map (·.1))) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true)
    {r} (h : md.check = .ok r) {x} (hx : (x, .ok true) ∈ r.properties) :
    ∃ e, (x, e) ∈ md.properties ∧
      ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, (∀ a b, ι a = ι b → a = b) →
      (∀ q ∈ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length), M.Wf ι q.2) →
      M.Solvable (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) ++ M.preludeScope)
        (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) →
      (∀ e ∈ md.constraints ++ md.actionConstraints, ¬ Core θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs e → ∀ v, Ground v → Canon v → M.Wf ι v) → ∀ b : _root_.Nat → _root_.String → V, modelInit M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars md (b 0) →
      (∀ i, modelStep M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars md (b i) (b (i + 1))) →
      ∃ run : _root_.Nat → State, (∀ k, StateOk M ι m.vars (run k) ∧
          b k = fun x => ((run k).lookup x).map (M.ofVal ι) |>.getD M.default) ∧
        ((∀ g ∈ md.fairness, g.Sat (evalAtoms md.atom) run) → TSat md.c [] e 0 run) := by
  obtain ⟨w', n, hc, hv, hu, hwd⟩ := model_world h2 h3 hsub hw hmd hord
  obtain ⟨w₁, w'', -, hc'', hd'', hv'', -, hst, hen⟩ := mkModel_ctx hmd
  obtain rfl : w' = w'' := by simpa [tie_w] using congrArg Ctx.w (hc.symm.trans hc'')
  obtain ⟨-, hi, hb, hk, hak⟩ := specOk?_sound hspec
  exact property_holds (modOk?_sound hok) hc hwd hv hu hst hen hd''.symm hv''.symm hk hak hi hb h hx

universe u in
/-- Where `ref model` reports a property holds, of such a configuration
and the checkers find the module, what `ref model`
checks of it, and the atoms of the formula it searched for (the
fairness and the property's negation, as `toLtl` writes them) of
`PropAtom`: no behavior of the specification in a model of TLAPS's
axioms, where the constants are as ref has them, that tells apart the
values ref tells apart, satisfies that formula, its atoms meaning what
`atomIn` has them mean in the model. -/
theorem model_property_holds_model {m : Module} {cfg : Config} (h2 : cfg.modConsts = []) (h3 : cfg.rows = [])
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.consts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.consts.map (·.1))) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true)
    {r} (h : md.check = .ok r) {x} (hx : (x, .ok true) ∈ r.properties) :
    ∃ e f, (x, e) ∈ md.properties ∧ toLtl md.c [] false e = .ok f ∧
      ((md.fairness.foldl .and f).All (fun a => valsOk? Rs a.2 = true ∧
          propAtomOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs m.vars a.1 = true) →
      ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, (∀ a b, ι a = ι b → a = b) →
      (∀ q ∈ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length), M.Wf ι q.2) →
      M.Solvable (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) ++ M.preludeScope)
        (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) →
      (∀ v, Ground v → Canon v → M.Wf ι v) → ∀ b : _root_.Nat → _root_.String → V, modelInit M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars md (b 0) →
      (∀ i, modelStep M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars md (b i) (b (i + 1))) →
      ¬ (md.fairness.foldl .and f).Sat (fun a s t pos => M.holds (atomIn M ι (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) a.2 a.1 ⟨s, t, false⟩) ↔ pos = true) b) := by
  obtain ⟨w', n, hc, hv, hu, hwd⟩ := model_world h2 h3 hsub hw hmd hord
  obtain ⟨w₁, w'', -, hc'', hd'', hv'', -, hst, hen⟩ := mkModel_ctx hmd
  obtain rfl : w' = w'' := by simpa [tie_w] using congrArg Ctx.w (hc.symm.trans hc'')
  obtain ⟨-, hi, hb, hk, hak⟩ := specOk?_sound hspec
  obtain ⟨e, f, hxe, hf, hn⟩ := property_holds_model (modOk?_sound hok) hc hwd hv hu hk hak hst hen
    hd''.symm hv''.symm hi hb h hx
  exact ⟨e, f, hxe, hf, fun ha => hn (ha.imp fun _ ⟨h1, h2⟩ => ⟨valsOk?_sound h1, propAtomOk?_sound h2⟩)⟩

universe u in
/-- Where `ref model` reports a property violated, of such a
configuration with no constraints, and the checkers find the module,
what `ref model` checks of it, and the atoms of the formula it searched
for (the fairness and the property's negation, as `toLtl` writes them)
of `PropAtom`: it has a lasso of states that, in every model of TLAPS's
axioms where the constants are as ref has them, that tells apart the
values ref tells apart, draws a behavior of the specification
satisfying that formula, its atoms meaning what `atomIn` has them mean
in the model. -/
theorem model_property_violated_model {m : Module} {cfg : Config} (h2 : cfg.modConsts = []) (h3 : cfg.rows = [])
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.consts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    (hcon : md.constraints = []) (hacon : md.actionConstraints = [])
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.consts.map (·.1))) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true)
    {r} (h : md.check = .ok r) {x} (hx : (x, .ok false) ∈ r.properties) :
    ∃ e f, (x, e) ∈ md.properties ∧ toLtl md.c [] false e = .ok f ∧
      ∃ (trace : List State) (j : _root_.Nat) (hj : j < trace.length),
      ((md.fairness.foldl .and f).All (fun a => valsOk? Rs a.2 = true ∧
          propAtomOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs m.vars a.1 = true) →
      ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, (∀ a b, ι a = ι b → a = b) →
      (∀ q ∈ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length), M.Wf ι q.2) →
      M.Solvable (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) ++ M.preludeScope)
        (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) →
      (∀ v, Ground v → Canon v → M.Wf ι v) →
      let b := fun i x => (((lasso trace j hj i).lookup x).map (M.ofVal ι)).getD M.default
      modelInit M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars md (b 0) ∧
      (∀ i, modelStep M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars md (b i) (b (i + 1))) ∧
      (md.fairness.foldl .and f).Sat (fun a s t pos => M.holds (atomIn M ι (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) a.2 a.1 ⟨s, t, false⟩) ↔ pos = true) b) := by
  obtain ⟨w', n, hc, hv, -, hwd⟩ := model_world h2 h3 hsub hw hmd hord
  obtain ⟨w₁, w'', -, hc'', hd'', hv'', -, hst, hen⟩ := mkModel_ctx hmd
  obtain rfl : w' = w'' := by simpa [tie_w] using congrArg Ctx.w (hc.symm.trans hc'')
  obtain ⟨-, hi, hb, hk, hak⟩ := specOk?_sound hspec
  obtain ⟨e, f, hxe, hf, trace, j, hj, hn⟩ := property_violated_model (modOk?_sound hok) hc hwd hv hcon hacon hst hen
    hd''.symm hv''.symm hi hb h hx
  exact ⟨e, f, hxe, hf, trace, j, hj, fun ha => hn (ha.imp fun _ ⟨h1, h2⟩ => ⟨valsOk?_sound h1, propAtomOk?_sound h2⟩)⟩

/-- An order of `defs` putting each after those it mentions, where one
does: a guess `laterOk?` confirms. -/
def topo (defs : List (_root_.String × List _root_.String × Expr)) : List _root_.String := Id.run do
  let names := defs.map (·.1)
  let mut placed : List _root_.String := []
  let mut rest := defs
  for _ in [0:defs.length] do
    match rest.find? (fun q => names.all fun y => placed.contains y || (y == q.1 && !q.2.1.isEmpty) ||
        !mentions? y q.2.2) with
    | some q =>
      placed := placed ++ [q.1]
      rest := rest.filter (·.1 != q.1)
    | none => pure ()
  pure (placed ++ rest.map (·.1))

/-- Which definitions of `defs` are sets (`S`) and which are read only as
recursive functions or not at all (`Rs`: of the rest, those outside
`Core`, operators too): a guess `modOk?` confirms. -/
def setsOf (θ : Kinds) (defs : List (_root_.String × List _root_.String × Expr)) : List _root_.String × List _root_.String :=
  Id.run do
  let N := (defs.filter fun q => q.2.1.isEmpty && match q.2.2 with
    | .bind .recfcn _ (.name "Nat") (.letIn _ [] (.name "$self") _) => true
    | _ => false).map (·.1)
  let mut S := N
  let mut Rs := N
  for _ in [0:2 * defs.length + 2] do
    S := N ++ (defs.filter fun q => q.2.1.isEmpty && !N.contains q.1 && !core? θ (opsOf defs S) N q.2.2 &&
      setE? θ (opsOf defs S) N q.2.2).map (·.1)
    Rs := N ++ (defs.filter fun q => !N.contains q.1 && !(q.2.1.isEmpty && S.contains q.1) &&
      !core? θ (opsIn q.2.1 (θ q.1) ++ opsOf defs S) Rs q.2.2 &&
      !(θ.sets q.1 && setE? θ (opsIn q.2.1 (θ q.1) ++ opsOf defs S) Rs q.2.2)).map (·.1)
  pure (S, Rs)

/-- The subexpressions of `e`, `e` first. -/
partial def subs (e : Expr) : List Expr := e :: match e with
  | .op _ args => args.flatMap subs
  | .bind _ _ s body => subs s ++ subs body
  | .lambda _ body => subs body
  | .record fs | .recordSet fs => fs.flatMap (subs ·.2)
  | .except f us => subs f ++ us.flatMap fun (ks, v) => ks.flatMap subs ++ subs v
  | .letIn _ _ d body => subs d ++ subs body
  | .case arms other => arms.flatMap (fun (p, a) => subs p ++ subs a) ++ (other.map subs).getD []
  | _ => []

/-- Each operator's parameters, whether each is an operator: those its
body applies; and whether it is a set, its body a set expression but
not `Core`. A guess the checkers above check. -/
def kindsOf (defs : List (_root_.String × List _root_.String × Expr)) : Kinds :=
  let all := defs ++ defs.flatMap fun q => (subs q.2.2).filterMap fun
    | .letIn y ps d _ => some (y, ps, d)
    | _ => none
  let θ : Kinds := { params := fun x => match all.find? (·.1 == x) with
    | some (_, ps, d) => ps.map fun p => (subs d).any fun | .op o (_ :: _) => o == p | _ => false
    | none => [] }
  let O := opsOf defs (setsOf θ defs).1
  { θ with sets := fun x => match defs.find? (·.1 == x) with
    | some (_, ps@(_ :: _), d) => !core? θ (opsIn ps (θ x) ++ O) [] d && setE? θ (opsIn ps (θ x) ++ O) [] d
    | _ => false }

/-- The order, sets and opaque definitions the `model_` theorems above
take, where the module (flattened, as `ref model` reads it), the
configuration and what `ref model` checks of them are of the fragment. -/
def fragmentOf? (m : Module) (cfg : Config) (w : World) (md : Ref.Model) :
    Option (List _root_.String × List _root_.String × List _root_.String) :=
  let all := substDefs cfg.allSubsts m.defs ++ m.defs
  let order := topo ((all.foldl (fun acc q => if acc.any (·.1 == q.1) then acc else acc ++ [q]) []).filter
    fun q => !decide (q.1 ∈ cfg.consts.map (·.1)))
  let defs := reorder all order
  let θ := kindsOf defs
  let S := (setsOf θ defs).1
  let Rs := (setsOf θ defs).2
  if cfg.modConsts.isEmpty && cfg.rows.isEmpty &&
    cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.consts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) &&
    all.all (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.consts.map (·.1))) &&
    modOk? θ (constsOf w.defs all.length) defs m.vars S Rs && specOk? θ (opsOf defs S) Rs defs md
  then some (order, S, Rs) else none

/-- What `fragmentOf?` finds meets the premises the `model_` theorems
share. -/
theorem fragmentOf?_sound {m : Module} {cfg : Config} {w : World} {md : Ref.Model} {order S Rs : List _root_.String}
    (h : fragmentOf? m cfg w md = some (order, S, Rs)) :
    cfg.modConsts = [] ∧ cfg.rows = [] ∧
    cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.consts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true ∧
    (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.consts.map (·.1))) = true ∧
    modOk? (kindsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order))
      (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)
      (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true ∧
    specOk? (kindsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order))
      (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true := by
  unfold fragmentOf? at h
  dsimp only at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hc
    obtain ⟨⟨⟨⟨⟨h2, h3⟩, hs⟩, ho⟩, hm⟩, hp⟩ := hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨h2, h3, hs, ho, hm, hp⟩
  · cases h

/-- `m` and `cfg` with each override of an operator of the language or
a standard module, `Seq <- D` or `Nat <- D` of `m`'s definition `D`, as
`D` written in its place: TLC reads the module so, and the fragment's
operators keep their meaning. An override is left where `m` binds either
name or `D` mentions the one it overrides. -/
def overrides (m : Module) (cfg : Config) : Module × Config :=
  cfg.substs.foldl (fun (m, cfg) (x, y) =>
    let binds := (m.defs.flatMap (fun q => q.2.1 ++ q.2.2.bound) ++ m.assumes.flatMap Expr.bound).any
      fun z => z == x || z == y
    let r (e : Expr) : Expr := e.rename fun z => if z == x then some (·.elim (.name y) (.op y)) else none
    match m.defs.lookup y with
    | some (_, d) =>
      if decide (x ∈ reserved) && !binds && (r d).same d then
        ({ m with defs := m.defs.map (fun (z, ps, e) => (z, ps, r e)), assumes := m.assumes.map r },
         { cfg with substs := cfg.substs.filter (· != (x, y)) })
      else (m, cfg)
    | none => (m, cfg)) (m, cfg)

/-- Of `e`, which `core?` refuses, the least part neither `core?` nor
`setE?` takes: where the fragment stops, within the definition `defs`
has of a name it calls; with the parts it lies in, innermost first. -/
partial def coreWhy (θ : Kinds) (defs : List (_root_.String × List _root_.String × Expr))
    (O R : List _root_.String) (e : Expr) : List Expr :=
  -- each part, with the names it adds to `O` and to `R`
  let kids : List (List _root_.String × List _root_.String × Expr) := match e with
    | .op _ args => args.map fun a => match a with
      | .lambda _ b => ([], [], b)
      | a => ([], [], a)
    | .bind .recfcn _ s (.letIn f _ _ body) => [([], [], s), ([f], [f], body)]
    | .bind _ _ s body => [([], [], s), ([], [], body)]
    | .letIn x ps d body => [([], [], d), (if ps.isEmpty && core? θ O R d then [] else [x], [], body)]
    | .record fs => fs.map (([], [], ·.2))
    | .except f us => ([], [], f) :: us.flatMap fun q => (q.1 ++ [q.2]).map (([], [], ·))
    | .case arms other => arms.flatMap (fun a => [([], [], a.1), ([], [], a.2)]) ++ other.toList.map (([], [], ·))
    | _ => []
  match kids.find? fun (o, r, k) => !core? θ (o ++ O) (r ++ R) k && !setE? θ (o ++ O) (r ++ R) k with
  | some (o, r, k) => coreWhy θ defs (o ++ O) (r ++ R) k ++ [e]
  | none =>
    let callee := match e with
      | .name x | .op x _ => defs.find? (·.1 == x)
      | _ => none
    match callee with
    | some (x, ps, d) => coreWhy θ (defs.filter (·.1 != x)) (opsIn ps (θ x) ++ O) R d ++ [e]
    | none => [e]

/-- The first of `es` TLA⁺ writes, cut short. -/
def shortly (es : List Expr) : _root_.String :=
  match es.findSome? print with
  | some s => if s.length ≤ 60 then s else (s.take 57).toString ++ "..."
  | none => "a part"

/-- Where `fragmentOf?` finds `m`, `cfg` and what `ref model` checks of
them not of the fragment, the first part that is not. -/
def fragmentWhy (m : Module) (cfg : Config) (w : World) (md : Ref.Model) : _root_.String :=
  let all := substDefs cfg.allSubsts m.defs ++ m.defs
  let consts := cfg.consts.map (·.1)
  let order := topo ((all.foldl (fun acc q => if acc.any (·.1 == q.1) then acc else acc ++ [q]) []).filter
    fun q => !decide (q.1 ∈ consts))
  let defs := reorder all order
  let θ := kindsOf defs
  let S := (setsOf θ defs).1
  let Rs := (setsOf θ defs).2
  let O := opsOf defs S
  if !cfg.modConsts.isEmpty then "a constant of an instance the configuration sets" else
  if !cfg.rows.isEmpty then "an operator the configuration defines by rows" else
  match cfg.allSubsts.find? (fun p => decide (p.2 ∈ consts) || !decide (p.2 ∈ m.defs.map (·.1))) with
  | some (x, y) => s!"the substitution {x} <- {y}"
  | none =>
  match all.find? (fun q => !decide (q.1 ∈ order) && !decide (q.1 ∈ consts)) with
  | some q => s!"{q.1}, which applies itself through others"
  | none =>
  match defs.find? (fun q => !defOk? θ defs S Rs q) with
  | some q => s!"the definition {q.1}"
  | none =>
  match all.find? (fun q => decide (q.1 ∈ reserved)) with
  | some q => s!"the override of {q.1}"
  | none =>
  let Γ := constsOf w.defs all.length
  match Γ.find? (fun p => decide (p.1 ∈ reserved) || decide (p.1 ∈ defs.map (·.1)) || !groundCanon? p.2) with
  | some p => s!"the constant {p.1}"
  | none =>
  if !modOk? θ Γ defs m.vars S Rs then "a name the module defines or binds" else
  if md.univ.isSome then "the universe" else
  match md.init.find? (!initOk? θ O Rs ·) with
  | some (.atom (e, []) _) => s!"{shortly (coreWhy θ defs O Rs e)} in the initial predicate"
  | some _ => "the initial predicate"
  | none =>
  match md.box.find? (fun a => !(a.2.isEmpty && core? θ O Rs a.1)) with
  | some (e, []) => s!"{shortly (coreWhy θ defs O Rs e)} in the next-state action"
  | some _ => "the next-state action"
  | none =>
  if !md.constraints.all (invOk? θ O Rs defs) then "a constraint" else "an action constraint"

/-- Of each verdict `ref model` gives of `m` and `cfg`, whether a theorem
above says it is right in every model of TLAPS's axioms: the invariants,
deadlock and each property, one line each. -/
def proofReport (m : Module) (cfg : Config) (w : World) (md : Ref.Model) : List _root_.String :=
  match fragmentOf? m cfg w md with
  | none => [s!"not proved: {fragmentWhy m cfg w md} is not of the fragment"]
  | some (order, S, Rs) =>
    let θ := kindsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order)
    let defs := reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order
    let O := opsOf defs S
    let atoms : Ltl (Expr × Env) → List (Expr × Env) := fun f =>
      let rec go : Ltl (Expr × Env) → List (Expr × Env)
        | .atom a _ => [a] | .tt | .ff => []
        | .and f g | .or f g => go f ++ go g
        | .always f | .eventually f => go f
      go f
    -- `Solvable` holds of a module none of whose definitions applies itself (`solvable`).
    let recur := if (substDefs cfg.allSubsts m.defs ++ m.defs).any (fun q => mentions? q.1 q.2.2) then
      " its recursive operators have solutions" else ""
    let proved := if recur.isEmpty then "proved" else "proved where" ++ recur
    md.invariants.map (fun (x, e) =>
      if invOk? θ O Rs defs e then s!"invariant {x} {proved}" else s!"invariant {x} not proved") ++
    (if md.deadlock then
      [if nextOk? θ O Rs md then s!"deadlock {proved}" else "deadlock not proved"] else []) ++
    md.properties.map fun (x, e) =>
      match toLtl md.c [] false e with
      | .ok f =>
        if (atoms (md.fairness.foldl .and f)).all (fun a => valsOk? Rs a.2 && propAtomOk? θ O Rs m.vars a.1) then
          if md.constraints.isEmpty && md.actionConstraints.isEmpty then s!"property {x} {proved}"
          else s!"property {x} proved where it holds" ++ (if recur.isEmpty then "" else " and" ++ recur)
        else s!"property {x} not proved"
      | .error _ => s!"property {x} not proved"

end Ref.Spec.Model
