import Manyanlib.Ref.Spec.Complete
import Manyanlib.Ref.Print

/-!
# Deciding the fragment

Checkers that decide whether an expression, a module, and what `ref
model` checks of it are of the fragment the proofs cover, each proved to
answer `true` only where they are (`predOnly?_sound`).
-/
namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref

variable {θ : Kinds}

/-- Whether `e` is `f[x - j]`, `1 <= j <= k`. -/
def isPred (f x : _root_.String) (k : _root_.Nat) : Expr → Bool
  | .op o [.name g, .op m [.name y, .int n]] =>
    o == "app" && g == f && m == "-" && y == x && decide (1 ≤ n) && decide (n ≤ (k : _root_.Int))
  | _ => false

theorem isPred_eq {f x : _root_.String} {k : _root_.Nat} {e : Expr} (h : isPred f x k e = true) :
    ∃ j : _root_.Nat, 1 ≤ j ∧ j ≤ k ∧ e = .op "app" [.name f, .op "-" [.name x, .int (j : _root_.Int)]] := by
  unfold isPred at h
  split at h
  · rename_i o g m y n
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, h1⟩, h2⟩ := h
    exact ⟨n.toNat, by omega, by omega, by rw [Int.toNat_of_nonneg (by omega)]⟩
  · cases h

/-- Whether `e` applies `f` only at `x - j`, `1 <= j <= k` (`PredOnly`). -/
def predOnly? (f x : _root_.String) (k : _root_.Nat) : Expr → Bool
  | .bool _ | .int _ | .str _ => true
  | .name y => y != f && y != "$self"
  | .op o args => isPred f x k (.op o args) ||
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

theorem predOnly?_sound_n {f x : _root_.String} {k : _root_.Nat} :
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
      rcases h with hp | ⟨⟨ho1, ho2⟩, ha⟩
      · obtain ⟨j, hj1, hjk, e⟩ := isPred_eq hp; rw [e]; exact .pred hj1 hjk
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

theorem predOnly?_sound {f x : _root_.String} {k : _root_.Nat} {e : Expr} (h : predOnly? f x k e = true) :
    PredOnly f x k e :=
  predOnly?_sound_n _ (Nat.lt_succ_self _) h

/-- The guard of `IF guard THEN a ELSE b` that `natIf` writes. -/
def natGuard? (y : _root_.String) : Expr → Option NatGuard
  | .op "=" [.name y', .int 0] => if y' == y then some .zero else none
  | .op "<" [.name y', .int c] => if y' == y && decide (0 ≤ c) then some (.lt c.toNat) else none
  | _ => none

theorem natGuard?_eq {y : _root_.String} {g : Expr} {γ : NatGuard} (h : natGuard? y g = some γ) : g = γ.expr y := by
  unfold natGuard? at h
  split at h
  · split at h
    · rename_i e; cases h; simp only [beq_iff_eq] at e; subst e; rfl
    · cases h
  · rename_i y' c
    split at h
    · rename_i e
      cases h
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at e
      obtain ⟨rfl, hc⟩ := e
      simp [NatGuard.expr, Int.toNat_of_nonneg hc]
    · cases h
  · cases h

/-- Whether `i` is `IF guard THEN a ELSE b` (`natIf`), `f` applied in `a` nowhere and in `b` only at `x - j`,
`1 <= j <= c`. -/
def natBody? (f y : _root_.String) : Expr → Bool
  | .op ifo [g, a, b] => ifo == "IF" && match natGuard? y g with
      | some γ => predOnly? f y 0 a && predOnly? f y γ.bound b
      | none => false
  | _ => false

theorem natBody?_sound {f y : _root_.String} {i : Expr} (h : natBody? f y i = true) :
    ∃ γ a b, i = natIf y γ a b ∧ PredOnly f y 0 a ∧ PredOnly f y γ.bound b := by
  unfold natBody? at h
  split at h
  · rename_i ifo g a b
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    split at h
    · rename_i γ hγ
      simp only [Bool.and_eq_true] at h
      rw [natGuard?_eq hγ]
      exact ⟨γ, a, b, rfl, predOnly?_sound h.1, predOnly?_sound h.2⟩
    · cases h
  · cases h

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

/-- Whether each parameter of `ps` that `x` may be passed a set-valued operator for is a set (`setAt`). -/
def parSets? (θ : Kinds) (x : _root_.String) (ps : List _root_.String) : Bool :=
  (List.range ps.length).all fun j => match ps[j]? with
    | some p => !setAt θ x j || (θ.sets p && !θ.recs p)
    | none => true

theorem parSets?_sound {θ : Kinds} {x : _root_.String} {ps : List _root_.String} (h : parSets? θ x ps = true) :
    ∀ j p, ps[j]? = some p → setAt θ x j = true → θ.sets p = true ∧ θ.recs p = false := by
  intro j p hp hs
  simp only [parSets?, List.all_eq_true, List.mem_range] at h
  have := h j (List.getElem?_eq_some_iff.1 hp).1
  simpa [hp, hs] using this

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
      !decide (g ∈ R) && !θ.sets g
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
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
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

/-- Every name `e` mentions is one it names (`namesIn`). -/
theorem mentions_namesIn {z : _root_.String} {e : Expr} (h : Mentions z e) : z ∈ namesIn e := by
  induction h with
  | name => rw [namesIn]; simp
  | op => rw [namesIn]; simp
  | arg ha _ ih => rw [namesIn]; exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨⟨_, ha⟩, List.mem_attach _ _, ih⟩)
  | bindSet _ ih => rw [namesIn]; simp [ih]
  | bindBody _ _ ih => rw [namesIn]; simp [ih]
  | select e => rw [namesIn]; simp [e]
  | param hp => rw [namesIn]; simp [hp]
  | letDef _ ih => rw [namesIn]; simp [ih]
  | letBody _ _ ih => rw [namesIn]; simp [ih]
  | field hf _ ih =>
    rw [namesIn]; exact List.mem_flatMap.2 ⟨⟨_, hf⟩, List.mem_attach _ _, ih⟩
  | fieldSet hf _ ih =>
    rw [namesIn]; exact List.mem_flatMap.2 ⟨⟨_, hf⟩, List.mem_attach _ _, ih⟩
  | exceptFcn _ ih => rw [namesIn]; simp [ih]
  | exceptKey hq hk _ ih =>
    rw [namesIn]; refine List.mem_append_right _ (List.mem_flatMap.2 ⟨⟨_, hq⟩, List.mem_attach _ _, ?_⟩)
    exact List.mem_append_left _ (List.mem_flatMap.2 ⟨⟨_, hk⟩, List.mem_attach _ _, ih⟩)
  | exceptVal hq _ ih =>
    rw [namesIn]; refine List.mem_append_right _ (List.mem_flatMap.2 ⟨⟨_, hq⟩, List.mem_attach _ _, ?_⟩)
    exact List.mem_append_right _ ih
  | guard ha _ ih =>
    unfold namesIn; refine List.mem_append_left _ (List.mem_flatMap.2 ⟨⟨_, ha⟩, List.mem_attach _ _, ?_⟩)
    exact List.mem_append_left _ ih
  | arm ha _ ih =>
    unfold namesIn; refine List.mem_append_left _ (List.mem_flatMap.2 ⟨⟨_, ha⟩, List.mem_attach _ _, ?_⟩)
    exact List.mem_append_right _ ih
  | other _ ih => rw [namesIn]; simp [ih]
  | lamParam hp => rw [namesIn]; simp [hp]
  | lamBody _ ih => rw [namesIn]; simp [ih]

/-- Whether no argument of a call is an operator's name or a `LAMBDA`, where `\cdot` is read beside a recursive operator
(`Kinds.cdotU`): `EnvRep.raise_unread` then meets no operator parameter. -/
def noOpArgs? (θ : Kinds) (O : List _root_.String) (args : List Expr) : Bool :=
  !θ.cdotU || args.all fun a => !opArgLike O a

theorem noOpArgs?_sound {θ : Kinds} {O : List _root_.String} {args : List Expr} (h : noOpArgs? θ O args = true) :
    θ.cdotU = true → ∀ a ∈ args, opArgLike O a = false := fun hc a ha => by
  simp only [noOpArgs?, hc, Bool.not_true, Bool.false_or, List.all_eq_true, Bool.not_eq_true'] at h
  exact h a ha

mutual
/-- Whether `e` is of the fragment `Core θ O R`. -/
def core? (θ : Kinds) (O R : List _root_.String) : Expr → Bool
  | .bool _ | .int _ | .str _ => true
  | .name x => !decide (x ∈ reserved) && !decide (x ∈ ["Nat", "Int", "STRING", "$any", "TRUE", "FALSE"]) &&
      !decide (x ∈ O) && !decide (x ∈ R)
  | .op o args =>
    ((decide (o ∈ coreOps) || decide ((o, args.length) ∈ preOps)) &&
      args.attach.all fun ⟨a, _⟩ => core? θ O R a) ||
    (decide (o ∈ O) && !decide (o ∈ R) && !θ.sets o && kindsFit? θ O R o args && argsKind? θ O R o 0 args &&
      (args.attach.all fun ⟨a, _⟩ => opArgLike O a || setE? θ O R a) && lamsOk? θ O R o 0 args && noOpArgs? θ O args) ||
    match args with
    | [a] => ((o == "'" || o == "UNCHANGED") && core? θ O R a) || (o == "ENABLED" && (θ.enab || θ.flat) && core? θ O R a) ||
        ((o == "Cardinality" || o == "IsFiniteSet" || o == "PrintT") && setE? θ O R a)
    | [a, b] => ((o == "\\in" || o == "\\notin") && core? θ O R a && setE? θ O R b) ||
        (o == "\\subseteq" && setE? θ O R a && setE? θ O R b) ||
        ((o == "=" || o == "#") && setE? θ O R a && setE? θ O R b) ||
        ((o == "[A]_" || o == "<<A>>_") && core? θ O R a && (core? θ O R b || builtinSet b)) ||
        ((o == "=" || o == "#") && fcnE? θ O R a && fcnE? θ O R b) ||
        ((o == "=" || o == "#") && partL? θ O R a && partL? θ O R b) ||
        ((o == "\\in" || o == "\\notin") && partE? θ O R a && partMem? θ O R b) ||
        ((o == "=" || o == "#") && setsM? θ O R a && setsM? θ O R b) ||
        (o == "\\cdot" && θ.enab && core? θ O R a && core? θ O R b) ||
        (o == "\\cdot" && θ.cdotU && (namesIn a).all θ.ag && (namesIn b).all θ.ag && core? θ O R a && core? θ O R b) ||
        match a with
        | .name f => o == "app" && decide (f ∈ O) && decide (f ∈ R) && core? θ O R b
        | .except _ _ => o == "app" && fcnE? θ O R a && core? θ O R b
        | .bind .fcn y s body => o == "app" && !decide (y ∈ reserved) && !decide (y ∈ R) && setE? θ O R s &&
            core? θ O R body && !mentions? "$self" body && core? θ O R b
        | _ => false
    | _ => false
  | .bind b y s body => !decide (y ∈ reserved) && !decide (y ∈ R) &&
    if s matches .name "$any" then
      core? θ O R body &&
        match hu : unbindParts? b y body with
        | some (S, el, P) => (if el then setE? θ O R S else core? θ O R S) && core? θ O R P
        | none => match b with | .all | .ex => true | _ => false
    else
    match b with
    | .recfcn =>
      match body with
      | .letIn f ps (.name z) b' => ps.isEmpty && z == "$self" && !decide (f ∈ reserved) && !θ.fcns f && !θ.flat && !θ.cdotU &&
          (core? θ O R s || (setE? θ O R s && !(Expr.letIn f [] (.name "$self") b').byPred y)) &&
          core? θ (f :: O) (f :: R) b'
      | _ => false
    | .select => core? θ O R s && core? θ O R body
    | _ => ((if quantB b then setE? θ O R s else core? θ O R s) ||
        (b == .fcn && match hs : s with
          | .op o Ss => o == "\\X" && Ss.attach.all fun ⟨a, _⟩ => core? θ O R a
          | _ => false)) && core? θ O R body
  | .letIn x ps d body => !θ.cdotU && !decide (x ∈ reserved) &&
    if ps.isEmpty then
      (!decide (x ∈ R) && core? θ O R d && core? θ O R body) ||
      (!decide (x ∈ R) && setE? θ O R d && core? θ (x :: O) R body) ||
      match d with
      | .bind .fcn y s' e' => !decide (x ∈ R) && θ.fcns x && !decide (y ∈ reserved) && !decide (y ∈ exceptNames) &&
          !decide (y ∈ R) && setE? θ O R s' && core? θ O R e' && !mentions? "$self" e' && core? θ (x :: O) (x :: R) body
      | .bind .recfcn y (.name nat) (.letIn g qs (.name self) i) =>
        nat == "Nat" && g == x && qs.isEmpty && self == "$self" && !θ.fcns g && !θ.flat && !decide (y ∈ reserved) && !decide (y ∈ R) &&
          y != x && core? θ (x :: O) (x :: R) i && core? θ (x :: O) (x :: R) body && natBody? x y i
      | _ => false
    else ps.all (fun p => !decide (p ∈ reserved) && !decide (p ∈ R)) && (opsIn ps (θ x)).all (firstOrder? θ) && parSets? θ x ps &&
      (if θ.sets x then !θ.recs x && setE? θ (opsIn ps (θ x) ++ O) R d else core? θ (opsIn ps (θ x) ++ O) R d) &&
        core? θ (x :: O) R body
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
    | (apply Prod.Lex.left; have := unbindParts?_size ‹unbindParts? _ _ _ = some _›; simp at *; omega)

/-- Whether `e` is a set expression of the fragment, `SetE θ O R`. -/
def setE? (θ : Kinds) (O R : List _root_.String) : Expr → Bool
  | .name x => core? θ O R (.name x) ||
      (!decide (x ∈ reserved) && !decide (x ∈ ["Nat", "Int", "STRING", "$any", "TRUE", "FALSE"]) && !decide (x ∈ R)) ||
      x == "Nat" || x == "Int" || x == "STRING"
  | .op o args => core? θ O R (.op o args) || (o == "\\X" && args.attach.all fun ⟨a, _⟩ => setE? θ O R a) ||
    (decide (o ∈ O) && !decide (o ∈ R) && kindsFit? θ O R o args && argsKind? θ O R o 0 args &&
      (args.attach.all fun ⟨a, _⟩ => opArgLike O a || setE? θ O R a) && lamsOk? θ O R o 0 args && noOpArgs? θ O args) ||
    match args with
    | [a] => (o == "SUBSET" || o == "Seq" || o == "'") && setE? θ O R a ||
        o == "UNION" && (match a with
          | .bind .map y s b => !decide (y ∈ reserved) && !decide (y ∈ R) && setE? θ O R s && setE? θ O R b
          | .op "{}" bs => bs.attach.all fun ⟨b, _⟩ => setE? θ O R b
          | _ => setE? θ O R a) ||
        o == "DOMAIN" && ((match a with
          | .bind .fcn y s b => !decide (y ∈ reserved) && !decide (y ∈ R) && setE? θ O R s && core? θ O R b
          | _ => false) || fcnE? θ O R a)
    | [a, b] => (o == "->" && setE? θ O R a && setE? θ O R b) ||
        (decide (o ∈ ["\\cup", "\\cap", "\\"]) && setE? θ O R a && setE? θ O R b) ||
        match a with
        | .bind .fcn y s' body => o == "app" && !decide (y ∈ reserved) && !decide (y ∈ R) && setE? θ O R s' &&
            setE? θ O R body && !mentions? "$self" body && core? θ O R b
        | .op "<<>>" bs => o == "app" && (bs.attach.all fun ⟨e, _⟩ => setE? θ O R e) && core? θ O R b
        | .record fs => o == "app" && (fs.attach.all fun ⟨fe, _⟩ => setE? θ O R fe.2) && core? θ O R b
        | .except f [([k], c)] => o == "app" && partE? θ O R f && core? θ O R k && (isAt c || setE? θ O R c && plain c) &&
            core? θ O R b
        | _ => false
    | [p, a, b] => o == "IF" && core? θ O R p && setE? θ O R a && setE? θ O R b
    | _ => false
  | .recordSet fs => fs.attach.all fun ⟨fe, _⟩ => setE? θ O R fe.2
  | .bind b x s p => core? θ O R (.bind b x s p) ||
      (b matches .filter) && !decide (x ∈ reserved) && !decide (x ∈ R) && setE? θ O R s && core? θ O R p
  | .letIn x ps d body => core? θ O R (.letIn x ps d body) || !θ.cdotU && !decide (x ∈ reserved) &&
    if ps.isEmpty then
      (!decide (x ∈ R) && core? θ O R d && setE? θ O R body) ||
      (!decide (x ∈ R) && setE? θ O R d && setE? θ (x :: O) R body)
    else ps.all (fun p => !decide (p ∈ reserved) && !decide (p ∈ R)) && (opsIn ps (θ x)).all (firstOrder? θ) && parSets? θ x ps &&
      (if θ.sets x then !θ.recs x && setE? θ (opsIn ps (θ x) ++ O) R d else core? θ (opsIn ps (θ x) ++ O) R d) &&
        setE? θ (x :: O) R body
  | .case arms other => core? θ O R (.case arms other) ||
      ((arms.attach.all fun ⟨a, _⟩ => core? θ O R a.1 && setE? θ O R a.2) &&
        match other with
        | some o => setE? θ O R o
        | none => true)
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
    | (apply Prod.Lex.left; have := List.sizeOf_lt_of_mem ‹_ ∈ bs›; simp at *; omega)
    | (apply Prod.Lex.left; have := List.sizeOf_lt_of_mem ‹_ ∈ arms›; cases a; simp at *; omega)

/-- Whether `e` is a function of the fragment, `FcnE θ O R`. -/
def fcnE? (θ : Kinds) (O R : List _root_.String) : Expr → Bool
  | .name f => (decide (f ∈ O) && decide (f ∈ R) && θ.fcns f) || core? θ O R (.name f)
  | .except f us => (!decide ("@" ∈ R) && fcnE? θ O R f &&
      us.attach.all fun ⟨q, _⟩ => !q.1.isEmpty && (q.1.attach.all fun ⟨k, _⟩ => core? θ O R k) && core? θ O R q.2) ||
    core? θ O R (.except f us)
  | .bind .fcn y s body => (!decide (y ∈ reserved) && !decide (y ∈ exceptNames) && !decide (y ∈ R) && setE? θ O R s &&
      core? θ O R body && !mentions? "$self" body) || core? θ O R (.bind .fcn y s body)
  | e => core? θ O R e
termination_by e => (sizeOf e, 2)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.right; omega)
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.left; have := List.sizeOf_lt_of_mem ‹_ ∈ us›; omega)
    | (apply Prod.Lex.left; have h1 := List.sizeOf_lt_of_mem ‹_ ∈ us›; have h2 := List.sizeOf_lt_of_mem ‹_ ∈ q.1›;
       cases q; simp at *; omega)
    | (apply Prod.Lex.left; have := List.sizeOf_lt_of_mem ‹_ ∈ us›; cases q; simp at *; omega)

/-- Whether the arguments `as` of a call of `o`, from the `j`th, that are no operators are as `ArgFit` has
them: `Core` where `o`'s parameter is no operator's, else a set expression that is no name but `Nat`, `Int` or `STRING`. -/
def argsKind? (θ : Kinds) (O R : List _root_.String) (o : _root_.String) : _root_.Nat → List Expr → Bool
  | _, [] => true
  | j, a :: as => (opArgLike O a || core? θ O R a ||
      ((match a with | .name g => decide (g ∈ ["Nat", "Int", "STRING"]) | _ => true) && setE? θ O R a && kindAt θ o j)) &&
    argsKind? θ O R o (j + 1) as
termination_by _ as => (sizeOf as, 8)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.right; omega)
    | (apply Prod.Lex.left; omega)

/-- Whether the lambdas among the arguments `as` of a call of `o`, from the `j`th, have the bodies `LamFit` asks: a set
expression where the parameter may be set-valued, else `Core`. -/
def lamsOk? (θ : Kinds) (O R : List _root_.String) (o : _root_.String) : _root_.Nat → List Expr → Bool
  | _, [] => true
  | j, .lambda _ b :: as => (if setAt θ o j then setE? θ O R b else core? θ O R b) && lamsOk? θ O R o (j + 1) as
  | j, _ :: as => lamsOk? θ O R o (j + 1) as
termination_by _ as => (sizeOf as, 8)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.right; omega)
    | (apply Prod.Lex.left; omega)

/-- Whether `e` is a tuple, a record or a function of set expressions, `PartE θ O R`. -/
def partE? (θ : Kinds) (O R : List _root_.String) : Expr → Bool
  | .op "<<>>" bs => bs.attach.all fun ⟨b, _⟩ => setE? θ O R b
  | .record fs => fs.attach.all fun ⟨fe, _⟩ => setE? θ O R fe.2
  | .bind .fcn y s body => !decide (y ∈ reserved) && !decide (y ∈ R) && core? θ O R s && setE? θ O R body
  | .except f [([k], c)] => partE? θ O R f && core? θ O R k && (isAt c || setE? θ O R c && plain c)
  | .letIn x ps d body => !θ.cdotU && !ps.isEmpty && !decide (x ∈ reserved) &&
    ps.all (fun p => !decide (p ∈ reserved) && !decide (p ∈ R)) && (opsIn ps (θ x)).all (firstOrder? θ) && parSets? θ x ps &&
      (if θ.sets x then !θ.recs x && setE? θ (opsIn ps (θ x) ++ O) R d else core? θ (opsIn ps (θ x) ++ O) R d) &&
      partE? θ (x :: O) R body
  | _ => false
termination_by e => (sizeOf e, 3)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.left; have := List.sizeOf_lt_of_mem ‹_ ∈ bs›; omega)
    | (apply Prod.Lex.left; have := List.sizeOf_lt_of_mem ‹_ ∈ fs›; cases fe; simp at *; omega)
    | (apply Prod.Lex.left; omega)

/-- Whether `e` is of `PartL θ O R`: one of `PartE`, or a function `[x \in S |-> e]` of set expressions. -/
def partL? (θ : Kinds) (O R : List _root_.String) : Expr → Bool
  | .bind .fcn y s body => (!decide (y ∈ reserved) && !decide (y ∈ R) && setE? θ O R s && setE? θ O R body) ||
      partE? θ O R (.bind .fcn y s body)
  | e => partE? θ O R e
termination_by e => (sizeOf e, 4)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.right; omega)
    | (apply Prod.Lex.left; omega)

/-- Whether `e` is of `PartSetE θ O R`: `{p1, ..., pn}` of `partE?`, or a `\cup`, `\cap` or `\` of two. -/
def partSet? (θ : Kinds) (O R : List _root_.String) : Expr → Bool
  | .op "{}" bs => bs.attach.all fun ⟨b, _⟩ => partE? θ O R b
  | .op "\\cup" [a, b] | .op "\\cap" [a, b] | .op "\\" [a, b] => partSet? θ O R a && partSet? θ O R b
  | _ => false
termination_by e => (sizeOf e, 5)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.left; have := List.sizeOf_lt_of_mem ‹_ ∈ bs›; omega)
    | (apply Prod.Lex.left; omega)
/-- Whether `e` is of `SetsE θ O R`: `{S1, ..., Sn}` of `setE?` sets. -/
def setsE? (θ : Kinds) (O R : List _root_.String) : Expr → Bool
  | .op "{}" bs => bs.attach.all fun ⟨b, _⟩ => setE? θ O R b
  | _ => false
termination_by e => (sizeOf e, 8)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.left; have := List.sizeOf_lt_of_mem ‹_ ∈ bs›; omega)
    | (apply Prod.Lex.left; omega)

/-- Whether `e` is of `SetsE θ O R`: `{S1, ..., Sn}` or `{S : y \in s}` of `setE?` sets. -/
def setsM? (θ : Kinds) (O R : List _root_.String) : Expr → Bool
  | .bind .map y s b => !decide (y ∈ reserved) && !decide (y ∈ R) && setE? θ O R s && setE? θ O R b
  | e => setsE? θ O R e
termination_by e => (sizeOf e, 9)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; omega)

/-- Whether `b` is a set of sets `PartMemE` asks `\in` of: a `core?` set or `SUBSET T` of a `setE?` `T`. -/
def elemSet? (θ : Kinds) (O R : List _root_.String) (b : Expr) : Bool :=
  core? θ O R b || match b with
    | .op "SUBSET" [t] => setE? θ O R t
    | _ => false
termination_by (sizeOf b, 7)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.right; omega)
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.left; simp at *; omega)

/-- Whether `e` is of `PartFunE θ O R`: `[A -> B]` of a `setE?` set `A` and an `elemSet?` `B`, or `Seq(B)` of one. -/
def partFun? (θ : Kinds) (O R : List _root_.String) : Expr → Bool
  | .op "->" [a, b] => setE? θ O R a && elemSet? θ O R b
  | .op "Seq" [b] => elemSet? θ O R b
  | _ => false
termination_by e => (sizeOf e, 6)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.right; omega)
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.left; simp at *; omega)

/-- Whether `e` is of `PartMemE θ O R`: a set of `partSet?`, a `partFun?` set, or a `\cap` or `\` of a `partSet?` set and one. -/
def partMem? (θ : Kinds) (O R : List _root_.String) (e : Expr) : Bool :=
  partFun? θ O R e || partSet? θ O R e || match e with
    | .op "\\cap" [a, b] | .op "\\" [a, b] => partSet? θ O R a && partFun? θ O R b
    | _ => false
termination_by (sizeOf e, 7)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.right; omega)
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.left; simp at *; omega)
end

theorem argsKind?_get {θ : Kinds} {O R : List _root_.String} {o : _root_.String} :
    ∀ (as : List Expr) (j : _root_.Nat), argsKind? θ O R o j as = true → ∀ k a, as[k]? = some a →
      opArgLike O a = true ∨ core? θ O R a = true ∨
        ((∀ g, a = .name g → g ∈ ["Nat", "Int", "STRING"]) ∧ setE? θ O R a = true ∧ kindAt θ o (j + k) = true)
  | [], _, _, k, a, hk => by simp at hk
  | b :: as, j, h, 0, a, hk => by
    obtain rfl : b = a := by simpa using hk
    unfold argsKind? at h
    simp only [Bool.and_eq_true, Bool.or_eq_true] at h
    rcases h.1 with (h1 | h1) | h1
    · exact .inl h1
    · exact .inr (.inl h1)
    · refine .inr (.inr ⟨fun g e => ?_, h1.1.2, by simpa using h1.2⟩)
      subst e; simpa using h1.1.1
  | b :: as, j, h, k + 1, a, hk => by
    unfold argsKind? at h
    simp only [Bool.and_eq_true] at h
    rcases argsKind?_get as (j + 1) h.2 k a (by simpa using hk) with h1 | h1 | ⟨h2, h3, h4⟩
    · exact .inl h1
    · exact .inr (.inl h1)
    · exact .inr (.inr ⟨h2, h3, by rw [show j + (k + 1) = j + 1 + k by omega]; exact h4⟩)

theorem lamsOk?_get {θ : Kinds} {O R : List _root_.String} {o : _root_.String} :
    ∀ (as : List Expr) (j : _root_.Nat), lamsOk? θ O R o j as = true → ∀ k qs b, as[k]? = some (.lambda qs b) →
      (if setAt θ o (j + k) then setE? θ O R b else core? θ O R b) = true := by
  intro as
  induction as with
  | nil => intro j _ k qs b hk; simp at hk
  | cons a as ih =>
    intro j h k qs b hk
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      by_cases hs : setAt θ o j = true
      · simp only [lamsOk?, hs, ↓reduceIte, Bool.and_eq_true] at h; simpa [hs] using h.1
      · simp only [lamsOk?, hs, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h; simpa [hs] using h.1
    | succ k =>
      have h' : lamsOk? θ O R o (j + 1) as = true := by
        cases a with
        | lambda ps b' => simp only [lamsOk?, Bool.and_eq_true] at h; exact h.2
        | _ => simpa [lamsOk?] using h
      have := ih (j + 1) h' k qs b (by simpa using hk)
      rwa [show j + (k + 1) = j + 1 + k by omega]

theorem fragment?_sound_n : ∀ n, (∀ O R (e : Expr), sizeOf e < n → core? θ O R e = true → Core θ O R e) ∧
    (∀ O R (e : Expr), sizeOf e < n → setE? θ O R e = true → SetE θ O R e) ∧
    (∀ O R (e : Expr), sizeOf e < n → fcnE? θ O R e = true → FcnE θ O R e) ∧
    (∀ O R (e : Expr), sizeOf e < n → partE? θ O R e = true → PartE θ O R e)
  | 0 => ⟨fun _ _ _ hn => absurd hn (Nat.not_lt_zero _), fun _ _ _ hn => absurd hn (Nat.not_lt_zero _),
    fun _ _ _ hn => absurd hn (Nat.not_lt_zero _), fun _ _ _ hn => absurd hn (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨ihc, ihs, ihf, ihp⟩ := fragment?_sound_n n
    have hpl : ∀ O R (e : Expr), sizeOf e < n → partL? θ O R e = true → PartL θ O R e := by
      intro O R e hn h
      cases e with
      | bind b y s body =>
        cases b <;> try (simp only [partL?] at h; exact .part (ihp O R _ hn h))
        simp only [partL?, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
        rcases h with ⟨⟨⟨h1, h2⟩, hs⟩, hb⟩ | h
        · exact .fcn h1 h2 (ihs O R s (by simp at hn; omega) hs) (ihs O R body (by simp at hn; omega) hb)
        · exact .part (ihp O R _ hn h)
      | _ => simp only [partL?] at h; exact .part (ihp O R _ hn h)
    have hps : ∀ k O R (e : Expr), sizeOf e < k → k ≤ n → partSet? θ O R e = true → PartSetE θ O R e := by
      intro k
      induction k with
      | zero => intro O R e hk; omega
      | succ k ihk =>
        intro O R e hk hkn h
        cases e with
        | op o args =>
          by_cases ho : o = "{}"
          · subst ho
            simp only [partSet?, List.all_eq_true, List.mem_attach, true_implies, Subtype.forall] at h
            exact .enum fun b hb => ihp O R b (by have := List.sizeOf_lt_of_mem hb; simp at hk; omega) (h b hb)
          · by_cases hbin : o = "\\cup" ∨ o = "\\cap" ∨ o = "\\"
            · match args, h with
              | [a, b], h =>
                have h2 : partSet? θ O R a = true ∧ partSet? θ O R b = true := by
                  rcases hbin with rfl | rfl | rfl <;> simpa [partSet?] using h
                have ca := ihk O R a (by simp at hk; omega) (by omega) h2.1
                have cb := ihk O R b (by simp at hk; omega) (by omega) h2.2
                rcases hbin with rfl | rfl | rfl
                · exact .cup ca cb
                · exact .cap ca cb
                · exact .minus ca cb
              | [], h | [_], h | _ :: _ :: _ :: _, h =>
                exfalso; rcases hbin with rfl | rfl | rfl <;> simp [partSet?] at h
            · rw [not_or, not_or] at hbin
              obtain ⟨hu, hp, hm⟩ := hbin
              simp [partSet?, ho, hu, hp, hm] at h
        | _ => simp [partSet?] at h
    have hpf : ∀ O R (e : Expr), sizeOf e < n → partFun? θ O R e = true → PartFunE θ O R e := by
      intro O R e hn h
      have hel : ∀ b, sizeOf b < n → elemSet? θ O R b = true →
          Core θ O R b ∨ ∃ t, b = .op "SUBSET" [t] ∧ SetE θ O R t := fun b hb hb' => by
        unfold elemSet? at hb'
        simp only [Bool.or_eq_true] at hb'
        rcases hb' with hb' | hb'
        · exact .inl (ihc O R b hb hb')
        · cases b with
          | op o' bs =>
            by_cases ho2 : o' = "SUBSET"
            · subst ho2
              match bs, hb' with
              | [t], hb' => exact .inr ⟨t, rfl, ihs O R t (by simp at hb; omega) hb'⟩
              | [], hb' | _ :: _ :: _, hb' => simp at hb'
            · simp [ho2] at hb'
          | _ => simp at hb'
      cases e with
      | op o args =>
        by_cases ho : o = "->"
        · subst ho
          match args, h with
          | [a, b], h =>
            rw [partFun?] at h
            simp only [Bool.and_eq_true] at h
            have ca := ihs O R a (by simp at hn; omega) h.1
            rcases hel b (by simp at hn; omega) h.2 with cb | ⟨t, rfl, ct⟩
            · exact .funCore ca cb
            · exact .funSubset ca ct
          | [], h | [_], h | _ :: _ :: _ :: _, h => simp [partFun?] at h
        · by_cases hq : o = "Seq"
          · subst hq
            match args, h with
            | [b], h =>
              rw [partFun?] at h
              rcases hel b (by simp at hn; omega) h with cb | ⟨t, rfl, ct⟩
              · exact .seqCore cb
              · exact .seqSubset ct
            | [], h | _ :: _ :: _, h => simp [partFun?] at h
          · simp [partFun?, ho, hq] at h
      | _ => simp [partFun?] at h
    have hss : ∀ O R (e : Expr), sizeOf e < n → setsE? θ O R e = true → SetsE θ O R e := by
      intro O R e hn h
      cases e with
      | op o bs =>
        by_cases ho : o = "{}"
        · subst ho
          simp only [setsE?, List.all_eq_true, List.mem_attach, true_implies, Subtype.forall] at h
          exact .lit fun b hb => ihs O R b (by have := List.sizeOf_lt_of_mem hb; simp at hn; omega) (h b hb)
        · simp [setsE?, ho] at h
      | _ => simp [setsE?] at h
    have hsm : ∀ O R (e : Expr), sizeOf e < n → setsM? θ O R e = true → SetsE θ O R e := by
      intro O R e hn h
      cases e with
      | bind b y s' p =>
        cases b with
        | map =>
          simp only [setsM?, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
          obtain ⟨⟨⟨h1, h2⟩, hs⟩, hb⟩ := h
          exact .map h1 h2 (ihs O R s' (by simp at hn; omega) hs) (ihs O R p (by simp at hn; omega) hb)
        | _ => simp [setsM?, setsE?] at h
      | _ => exact hss O R _ hn (by simpa [setsM?] using h)
    have hpm : ∀ O R (e : Expr), sizeOf e < n → partMem? θ O R e = true → PartMemE θ O R e := by
      intro O R e hn h
      unfold partMem? at h
      simp only [Bool.or_eq_true] at h
      rcases h with (h | h) | h
      · exact .fun (hpf O R e hn h)
      · exact .sets (hps n O R e hn (Nat.le_refl _) h)
      · cases e with
        | op o args =>
          by_cases ho : o = "\\cap" ∨ o = "\\"
          · match args, h with
            | [a, b], h =>
              have h2 : partSet? θ O R a = true ∧ partFun? θ O R b = true := by
                rcases ho with rfl | rfl <;> simpa using h
              have ca := hps n O R a (by simp at hn; omega) (by omega) h2.1
              have cb := hpf O R b (by simp at hn; omega) h2.2
              rcases ho with rfl | rfl
              · exact .capFun ca cb
              · exact .minusFun ca cb
            | [], h | [_], h | _ :: _ :: _ :: _, h => rcases ho with rfl | rfl <;> simp at h
          · rw [not_or] at ho
            simp [ho.1, ho.2] at h
        | _ => simp at h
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
        rcases h with (⟨ho, ha⟩ | ⟨⟨⟨⟨⟨⟨⟨hO, hoR⟩, hos⟩, hkf⟩, hak⟩, ha⟩, hlo⟩, hna⟩) | h
        · have hargs : ∀ a ∈ args, Core θ O R a := fun a hm =>
            ihc O R a (by have := List.sizeOf_lt_of_mem hm; simp at hn; omega) (ha a hm)
          rcases ho with ho | ho
          · exact .op ho hargs
          · exact .pre ho hargs
        · have hsz : ∀ a ∈ args, sizeOf a < n := fun a hm => by
            have := List.sizeOf_lt_of_mem hm; simp at hn; omega
          refine .call hO (fun j a hj hl hk0 => ?_) (fun j a hj hl hk1 => ?_) (fun a hm g e hl hg => ?_)
            (fun j qs b hj hs0 => ?_) (fun j qs b hj hs1 => ?_) (kindsFit?_sound hkf) (by simpa using hoR) (by simpa using hos) (noOpArgs?_sound hna)
          · rcases argsKind?_get args 0 hak j a hj with h1 | h1 | ⟨-, -, h1⟩
            · rw [hl] at h1; cases h1
            · exact ihc O R a (hsz a (List.mem_of_getElem? hj)) h1
            · rw [Nat.zero_add, hk0] at h1; cases h1
          · rcases ha a (List.mem_of_getElem? hj) with h1 | h1
            · rw [hl] at h1; cases h1
            · exact ihs O R a (hsz a (List.mem_of_getElem? hj)) h1
          · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hm
            rcases argsKind?_get args 0 hak k a hk with h1 | h1 | ⟨h2, -, -⟩
            · rw [hl] at h1; cases h1
            · exact ihc O R a (hsz a hm) h1
            · exact absurd (h2 g e) hg
          · have := lamsOk?_get args 0 hlo j qs b hj
            simp only [Nat.zero_add, hs0, Bool.false_eq_true, ↓reduceIte] at this
            exact ihc O R b (by have := List.sizeOf_lt_of_mem (List.mem_of_getElem? hj); simp at hn this ⊢; omega) this
          · have := lamsOk?_get args 0 hlo j qs b hj
            simp only [Nat.zero_add, hs1, ↓reduceIte] at this
            exact ihs O R b (by have := List.sizeOf_lt_of_mem (List.mem_of_getElem? hj); simp at hn this ⊢; omega) this
        · split at h
          · rename_i a
            simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
            rcases h with (⟨ho | ho, ha⟩ | ⟨⟨ho, hfl⟩, ha⟩) | ⟨ho, ha⟩
            · subst ho; exact .prime (ihc O R a (by simp at hn; omega) ha)
            · subst ho; exact .unchanged (ihc O R a (by simp at hn; omega) ha)
            · subst ho; exact .enabled hfl (ihc O R a (by simp at hn; omega) ha)
            · exact .preSet (by rcases ho with (h | h) | h <;> simp [h]) (ihs O R a (by simp at hn; omega) ha)
          · rename_i a b
            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
            rcases h with (((((((((⟨⟨ho, ha⟩, hb⟩ | ⟨⟨rfl, ha⟩, hb⟩) | ⟨⟨ho, ha⟩, hb⟩) | ⟨⟨ho, ha⟩, hb⟩) | ⟨⟨ho, ha⟩, hb⟩) | ⟨⟨ho, ha⟩, hb⟩) | ⟨⟨ho, ha⟩, hb⟩) | ⟨⟨ho, ha⟩, hb⟩) | ⟨⟨⟨ho, hfl⟩, ha⟩, hb⟩) | ⟨⟨⟨⟨⟨ho, hcu⟩, hga⟩, hgb⟩, ha⟩, hb⟩) | h
            · exact .memSet ho (ihc O R a (by simp at hn; omega) ha) (ihs O R b (by simp at hn; omega) hb)
            · exact .subSet (ihs O R a (by simp at hn; omega) ha) (ihs O R b (by simp at hn; omega) hb)
            · exact .eqSet ho (ihs O R a (by simp at hn; omega) ha) (ihs O R b (by simp at hn; omega) hb)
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
            · exact .eqFcn ho (ihf O R a (by simp at hn; omega) ha) (ihf O R b (by simp at hn; omega) hb)
            · exact .eqPart ho (hpl O R a (by simp at hn; omega) ha) (hpl O R b (by simp at hn; omega) hb)
            · exact .memPart ho (ihp O R a (by simp at hn; omega) ha) (hpm O R b (by simp at hn; omega) hb)
            · exact .eqSets ho (hsm O R a (by simp at hn; omega) ha) (hsm O R b (by simp at hn; omega) hb)
            · subst ho; exact .cdot hfl (ihc O R a (by simp at hn; omega) ha) (ihc O R b (by simp at hn; omega) hb)
            · subst ho
              exact .cdotU hcu (fun y hy => List.all_eq_true.1 hga y (mentions_namesIn hy))
                (fun y hy => List.all_eq_true.1 hgb y (mentions_namesIn hy))
                (ihc O R a (by simp at hn; omega) ha) (ihc O R b (by simp at hn; omega) hb)
            · split at h
              · rename_i f
                simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
                obtain ⟨⟨⟨rfl, hfO⟩, hf⟩, hb⟩ := h
                by_cases hfc : θ.fcns f = true
                · exact .appFcn (.name hfO hf hfc) (ihc O R b (by simp at hn; omega) hb)
                · exact .appSelf hfO hf (by simpa using hfc) (ihc O R b (by simp at hn; omega) hb)
              · rename_i f' us'
                simp only [Bool.and_eq_true, beq_iff_eq] at h
                obtain ⟨⟨rfl, hfx⟩, hb⟩ := h
                exact .appFcn (ihf O R _ (by simp at hn ⊢; omega) hfx) (ihc O R b (by simp at hn; omega) hb)
              · rename_i y s' body'
                simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_false_iff_not] at h
                obtain ⟨⟨⟨⟨⟨⟨rfl, hy⟩, hyR⟩, hs⟩, hb'⟩, hm⟩, hb⟩ := h
                exact .appMap hy hyR (ihs O R s' (by simp at hn; omega) hs) (ihc O R body' (by simp at hn; omega) hb')
                  (fun h' => by rw [mentions?_complete h'] at hm; cases hm) (ihc O R b (by simp at hn; omega) hb)
              · cases h
          · cases h
      | bind b y s body =>
        unfold core? at h
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
        obtain ⟨⟨hy, hyR⟩, h⟩ := h
        have hs : sizeOf s < n := by simp at hn; omega
        have hb : sizeOf body < n := by simp at hn; omega
        split at h
        · simp only [↓reduceIte, Bool.and_eq_true] at h
          obtain ⟨hcb, h⟩ := h
          split at h
          · rename_i S el P hu
            simp only [Bool.and_eq_true] at h
            have hS := unbindParts?_size hu
            exact .unbound (unbindParts?_binder hu) hy hyR hu
              (fun hel => by subst hel; simpa using ihs O R S (by omega) (by simpa using h.1))
              (fun hel => by subst hel; simpa using ihc O R S (by omega) (by simpa using h.1))
              (ihc O R P (by omega) h.2) (ihc O R body hb hcb)
          · rename_i hu
            cases b with
            | all => exact .unread (.inl rfl) hy hyR hu (ihc O R body hb hcb)
            | ex => exact .unread (.inr rfl) hy hyR hu (ihc O R body hb hcb)
            | _ => simp at h
        · simp only [Bool.false_eq_true, ↓reduceIte] at h
          split at h
          · split at h
            · rename_i f ps z b'
              simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, Bool.not_eq_true',
                decide_eq_false_iff_not] at h
              obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hf⟩, hfc⟩, hfl⟩, hcu⟩, hcs⟩, hcb⟩ := h
              rcases Bool.or_eq_true_iff.1 hcs with hcs | hcs
              · exact .recfcn hy hyR hf hfc (ihc O R s hs hcs) (ihc _ _ b' (by simp at hb; omega) hcb) hfl hcu
              · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcs
                exact .recfcnSet hy hyR hf hfc (ihs O R s hs hcs.1) hcs.2 (ihc _ _ b' (by simp at hb; omega) hcb) hfl hcu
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
        obtain ⟨⟨hcu, hx⟩, h⟩ := h
        have hd : sizeOf d < n := by simp at hn; omega
        have hb : sizeOf body < n := by simp at hn; omega
        split at h
        · rename_i hps
          simp only [List.isEmpty_iff] at hps
          subst hps
          simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
          rcases h with (⟨⟨hxR, h1⟩, h2⟩ | ⟨⟨hxR, h1⟩, h2⟩) | h
          · exact .letIn hx hxR (ihc O R d hd h1) (ihc O R body hb h2) hcu
          · exact .letSet hx hxR (ihs O R d hd h1) (ihc _ R body hb h2) hcu
          · split at h
            · rename_i y s' e'
              simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
              obtain ⟨⟨⟨⟨⟨⟨⟨⟨hxR, hfc⟩, hy⟩, hyk⟩, hyR⟩, hs⟩, hce⟩, hm⟩, hcb⟩ := h
              exact .letFcn hx hfc hxR hy hyk hyR (ihs O R s' (by simp at hd; omega) hs) (ihc O R e' (by simp at hd; omega) hce)
                (fun h' => by rw [mentions?_complete h'] at hm; cases hm) (ihc _ _ body hb hcb) hcu
            · rename_i y nat g qs self i
              simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, Bool.not_eq_true',
                decide_eq_false_iff_not, bne_iff_ne, ne_eq] at h
              obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hfc⟩, hfl⟩, hy⟩, hyR⟩, hyx⟩, hci⟩, hcb⟩, h⟩ := h
              have hi : sizeOf i < n := by simp at hd ⊢; omega
              obtain ⟨γ, a, b, rfl, pa, pb⟩ := natBody?_sound h
              exact (Core.letRecNat hx hfc hy hyR hyx (ihc _ _ (natIf y γ a b) hi hci) pa pb (ihc _ _ body hb hcb) hfl hcu :
                Core θ O R (.letIn g [] (natRec g y γ a b) body))
            · cases h
        · rename_i hps
          simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
          obtain ⟨⟨⟨⟨hp, hfo⟩, hsl⟩, h1⟩, h2⟩ := h
          exact .letOp hx (by rintro rfl; exact hps rfl) (fun p hm => (hp p hm).1) (fun p hm => (hp p hm).2)
            (fun p hm => firstOrder?_sound (hfo p hm)) (parSets?_sound hsl) (fun hs => ihc _ R d hd (by simpa [hs] using h1))
            (fun hs => by have := h1; simp [hs] at this; exact this.1)
            (fun hs => ihs _ R d hd (by have := h1; simp [hs] at this; exact this.2)) (ihc _ R body hb h2) hcu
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
    refine ⟨hc, fun O R e hn h => ?_, fun O R e hn h => ?_, fun O R e hn h => ?_⟩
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
      rcases h with ((h | ⟨rfl, ha⟩) | ⟨⟨⟨⟨⟨⟨hO, hoR⟩, hkf⟩, hak⟩, ha⟩, hlo⟩, hna⟩) | h
      · exact .core (hc O R _ hn h)
      · exact .product fun a hm => ihs O R a (by have := List.sizeOf_lt_of_mem hm; simp at hn; omega) (ha a hm)
      · have hsz : ∀ a ∈ args, sizeOf a < n := fun a hm => by
          have := List.sizeOf_lt_of_mem hm; simp at hn; omega
        refine .call (by simpa using hO) (fun j a hj hl hk0 => ?_) (fun j a hj hl hk1 => ?_) (fun a hm g e hl hg => ?_)
          (fun j qs b hj hs0 => ?_) (fun j qs b hj hs1 => ?_) (kindsFit?_sound hkf) (by simpa using hoR)
          (noOpArgs?_sound hna)
        · rcases argsKind?_get args 0 hak j a hj with h1 | h1 | ⟨-, -, h1⟩
          · rw [hl] at h1; cases h1
          · exact hc O R a (by have := hsz a (List.mem_of_getElem? hj); omega) h1
          · rw [Nat.zero_add, hk0] at h1; cases h1
        · rcases ha a (List.mem_of_getElem? hj) with h1 | h1
          · rw [hl] at h1; cases h1
          · exact ihs O R a (hsz a (List.mem_of_getElem? hj)) h1
        · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hm
          rcases argsKind?_get args 0 hak k a hk with h1 | h1 | ⟨h2, -, -⟩
          · rw [hl] at h1; cases h1
          · exact hc O R a (by have := hsz a hm; omega) h1
          · exact absurd (h2 g e) hg
        · have := lamsOk?_get args 0 hlo j qs b hj
          simp only [Nat.zero_add, hs0, Bool.false_eq_true, ↓reduceIte] at this
          exact hc O R b (by have := List.sizeOf_lt_of_mem (List.mem_of_getElem? hj); simp at hn this ⊢; omega) this
        · have := lamsOk?_get args 0 hlo j qs b hj
          simp only [Nat.zero_add, hs1, ↓reduceIte] at this
          exact ihs O R b (by have := List.sizeOf_lt_of_mem (List.mem_of_getElem? hj); simp at hn this ⊢; omega) this
      · split at h
        · rename_i a
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
          rcases h with (⟨(ho | ho) | ho, ha⟩ | ⟨rfl, h⟩) | ⟨rfl, h⟩
          · subst ho; exact .subset (ihs O R a (by simp at hn; omega) ha)
          · subst ho; exact .seq (ihs O R a (by simp at hn; omega) ha)
          · subst ho; exact .prime (ihs O R a (by simp at hn; omega) ha)
          · split at h
            · rename_i y s b
              simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
              obtain ⟨⟨⟨h1, h2⟩, hs⟩, hb⟩ := h
              exact .unionMap h1 h2 (ihs O R s (by simp at hn; omega) hs) (ihs O R b (by simp at hn; omega) hb)
            · rename_i bs
              simp only [List.all_eq_true, List.mem_attach, true_implies, Subtype.forall] at h
              exact .unionEnum fun b hm => ihs O R b (by have := List.sizeOf_lt_of_mem hm; simp at hn; omega) (h b hm)
            · exact .unionSet (ihs O R a (by simp at hn; omega) h)
          · rcases h with h | h
            · split at h
              · rename_i y s b
                simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
                obtain ⟨⟨⟨h1, h2⟩, hs⟩, hb⟩ := h
                exact .domMap h1 h2 (ihs O R s (by simp at hn; omega) hs) (hc O R b (by simp at hn; omega) hb)
              · cases h
            · exact .domFcn (ihf O R a (by simp at hn; omega) h)
        · rename_i a b
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
          rcases h with (⟨⟨rfl, ha⟩, hb⟩ | ⟨⟨ho, ha⟩, hb⟩) | h
          · exact .funSet (ihs O R a (by simp at hn; omega) ha) (ihs O R b (by simp at hn; omega) hb)
          · exact .setBin ho (ihs O R a (by simp at hn; omega) ha) (ihs O R b (by simp at hn; omega) hb)
          · split at h
            · rename_i y s' body
              simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_false_iff_not] at h
              obtain ⟨⟨⟨⟨⟨⟨rfl, hy⟩, hyR⟩, hs⟩, hb'⟩, hm⟩, hb⟩ := h
              exact .mapApp hy hyR (ihs O R s' (by simp at hn; omega) hs) (ihs O R body (by simp at hn; omega) hb')
                (fun h' => by rw [mentions?_complete h'] at hm; cases hm) (hc O R b (by simp at hn; omega) hb)
            · rename_i bs
              simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_attach, true_implies,
                Subtype.forall] at h
              obtain ⟨⟨rfl, hbs⟩, hb⟩ := h
              exact .tupleApp (fun e hm => ihs O R e (by have := List.sizeOf_lt_of_mem hm; simp at hn; omega) (hbs e hm))
                (hc O R b (by simp at hn; omega) hb)
            · rename_i fs
              simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_attach, true_implies,
                Subtype.forall] at h
              obtain ⟨⟨rfl, hfs⟩, hb⟩ := h
              exact .recApp (fun fe hm => ihs O R fe.2 (by have := List.sizeOf_lt_of_mem hm; cases fe; simp at *; omega)
                (hfs fe hm)) (hc O R b (by simp at hn; omega) hb)
            · rename_i f k c
              simp only [Bool.and_eq_true, beq_iff_eq] at h
              obtain ⟨⟨⟨⟨rfl, hf⟩, hk⟩, hcc⟩, hb⟩ := h
              rcases hat : isAt c with _ | _
              · rw [hat] at hcc
                simp only [Bool.false_or, Bool.and_eq_true] at hcc
                exact .exceptApp (ihp O R f (by simp at hn; omega) hf) (hc O R k (by simp at hn; omega) hk)
                  (ihs O R c (by simp at hn; omega) hcc.1) hcc.2 (hc O R b (by simp at hn; omega) hb)
              · obtain rfl := eq_at hat
                exact .exceptAtApp (ihp O R f (by simp at hn; omega) hf) (hc O R k (by simp at hn; omega) hk)
                  (hc O R b (by simp at hn; omega) hb)
            · cases h
        · rename_i p a b
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨⟨⟨rfl, hp⟩, ha⟩, hb⟩ := h
          exact .ite (hc O R p (by simp at hn; omega) hp) (ihs O R a (by simp at hn; omega) ha)
            (ihs O R b (by simp at hn; omega) hb)
        · cases h
    | case arms other =>
      unfold setE? at h
      simp only [Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, List.mem_attach, true_implies,
        Subtype.forall] at h
      rcases h with h | ⟨ha, ho⟩
      · exact .core (hc O R _ hn h)
      refine .case (fun a hm => hc O R a.1 ?_ (ha a hm).1) (fun a hm => ihs O R a.2 ?_ (ha a hm).2)
        fun o hoo => ?_
      · have := List.sizeOf_lt_of_mem hm; cases a; simp at *; omega
      · have := List.sizeOf_lt_of_mem hm; cases a; simp at *; omega
      · cases hoo; exact ihs O R o (by simp at hn; omega) ho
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
    | letIn x ps d body =>
      unfold setE? at h
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
      rcases h with h | ⟨⟨hcu, hx⟩, h⟩
      · exact .core (hc O R _ hn h)
      have hd : sizeOf d < n := by simp at hn; omega
      have hb : sizeOf body < n := by simp at hn; omega
      split at h
      · rename_i hps
        simp only [List.isEmpty_iff] at hps
        subst hps
        simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
        rcases h with ⟨⟨hxR, h1⟩, h2⟩ | ⟨⟨hxR, h1⟩, h2⟩
        · exact .letIn hx hxR (ihc O R d hd h1) (ihs O R body hb h2) hcu
        · exact .letSet hx hxR (ihs O R d hd h1) (ihs _ R body hb h2) hcu
      · rename_i hps
        simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
        obtain ⟨⟨⟨⟨hp, hfo⟩, hsl⟩, h1⟩, h2⟩ := h
        exact .letOp hx (by rintro rfl; exact hps rfl) (fun p hm => (hp p hm).1) (fun p hm => (hp p hm).2)
          (fun p hm => firstOrder?_sound (hfo p hm)) (parSets?_sound hsl) (fun hs => ihc _ R d hd (by simpa [hs] using h1))
          (fun hs => by have := h1; simp [hs] at this; exact this.1)
          (fun hs => ihs _ R d hd (by have := h1; simp [hs] at this; exact this.2)) (ihs _ R body hb h2) hcu
    | _ => unfold setE? at h; exact .core (hc O R _ hn h)
    cases e with
    | name f =>
      unfold fcnE? at h
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨hO, hR⟩, hc'⟩ | h
      · exact .name hO hR hc'
      · exact .core (hc O R _ hn h)
    | except f us =>
      unfold fcnE? at h
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.all_eq_true,
        List.mem_attach, true_implies, Subtype.forall, List.isEmpty_iff] at h
      rcases h with ⟨⟨hat, hf'⟩, hu⟩ | h
      · exact .except hat (ihf O R f (by simp at hn; omega) hf') (fun q hq => List.isEmpty_eq_false_iff.1 (hu q hq).1.1)
          (fun q hq k hk => ihc O R k (by
            have := List.sizeOf_lt_of_mem hq; have := List.sizeOf_lt_of_mem hk; cases q; simp at *; omega)
            ((hu q hq).1.2 k hk))
          (fun q hq => ihc O R q.2 (by have := List.sizeOf_lt_of_mem hq; cases q; simp at *; omega) (hu q hq).2)
      · exact .core (hc O R _ hn h)
    | bind b y s body =>
      cases b <;> try (unfold fcnE? at h; exact .core (hc O R _ hn h))
      unfold fcnE? at h
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
      rcases h with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, hs⟩, hb⟩, hm⟩ | h
      · exact .lit h1 h2 h3 (ihs O R s (by simp at hn; omega) hs) (hc O R body (by simp at hn; omega) hb)
          (fun h' => by rw [mentions?_complete h'] at hm; cases hm)
      · exact .core (hc O R _ hn h)
    | _ => unfold fcnE? at h; exact .core (hc O R _ hn h)
    cases e with
    | op o bs =>
      by_cases ho : o = "<<>>"
      · subst ho
        simp only [partE?, List.all_eq_true, List.mem_attach, true_implies, Subtype.forall] at h
        exact .tuple fun b hb => ihs O R b (by have := List.sizeOf_lt_of_mem hb; simp at hn; omega) (h b hb)
      · simp [partE?, ho] at h
    | record fs =>
      simp only [partE?, List.all_eq_true, List.mem_attach, true_implies, Subtype.forall] at h
      exact .record fun fe hfe => ihs O R fe.2 (by
        have := List.sizeOf_lt_of_mem hfe; cases fe; simp at *; omega) (h fe hfe)
    | bind b y s body =>
      cases b <;> try (simp [partE?] at h; done)
      simp only [partE?, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
      obtain ⟨⟨⟨h1, h2⟩, hs⟩, hb⟩ := h
      exact .fcn h1 h2 (hc O R s (by simp at hn; omega) hs) (ihs O R body (by simp at hn; omega) hb)
    | except f us =>
      rcases us with _ | ⟨⟨ks, c⟩, _ | ⟨q, us⟩⟩
      · simp [partE?] at h
      · rcases ks with _ | ⟨k, _ | ⟨k', ks⟩⟩ <;> try (simp [partE?] at h; done)
        simp only [partE?, Bool.and_eq_true] at h
        obtain ⟨⟨hf, hk⟩, hcc⟩ := h
        rcases hat : isAt c with _ | _
        · rw [hat] at hcc
          simp only [Bool.false_or, Bool.and_eq_true] at hcc
          exact .except (ihp O R f (by simp at hn; omega) hf) (hc O R k (by simp at hn; omega) hk)
            (ihs O R c (by simp at hn; omega) hcc.1) hcc.2
        · obtain rfl := eq_at hat
          exact .exceptAt (ihp O R f (by simp at hn; omega) hf) (hc O R k (by simp at hn; omega) hk)
      · simp [partE?] at h
    | letIn x ps d body =>
      have hd : sizeOf d < n := by simp at hn; omega
      have hb : sizeOf body < n := by simp at hn; omega
      simp only [partE?, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        List.isEmpty_eq_false_iff] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨hcu, hps⟩, hx⟩, hp⟩, hfo⟩, hsl⟩, h1⟩, h2⟩ := h
      exact .letOp hx hps (fun p hm => (hp p hm).1) (fun p hm => (hp p hm).2)
        (fun p hm => firstOrder?_sound (hfo p hm)) (parSets?_sound hsl) (fun hs => hc _ R d (by omega) (by simpa [hs] using h1))
        (fun hs => by have := h1; simp [hs] at this; exact this.1)
        (fun hs => ihs _ R d hd (by have := h1; simp [hs] at this; exact this.2)) (ihp _ R body hb h2) hcu
    | _ => simp [partE?] at h

theorem core?_sound {O R : List _root_.String} {e : Expr} (h : core? θ O R e = true) : Core θ O R e :=
  (fragment?_sound_n _).1 O R e (Nat.lt_succ_self _) h

theorem setE?_sound {O R : List _root_.String} {e : Expr} (h : setE? θ O R e = true) : SetE θ O R e :=
  (fragment?_sound_n _).2.1 O R e (Nat.lt_succ_self _) h

theorem fcnE?_sound {O R : List _root_.String} {e : Expr} (h : fcnE? θ O R e = true) : FcnE θ O R e :=
  (fragment?_sound_n _).2.2.1 O R e (Nat.lt_succ_self _) h

/-- Whether `e` is of `FinSet θ O R`. -/
def finSet? (θ : Kinds) (O R : List _root_.String) : Expr → Bool
  | .op o args => core? θ O R (.op o args) ||
    (θ.sets o && θ.recs o && decide (o ∈ O) && !decide (o ∈ R) && kindsFit? θ O R o args && noOpArgs? θ O args &&
      (List.range args.length).all (fun j => !setAt θ o j) &&
      args.attach.all fun ⟨a, _⟩ =>
        if opArgLike O a then (match a with | .lambda _ b => core? θ O R b | _ => true) else core? θ O R a) ||
    match args with
    | [a] => o == "SUBSET" && core? θ O R a
    | [p, a, b] => o == "IF" && core? θ O R p && finSet? θ O R a && finSet? θ O R b
    | _ => false
  | e => core? θ O R e
termination_by e => sizeOf e
decreasing_by all_goals (simp_wf; omega)

theorem finSet?_sound {O R : List _root_.String} : ∀ {e : Expr}, finSet? θ O R e = true → FinSet θ O R e
  | .op o args, h => by
    unfold finSet? at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.all_eq_true,
      List.mem_attach, true_implies, Subtype.forall] at h
    rcases h with (h | ⟨⟨⟨⟨⟨⟨⟨hs, hrc⟩, hO⟩, hoR⟩, hkf⟩, hna⟩, hsa⟩, ha⟩) | h
    · exact .core (core?_sound h)
    · refine .call (by simpa using hO) (fun a hm hl => ?_) (fun j hj => by simpa using hsa j (List.mem_range.2 hj)) (fun a hm qs b e => ?_) (kindsFit?_sound hkf) hoR hs hrc (noOpArgs?_sound hna)
      · have := ha a hm
        simp only [hl, Bool.false_eq_true, ↓reduceIte] at this
        exact core?_sound this
      · subst e
        have := ha _ hm
        simp only [opArgLike, ↓reduceIte] at this
        exact core?_sound this
    · match hargs : args, h with
      | [a], h =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨rfl, ha⟩ := h
        exact .subset (core?_sound ha)
      | [p, a, b], h =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨⟨rfl, hp⟩, ha⟩, hb⟩ := h
        exact .ite (core?_sound hp) (finSet?_sound ha) (finSet?_sound hb)
      | [], h | [_, _], h | _ :: _ :: _ :: _ :: _, h => simp at h
  | .bool _, h | .int _, h | .str _, h | .name _, h | .bind .., h | .lambda .., h | .record _, h | .recordSet _, h
  | .except .., h | .letIn .., h | .case .., h => .core (core?_sound (by unfold finSet? at h; exact h))
termination_by e => sizeOf e
decreasing_by all_goals (simp_wf; subst hargs; simp; omega)

/-- Of the definitions `seen` (reversed) and `rest` after the one of body
`body`: whether, where `body` mentions one, each from it to that one is an
operator `ok` takes, or the one it mentions is the next, which `fx` takes of it. -/
def spanFrom (ok : _root_.String × List _root_.String × Expr → Bool)
    (fx : (_root_.String × List _root_.String × Expr) → (_root_.String × List _root_.String × Expr) → Bool) (body : Expr) :
    List (_root_.String × List _root_.String × Expr) → List (_root_.String × List _root_.String × Expr) → Bool
  | _, [] => true
  | seen, r :: rest => (!mentions? r.1 body || (r :: seen).all ok || (match seen with
      | [s] => fx s r
      | _ => false)) && spanFrom ok fx body (r :: seen) rest

/-- Whether each definition from one that mentions a definition at or
after it to that definition is an operator `ok` takes: definitions that
apply each other, as `RECURSIVE` lets them; or the one it mentions is the next, which `fx` takes of it. -/
def spanOk? (ok : _root_.String × List _root_.String × Expr → Bool)
    (fx : (_root_.String × List _root_.String × Expr) → (_root_.String × List _root_.String × Expr) → Bool) :
    List (_root_.String × List _root_.String × Expr) → Bool
  | [] => true
  | q :: post => spanFrom ok fx q.2.2 [] (q :: post) && spanOk? ok fx post

theorem spanFrom_sound {ok : _root_.String × List _root_.String × Expr → Bool}
    {fx : (_root_.String × List _root_.String × Expr) → (_root_.String × List _root_.String × Expr) → Bool} {body : Expr} :
    ∀ {seen l : List (_root_.String × List _root_.String × Expr)}, spanFrom ok fx body seen l = true →
      ∀ k (hk : k < l.length), Mentions l[k].1 body →
        ((∀ p ∈ seen, ok p = true) ∧ ∀ k' (hk' : k' ≤ k), ok (l[k']'(by omega)) = true) ∨
        ∃ s, seen.reverse ++ l.take k = [s] ∧ fx s l[k] = true
  | _, [], _, k, hk, _ => by simp at hk
  | seen, r :: rest, h, k, hk, hm => by
    simp only [spanFrom, Bool.and_eq_true] at h
    cases k with
    | zero =>
      have hm' : mentions? r.1 body = true := mentions?_complete (by simpa using hm)
      have h1 := h.1
      simp only [hm', Bool.not_true, Bool.false_or, Bool.or_eq_true, List.all_eq_true] at h1
      rcases h1 with hall | hfx
      · refine .inl ⟨fun p hp => hall p (.tail _ hp), fun k' hk' => ?_⟩
        obtain rfl : k' = 0 := by omega
        exact hall r (.head _)
      · right
        rcases seen with _ | ⟨s, _ | ⟨s', seen⟩⟩
        · simp at hfx
        · exact ⟨s, by simp, by simpa using hfx⟩
        · simp at hfx
    | succ k =>
      rcases spanFrom_sound h.2 k (by simpa using hk) (by simpa using hm) with ⟨hs, hr⟩ | ⟨s, hs, hfx⟩
      · refine .inl ⟨fun p hp => hs p (.tail _ hp), fun k' hk' => ?_⟩
        cases k' with
        | zero => exact hs r (.head _)
        | succ k' => exact hr k' (by omega)
      · right
        exact ⟨s, by simpa [List.take_succ_cons, List.reverse_cons, List.append_assoc] using hs, by simpa using hfx⟩

theorem spanOk?_sound {ok : _root_.String × List _root_.String × Expr → Bool}
    {fx : (_root_.String × List _root_.String × Expr) → (_root_.String × List _root_.String × Expr) → Bool} :
    ∀ {l : List (_root_.String × List _root_.String × Expr)}, spanOk? ok fx l = true →
      ∀ i j (hj : j < l.length) (hij : i ≤ j), (∃ y ∈ [l[j].1], Mentions y (l[i]'(by omega)).2.2) →
        (∀ k (hk : k < l.length), i ≤ k → k ≤ j → ok l[k] = true) ∨ (j = i + 1 ∧ fx (l[i]'(by omega)) l[j] = true)
  | [], _, _, j, hj, _, _ => by simp at hj
  | q :: post, h, i, j, hj, hij, hm => by
    simp only [spanOk?, Bool.and_eq_true] at h
    obtain ⟨y, hy, hm⟩ := hm
    rw [List.mem_singleton] at hy; subst hy
    cases i with
    | zero =>
      rcases spanFrom_sound h.1 j hj hm with ⟨-, hr⟩ | ⟨s, hs, hfx⟩
      · exact .inl fun k hk _ hkj => hr k hkj
      · right
        have hlen := congrArg List.length hs
        simp only [List.reverse_nil, List.nil_append, List.length_take, List.length_singleton] at hlen
        simp only [List.reverse_nil, List.nil_append, List.length_take, List.length_singleton, List.length_cons] at hlen
        simp only [List.length_cons] at hj
        obtain rfl : j = 1 := by omega
        have : s = q := by simpa using hs.symm
        subst this
        exact ⟨rfl, hfx⟩
    | succ i =>
      obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rcases spanOk?_sound h.2 i j (by simpa using hj) (by omega) ⟨_, List.mem_singleton_self _, by simpa using hm⟩ with hr | ⟨hj1, hfx⟩
      · exact .inl fun k hk hik hkj => by
          cases k with
          | zero => omega
          | succ k => exact hr k (by simpa using hk) (by omega) (by omega)
      · exact .inr ⟨by omega, by simpa using hfx⟩

/-- Of `seen` (reversed) and `rest` after a definition of body `body`, the
names from it to each it mentions. -/
def spanNamesFrom (body : Expr) :
    List (_root_.String × List _root_.String × Expr) → List (_root_.String × List _root_.String × Expr) →
      List _root_.String
  | _, [] => []
  | seen, r :: rest => (if mentions? r.1 body then (r :: seen).map (·.1) else []) ++ spanNamesFrom body (r :: seen) rest

/-- The names of definitions from one that mentions a definition at or
after it to that definition: those `spanOk?` asks to be of `θ.recs`. -/
def spanNames : List (_root_.String × List _root_.String × Expr) → List _root_.String
  | [] => []
  | q :: post => spanNamesFrom q.2.2 [] (q :: post) ++ spanNames post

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

/-- Whether `d` is `f[y \in Nat] == IF y = 0 THEN a ELSE b` (or `IF y < c`) as `NatRecOk` asks. -/
def natRecOk? (θ : Kinds) (O R : List _root_.String) (f : _root_.String) : Expr → Bool
  | .bind .recfcn y (.name nat) (.letIn g qs (.name self) i) =>
    nat == "Nat" && g == f && qs.isEmpty && self == "$self" && !decide (f ∈ reserved) && !θ.fcns f && !θ.flat && !θ.cdotU && !decide (y ∈ reserved) &&
      !decide (y ∈ R) && y != f && core? θ (f :: O) (f :: R) i && natBody? f y i
  | _ => false

theorem natRecOk?_sound {O R : List _root_.String} {f : _root_.String} {d : Expr} (h : natRecOk? θ O R f d = true) :
    ∃ y γ a b, d = natRec f y γ a b ∧ NatRecOk θ O R f y γ a b := by
  unfold natRecOk? at h
  split at h
  · rename_i y nat g qs self i
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, Bool.not_eq_true', decide_eq_false_iff_not,
      bne_iff_ne, ne_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn, hg⟩, hq⟩, hs⟩, hf⟩, hfc⟩, hfl⟩, hcu⟩, hy⟩, hyR⟩, hyf⟩, hci⟩, h⟩ := h
    subst hn hg hq hs
    obtain ⟨γ, a, b, rfl, pa, pb⟩ := natBody?_sound h
    exact ⟨y, γ, a, b, rfl, hf, hfc, hfl, hcu, hy, hyR, hyf, core?_sound hci, pa, pb⟩
  · cases h

/-- Whether a value has nothing kept unevaluated and is written its one way. -/
def groundCanon? (v : Val) : Bool := v.ground && v.canon.code == v.code

theorem groundCanon?_sound {v : Val} (h : groundCanon? v = true) : Ground v := by
  simp only [groundCanon?, Bool.and_eq_true, beq_iff_eq] at h
  have e : v.canon = v := code_inj (ground_canon v h.1) h.1 h.2
  exact ground_of_canon v (e ▸ canon_canon v) h.1

/-- Whether `ρ` binds only values, whole, to names the fragment may bind
(`ValsOk`), each function in them of arguments `=` finds apart
(`ValsApart`). -/
def valsOk? (R : List _root_.String) (ρ : Env) : Bool :=
  ρ.all fun p => !decide (p.1 ∈ reserved) && !decide (p.1 ∈ R) && match p.2 with
    | .val v => groundCanon? v && v.apart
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
    simp only [Bool.and_eq_true] at h3
    have g := groundCanon?_sound h3.1
    have h3 := h3.1
    simp only [groundCanon?, Bool.and_eq_true, beq_iff_eq] at h3
    exact ⟨v, rfl, g, code_inj (ground_canon v h3.1) h3.1 h3.2 ▸ canon_canon v⟩
  | _ => simp at h3

theorem valsOk?_apart {R : List _root_.String} {ρ : Env} (h : valsOk? R ρ = true) : ValsApart ρ := by
  intro p hp v e
  have hp' := List.all_eq_true.1 h p hp
  rw [e] at hp'
  simp only [Bool.and_eq_true] at hp'
  exact hp'.2.2

/-- Whether `d` is `[y \in s |-> e]` as `FcnLit` asks of `y`, `s` and `e`. -/
def fcnLit? (θ : Kinds) (O R : List _root_.String) : Expr → Bool
  | .bind .fcn y s e => !decide (y ∈ reserved) && !decide (y ∈ exceptNames) && !decide (y ∈ R) && setE? θ O R s &&
      core? θ O R e && !mentions? "$self" e
  | _ => false

theorem fcnLit?_sound {θ : Kinds} {O R : List _root_.String} {d : Expr} (h : fcnLit? θ O R d = true) :
    ∃ y s e, d = .bind .fcn y s e ∧ FcnLit θ O R y s e := by
  unfold fcnLit? at h
  split at h
  · rename_i y s e
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    exact ⟨y, s, e, rfl, h1, h2, h3, setE?_sound h4, core?_sound h5, fun h' => by
      rw [mentions?_complete h'] at h6; cases h6⟩
  · cases h

/-- Whether `e` is of `FixE`: integers, `y`, `+`, `-` and `*` of them, and `f[y - j]`, `1 <= j <= k`. -/
def fixE? (f y : _root_.String) (k : _root_.Nat) : Expr → Bool
  | .int _ => true
  | .name z => z == y
  | .op o [a, b] => (["+", "-", "*"].contains o && fixE? f y k a && fixE? f y k b) || isPred f y k (.op o [a, b])
  | _ => false

theorem fixE?_sound {f y : _root_.String} {k : _root_.Nat} : ∀ {e : Expr}, fixE? f y k e = true → FixE f y k e
  | .int n, _ => .int n
  | .name z, h => by simp only [fixE?, beq_iff_eq] at h; subst h; exact .name
  | .op o [a, b], h => by
    simp only [fixE?, Bool.or_eq_true, Bool.and_eq_true, List.contains_eq_any_beq, List.any_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨o', ho', rfl⟩, ha⟩, hb⟩ | hp
    · exact .arith (by simpa using ho') (fixE?_sound ha) (fixE?_sound hb)
    · obtain ⟨j, hj1, hjk, e⟩ := isPred_eq hp
      simp only [Expr.op.injEq] at e
      obtain ⟨rfl, e⟩ := e
      rw [e]
      exact .app hj1 hjk
  | .bool _, h | .str _, h | .op _ [], h | .op _ [_], h | .op _ (_ :: _ :: _ :: _), h | .bind .., h | .lambda .., h
    | .record _, h | .recordSet _, h | .except .., h | .letIn .., h | .case .., h => by simp [fixE?] at h

/-- The names `n`, `f2` of `f1[n \in Nat] == f2[n]` that `fixFcn` writes. -/
def fixFcnOf? : Expr → Option (_root_.String × _root_.String)
  | .bind .fcn n (.name "Nat") (.op "app" [.name f2, .name n']) => if n == n' then some (n, f2) else none
  | _ => none

theorem fixFcnOf?_eq {d : Expr} {n f2 : _root_.String} (h : fixFcnOf? d = some (n, f2)) : d = fixFcn f2 n := by
  unfold fixFcnOf? at h
  split at h
  · rename_i n0 f0 n'
    split at h
    · rename_i e
      simp only [beq_iff_eq] at e
      cases h; subst e; rfl
    · cases h
  · cases h

/-- The parts `y`, the guard `γ`, `a` and `b` of `fixLit y γ a b`. -/
def fixLitOf? : Expr → Option (_root_.String × NatGuard × Expr × Expr)
  | .bind .fcn y (.name "Nat") (.op "IF" [gd, a, b]) => (natGuard? y gd).map fun γ => (y, γ, a, b)
  | _ => none

theorem fixLitOf?_eq {d : Expr} {y : _root_.String} {γ : NatGuard} {a b : Expr}
    (h : fixLitOf? d = some (y, γ, a, b)) : d = fixLit y γ a b := by
  unfold fixLitOf? at h
  split at h
  · rename_i y0 gd a0 b0
    cases hg : natGuard? y0 gd with
    | none => simp [hg] at h
    | some γ0 =>
      simp only [hg, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      rw [natGuard?_eq hg]; rfl
  · cases h

/-- Whether `A` and `B` are `f1[n \in Nat] == f2[n]` and `f2[y \in Nat] == IF guard THEN a ELSE b` as `FixRun` asks. -/
def fixPair? (θ : Kinds) (O R : List _root_.String) (A B : _root_.String × List _root_.String × Expr) : Bool :=
  A.2.1.isEmpty && B.2.1.isEmpty &&
  match fixFcnOf? A.2.2 with
  | some (n, f2) =>
    match fixLitOf? B.2.2 with
    | some (y, γ, a, b) =>
      f2 == B.1 && fcnLit? θ O R B.2.2 && fcnLit? θ O R A.2.2 && fixE? A.1 y 0 a && fixE? A.1 y γ.bound b &&
        !decide (A.1 ∈ reserved) && !decide (B.1 ∈ reserved) && !decide (n ∈ reserved) && !decide (y ∈ reserved) &&
        A.1 != B.1 && n != B.1 && y != A.1 && θ.fcns A.1 && θ.fcns B.1 && decide (A.1 ∈ O) &&
        decide (A.1 ∈ R) && decide (B.1 ∈ O) && decide (B.1 ∈ R)
    | none => false
  | none => false

theorem fixPair?_sound {O R : List _root_.String} {A B : _root_.String × List _root_.String × Expr}
    (h : fixPair? θ O R A B = true) : FixRun θ O R [A, B] := by
  obtain ⟨f1, ps1, d1⟩ := A
  obtain ⟨f2', ps2, d2⟩ := B
  unfold fixPair? at h
  simp only [Bool.and_eq_true, List.isEmpty_iff] at h
  obtain ⟨⟨hp1, hp2⟩, h⟩ := h
  subst hp1 hp2
  cases hf : fixFcnOf? d1 with
  | none => simp [hf] at h
  | some nf =>
    obtain ⟨n, f2⟩ := nf
    simp only [hf] at h
    cases hq : fixLitOf? d2 with
    | none => simp [hq] at h
    | some yab =>
      obtain ⟨y, γ, a, b⟩ := yab
      simp only [hq] at h
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_false_iff_not, bne_iff_ne, ne_eq,
        decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hf2, hfl2⟩, hfl⟩, hfa⟩, hfb⟩, hr1⟩, hr2⟩, hr3⟩, hr4⟩, h12⟩, hnf⟩, hy1⟩, hfc1⟩, hfc2⟩,
        o1⟩, r1⟩, o2⟩, r2⟩ := h
      subst hf2
      have e1 := fixFcnOf?_eq hf
      have e2 := fixLitOf?_eq hq
      subst e1 e2
      obtain ⟨y'', s, e, hd', fl⟩ := fcnLit?_sound hfl
      simp only [fixFcn, Expr.bind.injEq, true_and] at hd'
      obtain ⟨rfl, rfl, rfl⟩ := hd'
      obtain ⟨y3, s3, e3, hd3, fl3⟩ := fcnLit?_sound hfl2
      simp only [fixLit, Expr.bind.injEq, true_and] at hd3
      obtain ⟨rfl, rfl, rfl⟩ := hd3
      exact ⟨f1, f2, n, y, γ, a, b, rfl, hr1, hr2, hr3, hr4, h12, hnf, hy1, fixE?_sound hfa, fixE?_sound hfb, fl3, fl,
        hfc1, hfc2, o1, r1, o2, r2⟩

/-- Whether a definition is of the fragment: an operator of it, a set,
`Nat`'s recursive function, a function kept unevaluated, or opaque. -/
def defOk? (θ : Kinds) (defs : List (_root_.String × List _root_.String × Expr))
    (S Rs : List _root_.String) (q : _root_.String × List _root_.String × Expr) : Bool :=
  ((core? θ (opsIn q.2.1 (θ q.1) ++ opsOf defs S) Rs q.2.2 ||
      !q.2.1.isEmpty && θ.sets q.1 && setE? θ (opsIn q.2.1 (θ q.1) ++ opsOf defs S) Rs q.2.2 &&
        (!θ.recs q.1 || finSet? θ (opsIn q.2.1 (θ q.1) ++ opsOf defs S) Rs q.2.2)) &&
      (opsIn q.2.1 (θ q.1)).all (firstOrder? θ) && parSets? θ q.1 q.2.1 && !decide (q.1 ∈ Rs)) ||
    (q.2.1.isEmpty && decide (q.1 ∈ S) && setE? θ (opsOf defs S) Rs q.2.2 && !decide (q.1 ∈ Rs)) ||
    (q.2.1.isEmpty && decide (q.1 ∈ S) && decide (q.1 ∈ Rs) && natRecOk? θ (opsOf defs S) Rs q.1 q.2.2) ||
    (decide (q.1 ∈ Rs) && (!q.2.1.isEmpty || !decide (q.1 ∈ S))) ||
    (q.2.1.isEmpty && decide (q.1 ∈ S) && decide (q.1 ∈ Rs) && θ.fcns q.1 && fcnLit? θ (opsOf defs S) Rs q.2.2)

/-- Whether the module meets what `\cdot` beside a recursive operator asks of it (`ModOk.hcl`), where `Kinds.cdotU`
holds: each definition is a bound name, no parameter is a clean name, and each clean name is a definition not hidden
nor recursive that mentions only reserved names, names the module does not define, and its own parameters. -/
def cleanOk? (θ : Kinds) (defs : List (_root_.String × List _root_.String × Expr)) (Rs : List _root_.String) : Bool :=
  !θ.cdotU ||
    (defs.all (fun q => decide (q.1 ∈ θ.bound) && q.2.1.all fun p => decide (p ∈ θ.bound) && !decide (p ∈ θ.clean)) &&
      defs.all fun q => !decide (q.1 ∈ θ.clean) ||
        (!decide (q.1 ∈ reserved) && !decide (q.1 ∈ Rs) && !θ.recs q.1 && (namesIn q.2.2).all fun y =>
          decide (y ∈ reserved) || !decide (y ∈ defs.map (·.1)) || decide (y ∈ q.2.1)))

theorem cleanOk?_sound {θ : Kinds} {defs : List (_root_.String × List _root_.String × Expr)} {Rs : List _root_.String}
    (h : cleanOk? θ defs Rs = true) : θ.cdotU = true → (∀ q ∈ defs, q.1 ∈ θ.bound ∧ ∀ p ∈ q.2.1, p ∈ θ.bound ∧ p ∉ θ.clean) ∧
    ∀ q ∈ defs, q.1 ∈ θ.clean → q.1 ∉ reserved ∧ q.1 ∉ Rs ∧ θ.recs q.1 = false ∧
      ∀ y, Mentions y q.2.2 → y ∈ reserved ∨ y ∉ defs.map (·.1) ∨ y ∈ q.2.1 := by
  intro hcu
  simp only [cleanOk?, hcu, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not, Bool.or_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun q hq => ?_, fun q hq hc => ?_⟩
  · exact ⟨(h1 q hq).1, fun p hp => ⟨((h1 q hq).2 p hp).1, ((h1 q hq).2 p hp).2⟩⟩
  · rcases h2 q hq with h | ⟨⟨⟨hr, hR⟩, hrec⟩, hn⟩
    · exact absurd hc h
    · refine ⟨hr, hR, hrec, fun y hy => ?_⟩
      have := hn y (mentions_namesIn hy)
      rcases this with (h | h) | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr h)

/-- Whether a module is of the fragment, those `S` of its definitions set
expressions and those `Rs` recursive functions over `Nat` (`ModOk`). -/
def modOk? (θ : Kinds) (Γ : List (_root_.String × Val)) (defs : List (_root_.String × List _root_.String × Expr))
    (vars S Rs : List _root_.String) : Bool :=
  ["BOOLEAN", "Nat", "Int", "STRING", "$any"].all (fun x => !decide (x ∈ vars)) &&
  Γ.all (fun p => !decide (p.1 ∈ reserved) && !decide (p.1 ∈ defs.map (·.1)) && groundCanon? p.2 && p.2.apart) &&
  decide (fuel + 1000 ≤ θ.depth) && decide (defs.map (·.1)).Nodup &&
  defs.all (fun q => !decide (q.1 ∈ reserved) && q.2.1.all fun p => !decide (p ∈ reserved) && !decide (p ∈ Rs)) &&
  defs.all (fun q => q.2.1.all fun p => !decide (p ∈ defs.map (·.1))) &&
  Rs.all (fun x => decide (x ∈ defs.map (·.1))) &&
  defs.all (defOk? θ defs S Rs) &&
  spanOk? (fun p => !p.2.1.isEmpty && θ.recs p.1 && cyclic? (constEnv Γ ++ defsEnv defs) p.1) (fixPair? θ (opsOf defs S) Rs) defs &&
  cleanOk? θ defs Rs

theorem modOk?_sound {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (h : modOk? θ Γ defs vars S Rs = true) : ModOk θ Γ defs vars S Rs := by
  simp only [modOk?, defOk?, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hv, hΓ⟩, hdep⟩, hn⟩, hr⟩, hpa⟩, hRs⟩, hc⟩, hm⟩, hcl⟩ := h
  have hmm : ∀ g ∈ runsBy (fun q : _root_.String × List _root_.String × Expr => [q.1]) (fun y q => Mentions y q.2.2) defs,
    (∃ q ∈ g, ∃ y ∈ g.flatMap (fun q : _root_.String × List _root_.String × Expr => [q.1]), Mentions y q.2.2) →
      (∀ q ∈ g, q.2.1 ≠ [] ∧ θ.recs q.1 = true ∧ cyclic? (constEnv Γ ++ defsEnv defs) q.1 = true) ∨
        FixRun θ (opsOf defs S) Rs g := by
    intro g hg hrun
    have hok1 : ∀ A B, fixPair? θ (opsOf defs S) Rs A B = true → A.2.1 = [] ∧ B.2.1 = [] := fun A B hAB => by
      obtain ⟨f1, f2, n, y, γ, a, b, hg', -⟩ := fixPair?_sound hAB
      simp only [fixRunDefs, List.cons.injEq, and_true] at hg'
      rw [hg'.1, hg'.2]; exact ⟨rfl, rfl⟩
    rcases span_runs (fun q : _root_.String × List _root_.String × Expr => [q.1]) (fun y q => Mentions y q.2.2)
      (fun p => (!p.2.1.isEmpty && θ.recs p.1 && cyclic? (constEnv Γ ++ defsEnv defs) p.1) = true)
      (fun A B => fixPair? θ (opsOf defs S) Rs A B = true)
      (fun A B hAB => by obtain ⟨h1, h2⟩ := hok1 A B hAB; simp [h1, h2])
      (fun u v w huv hvw => by
        obtain ⟨f1, f2, n, y, γ, a, b, hg1, -⟩ := fixPair?_sound huv
        obtain ⟨f1', f2', n', y', γ', a', b', hg2, -⟩ := fixPair?_sound hvw
        simp only [fixRunDefs, List.cons.injEq] at hg1 hg2
        have := hg1.2.1.symm.trans hg2.1
        simp [fixLit, natIf, fixFcn] at this)
      defs (fun i j hj hij hm' => spanOk?_sound hm i j hj hij hm') g hg hrun with hall | ⟨A, B, rfl, hAB⟩
    · left
      intro q hq
      have := hall q hq
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at this
      exact ⟨this.1.1, this.1.2, this.2⟩
    · right; exact fixPair?_sound hAB
  refine ⟨hdep, hv, fun p hp => ⟨(hΓ p hp).1.1.1, (hΓ p hp).1.1.2, groundCanon?_sound (hΓ p hp).1.2⟩, fun p hp => (hΓ p hp).2, hn,
    fun q hq => ⟨(hr q hq).1, fun p hp => (hr q hq).2 p hp⟩, hpa, hRs, fun q hq => ?_,
    hmm, cleanOk?_sound hcl⟩
  rcases hc q hq with (((⟨⟨⟨h1, hfo⟩, hsl⟩, h2⟩ | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩) | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩) | ⟨h1, h2⟩) |
    ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  · refine .inl ⟨?_, fun p hp => firstOrder?_sound (hfo p hp), parSets?_sound hsl, h2⟩
    rcases h1 with h1 | ⟨⟨⟨hps, hs⟩, h1⟩, hf⟩
    · exact .inl (core?_sound h1)
    · exact .inr ⟨by simpa using hps, hs, setE?_sound h1, fun hrc => finSet?_sound (hf.resolve_left (by simp [hrc]))⟩
  · exact .inr (.inl ⟨h1, h2, setE?_sound h3, h4⟩)
  · exact .inr (.inr (.inl ⟨h1, h2, h3, natRecOk?_sound h4⟩))
  · exact .inr (.inr (.inr (.inl ⟨h1, fun h0 => h2.resolve_left (by simp [h0])⟩)))
  · obtain ⟨y, s, e, hd, hl⟩ := fcnLit?_sound h5
    exact .inr (.inr (.inr (.inr ⟨h1, h2, h3, h4, y, s, e, hd, hl⟩)))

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

/-- Whether a property's atom, evaluated with `ρ`, is of `PropAtom`. -/
def propAtomOk? (θ : Kinds) (O R vars : List _root_.String)
    (defs : List (_root_.String × List _root_.String × Expr)) (ρ : Env) (e : Expr) : Bool :=
  atomOk? θ O R e || match e with
  | .op "ENABLED" [y] => match enabledMarks y with
    | some (xs, t) => core? θ O R t && xs.all fun p => core? θ O R (.name p.2) && !decide (p.1 ∈ vars) &&
        !decide (p.1 ∈ ["BOOLEAN", "Nat", "Int", "STRING", "$any"])
    | none => false
  | .name y => (ρ.lookup y).isNone && match defs.lookup y with
    | some ([], d) => atomOk? θ O R d
    | _ => false
  | _ => false

theorem propAtomOk?_sound {O R vars : List _root_.String} {defs : List (_root_.String × List _root_.String × Expr)}
    {ρ : Env} {e : Expr} (h : propAtomOk? θ O R vars defs ρ e = true) : PropAtom θ O R vars defs ρ e := by
  unfold propAtomOk? at h
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact .atom (atomOk?_sound h)
  split at h
  · split at h
    · rename_i hm
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
      exact .marked hm (core?_sound h.1) fun p hp => ⟨core?_sound (h.2 p hp).1.1, (h.2 p hp).1.2, (h.2 p hp).2⟩
    · cases h
  · simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    obtain ⟨hρ, h⟩ := h
    split at h
    · exact .name hρ (mem_of_lookup ‹_›) (atomOk?_sound h)
    · cases h
  · cases h

/-- Whether `a` is of `ArgOk`: of the fragment, or a `LAMBDA` whose body is. -/
def markedArgOk? (θ : Kinds) (O R : List _root_.String) (a : Expr) : Bool :=
  core? θ O R a || match a with
  | .lambda qs b => !qs.isEmpty && qs.all (fun q => !decide (q ∈ reserved) && !decide (q ∈ R)) && core? θ O R b
  | _ => false

theorem markedArgOk?_sound {O R : List _root_.String} {a : Expr} (h : markedArgOk? θ O R a = true) : ArgOk θ O R a := by
  unfold markedArgOk? at h
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact .inl (core?_sound h)
  · cases a with
    | lambda qs b =>
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true,
        decide_eq_false_iff_not] at h
      exact .inr ⟨qs, b, rfl, core?_sound h.2, h.1.1, fun q hq => h.1.2 q hq⟩
    | _ => cases h

/-- Whether `o` applied to `args`, with `ρ` bound, is of `PropAtomK.call`: `o` is a definition of parameters, one for each
argument, whose body is an instance's marked `ENABLED`; each argument of the fragment, or a `LAMBDA` of it where `o`
takes an operator (`kindAt`), and the twin of the fragment where those operators are in scope. -/
def propCallOk? (θ : Kinds) (O R vars : List _root_.String)
    (defs : List (_root_.String × List _root_.String × Expr)) (ρ : Env) (o : _root_.String) (args : List Expr) : Bool :=
  (ρ.lookup o).isNone && match defs.lookup o with
  | some (ps, .op "ENABLED" [y]) => !ps.isEmpty && ps.length == args.length && args.all (markedArgOk? θ O R) && noOpArgs? θ O args &&
      (List.range args.length).all (fun j => match args[j]? with | some (.lambda _ _) => kindAt θ o j | _ => true) &&
      (List.range ps.length).all (fun j => !setAt θ o j) &&
      ps.all (fun p => !decide (p ∈ reserved) && !decide (p ∈ R)) &&
      (opsIn ps (θ o)).all (fun p => (θ p).all (!·)) &&
      match enabledMarks y with
      | some (xs, t) => core? θ (opsIn ps (θ o) ++ O) R t && xs.all fun p => core? θ O R (.name p.2) && !decide (p.1 ∈ vars) &&
          !decide (p.1 ∈ ["BOOLEAN", "Nat", "Int", "STRING", "$any"])
      | none => false
  | _ => false

theorem propCallOk?_sound {O R vars : List _root_.String} {defs : List (_root_.String × List _root_.String × Expr)}
    {ρ : Env} {o : _root_.String} {args : List Expr} (k : _root_.Nat)
    (h : propCallOk? θ O R vars defs ρ o args = true) : PropAtomK θ O R vars defs k ρ (.op o args) := by
  unfold propCallOk? at h
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  obtain ⟨hρ, h⟩ := h
  split at h
  · rename_i ps y hl
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, beq_iff_eq, List.all_eq_true,
      List.mem_range] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hps, hlen⟩, hargs⟩, hna⟩, hlam⟩, hset⟩, hpr⟩, hfo⟩, h⟩ := h
    split at h
    · rename_i xs t hm
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
      refine .call hρ (mem_of_lookup hl) hm hps hlen (fun a ha => markedArgOk?_sound (hargs a ha)) ?_
        (fun j hj => by simpa using hset j hj) (fun p hp => by simpa using hpr p hp) ?_ (core?_sound h.1)
        (fun p hp => ⟨core?_sound (h.2 p hp).1.1, (h.2 p hp).1.2, (h.2 p hp).2⟩) (noOpArgs?_sound hna)
      · intro j qs b hj
        have := hlam j (List.getElem?_eq_some_iff.1 hj).1
        rw [hj] at this
        exact this
      · intro p hp j
        have := hfo p hp
        unfold kindAt
        cases hj : (θ p)[j]? with
        | none => simp [List.getD_eq_getElem?_getD, hj]
        | some b =>
          have hb : b ∈ θ p := List.mem_of_getElem? hj
          simp [List.getD_eq_getElem?_getD, hj, this b hb]
    · cases h
  · cases h

/-- Whether a property's atom, evaluated with `ρ`, is of `PropAtomK`, through `k` names of definitions. -/
def propAtomKOk? (θ : Kinds) (O R vars : List _root_.String)
    (defs : List (_root_.String × List _root_.String × Expr)) : _root_.Nat → Env → Expr → Bool
  | k, ρ, e => propAtomOk? θ O R vars defs ρ e || match h : e with
  | .op "~" [a] => propAtomKOk? θ O R vars defs k ρ a
  | .op "<=>" [a, b] => propAtomKOk? θ O R vars defs k ρ a && propAtomKOk? θ O R vars defs k ρ b
  | .op o [a, b] => ((o == "/\\" || o == "\\/" || o == "=>") && propAtomKOk? θ O R vars defs k ρ a &&
      propAtomKOk? θ O R vars defs k ρ b) || propCallOk? θ O R vars defs ρ o [a, b]
  | .op o args => propCallOk? θ O R vars defs ρ o args
  | .name y => (ρ.lookup y).isNone && match k, defs.lookup y with
    | k + 1, some ([], d) => propAtomKOk? θ O R vars defs k [] d
    | _, _ => false
  | .bind b x s body => (b matches .all || b matches .ex) && !decide (x ∈ reserved) && !decide (x ∈ R) &&
      setE? θ O R s && markedBelow defs k ρ (.bind b x s body) &&
      propAtomKOk? θ O R vars defs k ((x, .val (.bool true)) :: ρ) body
  | _ => false
termination_by k ρ e => (k, sizeOf e)
decreasing_by
  all_goals first
    | exact Prod.Lex.left _ _ (Nat.lt_succ_self _)
    | (subst h; refine Prod.Lex.right _ ?_; simp_wf; omega)

/-- What `propAtomKOk?` says of an expression of at most `n` nodes, where it says it of a name. -/
theorem propAtomKOk?_sound_of {O R vars : List _root_.String} {defs : List (_root_.String × List _root_.String × Expr)}
    (k : _root_.Nat) (nm : ∀ (ρ : Env) (y : _root_.String), ((ρ.lookup y).isNone && match k, defs.lookup y with
      | k + 1, some ([], d) => propAtomKOk? θ O R vars defs k [] d
      | _, _ => false) = true → PropAtomK θ O R vars defs k ρ (.name y)) :
    ∀ (n : _root_.Nat) {ρ : Env} {e : Expr}, sizeOf e < n → propAtomKOk? θ O R vars defs k ρ e = true →
      PropAtomK θ O R vars defs k ρ e := by
  intro n
  induction n with
  | zero => intro ρ e he; omega
  | succ n ih =>
    intro ρ e he h
    rw [propAtomKOk?.eq_def] at h
    dsimp only at h
    rcases Bool.or_eq_true_iff.1 h with h | h
    · exact (propAtomOk?_sound h).toM
    split at h
    · rename_i a
      exact .not (ih (by simp at he; omega) h)
    · rename_i a b
      simp only [Bool.and_eq_true] at h
      exact .iff (ih (by simp at he; omega) h.1) (ih (by simp at he; omega) h.2)
    · rename_i o a b _
      rcases Bool.or_eq_true_iff.1 h with h | h
      · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
        obtain ⟨⟨ho, ha⟩, hb⟩ := h
        exact .conn (by rcases ho with (h | h) | h <;> simp [h]) (ih (by simp at he; omega) ha) (ih (by simp at he; omega) hb)
      · exact propCallOk?_sound k h
    · rename_i o args _ _ _ _
      exact propCallOk?_sound k h
    · rename_i y _
      exact nm ρ y h
    · rename_i b x s body h'
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
      obtain ⟨⟨⟨⟨⟨hb, hx⟩, hxR⟩, hs⟩, hmb⟩, hbody⟩ := h
      exact .quant (by cases b <;> simp_all) hx hxR (setE?_sound hs) hmb fun u =>
        (ih (by simp at he; omega) hbody).congr _ (isNone_lookup_cons (fun _ => rfl) _ _ _)
    · cases h

theorem propAtomKOk?_sound {O R vars : List _root_.String} {defs : List (_root_.String × List _root_.String × Expr)} :
    ∀ (k : _root_.Nat) {ρ : Env} {e : Expr}, propAtomKOk? θ O R vars defs k ρ e = true →
      PropAtomK θ O R vars defs k ρ e := by
  intro k
  induction k with
  | zero => exact fun {ρ e} h => propAtomKOk?_sound_of 0 (fun ρ y h => by simp at h) (sizeOf e + 1) (Nat.lt_succ_self _) h
  | succ k ih =>
    refine fun {ρ e} h => propAtomKOk?_sound_of (k + 1) (fun ρ y h => ?_) (sizeOf e + 1) (Nat.lt_succ_self _) h
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    obtain ⟨hρ, h⟩ := h
    rcases hlk : defs.lookup y with _ | ⟨ps, d⟩
    · simp [hlk] at h
    cases ps with
    | nil =>
      simp only [hlk] at h
      exact .defName hρ (mem_of_lookup hlk) (ih h)
    | cons p ps => simp [hlk] at h

/-- Whether a property's atom, evaluated with `ρ`, is of `PropAtomM`. -/
def propAtomMOk? (θ : Kinds) (O R vars : List _root_.String)
    (defs : List (_root_.String × List _root_.String × Expr)) (ρ : Env) (e : Expr) : Bool :=
  propAtomKOk? θ O R vars defs defs.length ρ e

theorem propAtomMOk?_sound {O R vars : List _root_.String} {defs : List (_root_.String × List _root_.String × Expr)}
    {ρ : Env} {e : Expr} (h : propAtomMOk? θ O R vars defs ρ e = true) : PropAtomM θ O R vars defs ρ e :=
  propAtomKOk?_sound _ h

/-- Whether an invariant is an atom, or the name of a definition of no parameters that is one. -/
def invAtom? (θ : Kinds) (O R : List _root_.String)
    (defs : List (_root_.String × List _root_.String × Expr)) (e : Expr) : Bool :=
  atomOk? θ O R e || match e with
  | .name y => match defs.lookup y with
    | some ([], d) => atomOk? θ O R d
    | _ => false
  | _ => false

theorem invAtom?_sound {O R : List _root_.String} {defs : List (_root_.String × List _root_.String × Expr)} {e : Expr}
    (h : invAtom? θ O R defs e = true) : InvE θ O R defs e := by
  unfold invAtom? at h
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact .atom (atomOk?_sound h)
  split at h
  · split at h
    · exact .name (mem_of_lookup ‹_›) (atomOk?_sound h)
    · cases h
  · cases h

/-- Whether `e` is a side ref cannot evaluate (`OpenE`). -/
def openE? : Expr → Bool
  | .op o [.bind .choose x (.name "$any") body, _] => (o == "\\in" || o == "\\notin") && (unbindParts? .choose x body).isNone
  | _ => false

theorem openE?_sound {e : Expr} (h : openE? e = true) : OpenE e := by
  unfold openE? at h
  split at h
  · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at h
    exact .mem h.1 h.2
  · cases h

/-- Whether `e` is a `CHOOSE` over all values that is no point. -/
def openChoose? : Expr → Bool
  | .bind .choose x (.name "$any") body => (unbindParts? .choose x body).isNone
  | _ => false

/-- Whether `e` is `(CHOOSE x : P) \in S`, `(CHOOSE x : P) = v` or `v = (CHOOSE x : P)`, or `#` or `\notin` of one, of a
`CHOOSE` over all values that is no point. -/
def openR0? : Expr → Bool
  | e@(.op o [a, b]) => openE? e || ((o == "=" || o == "#") && !(a.same b) && (openChoose? a || openChoose? b))
  | e => openE? e

theorem openR0?_sound {e : Expr} (h : openR0? e = true) : OpenR e := by
  unfold openR0? at h
  split at h
  · rename_i o a b
    rcases Bool.or_eq_true_iff.1 h with h | h
    · exact .mem (openE?_sound h)
    · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
      rcases h.2 with hc | hc
      · unfold openChoose? at hc
        split at hc
        · simp only [Option.isNone_iff_eq_none] at hc
          exact .eq h.1.1 hc h.1.2
        · cases hc
      · unfold openChoose? at hc
        split at hc
        · simp only [Option.isNone_iff_eq_none] at hc
          exact .eqR h.1.1 hc h.1.2
        · cases hc
  · exact .mem (openE?_sound h)

/-- Whether `e` is a side ref cannot evaluate that TLC does not evaluate either (`OpenR`): one of `openR0?`, or `~` of one. -/
def openR? : Expr → Bool
  | .op "~" [a] => openR0? a
  | e => openR0? e

theorem openR?_sound {e : Expr} (h : openR? e = true) : OpenR e := by
  unfold openR? at h
  split at h
  · exact .not (openR0?_sound h)
  · exact openR0?_sound h

/-- Whether `e` is `a /\ b`, `a \/ b` or `a => b`, `a` an atom and `b` a side ref cannot evaluate that TLC does not
evaluate either. -/
def connOpen? (θ : Kinds) (O R : List _root_.String) : Expr → Bool
  | .op o [a, b] => (o == "/\\" || o == "\\/" || o == "=>") && atomOk? θ O R a && openR? b
  | _ => false

/-- Whether `e` is `IF p THEN a ELSE b`, `p` an atom, and of `a` and `b` an atom and a side ref cannot evaluate that TLC
does not evaluate either. -/
def ifOpen? (θ : Kinds) (O R : List _root_.String) : Expr → Bool
  | .op "IF" [p, a, b] => atomOk? θ O R p && (atomOk? θ O R a && openR? b || openR? a && atomOk? θ O R b)
  | _ => false

theorem ifOpen?_sound {O R : List _root_.String} {e : Expr} (h : ifOpen? θ O R e = true) :
    ∃ p a b, e = .op "IF" [p, a, b] ∧ AtomE θ O R p ∧ (AtomE θ O R a ∧ OpenR b ∨ OpenR a ∧ AtomE θ O R b) := by
  unfold ifOpen? at h
  split at h
  · rename_i p a b
    simp only [Bool.and_eq_true, Bool.or_eq_true] at h
    refine ⟨p, a, b, rfl, atomOk?_sound h.1, ?_⟩
    rcases h.2 with h | h
    · exact .inl ⟨atomOk?_sound h.1, openR?_sound h.2⟩
    · exact .inr ⟨openR?_sound h.1, atomOk?_sound h.2⟩
  · cases h

/-- Whether `e` is `a \/ b`, `a` a side ref cannot evaluate and `b` an atom. -/
def orOpen? (θ : Kinds) (O R : List _root_.String) : Expr → Bool
  | .op "\\/" [a, b] => openE? a && atomOk? θ O R b
  | _ => false

/-- Whether an invariant is of `InvE`. -/
def invOk? (θ : Kinds) (O R : List _root_.String)
    (defs : List (_root_.String × List _root_.String × Expr)) (e : Expr) : Bool :=
  invAtom? θ O R defs e || orOpen? θ O R e || connOpen? θ O R e || ifOpen? θ O R e || match e with
  | .name y => match defs.lookup y with
    | some ([], d) => orOpen? θ O R d || connOpen? θ O R d || ifOpen? θ O R d
    | _ => false
  | _ => false

theorem connOpen?_sound {O R : List _root_.String} {e : Expr} (h : connOpen? θ O R e = true) :
    ∃ o a b, e = .op o [a, b] ∧ (o = "/\\" ∨ o = "\\/" ∨ o = "=>") ∧ AtomE θ O R a ∧ OpenR b := by
  unfold connOpen? at h
  split at h
  · rename_i o a b
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    exact ⟨o, a, b, rfl, or_assoc.1 h.1.1, atomOk?_sound h.1.2, openR?_sound h.2⟩
  · cases h

theorem invOk?_sound {O R : List _root_.String} {defs : List (_root_.String × List _root_.String × Expr)} {e : Expr}
    (h : invOk? θ O R defs e = true) : InvE θ O R defs e := by
  unfold invOk? at h
  rcases Bool.or_eq_true_iff.1 h with h | h
  · rcases Bool.or_eq_true_iff.1 h with h | h
    · rcases Bool.or_eq_true_iff.1 h with h | h
      · rcases Bool.or_eq_true_iff.1 h with h | h
        · exact invAtom?_sound h
        · unfold orOpen? at h
          split at h
          · simp only [Bool.and_eq_true] at h
            exact .orOpen (openE?_sound h.1) (atomOk?_sound h.2)
          · cases h
      · obtain ⟨o, a, b, rfl, ho, ha, hb⟩ := connOpen?_sound h
        exact .connOpen ho ha hb
    · obtain ⟨p, a, b, rfl, hp, hab⟩ := ifOpen?_sound h
      exact .ifOpen hp hab
  split at h
  · split at h
    · rename_i hl
      rcases Bool.or_eq_true_iff.1 h with h | h
      · rcases Bool.or_eq_true_iff.1 h with h | h
        · unfold orOpen? at h
          split at h
          · simp only [Bool.and_eq_true] at h
            exact .nameOrOpen (mem_of_lookup hl) (openE?_sound h.1) (atomOk?_sound h.2)
          · cases h
        · obtain ⟨o, a, b, rfl, ho, ha, hb⟩ := connOpen?_sound h
          exact .nameConnOpen (mem_of_lookup hl) ho ha hb
      · obtain ⟨p, a, b, rfl, hp, hab⟩ := ifOpen?_sound h
        exact .nameIfOpen (mem_of_lookup hl) hp hab
    · cases h
  · cases h

/-- Whether an invariant is of `InvM`. -/
def invMOk? (θ : Kinds) (O R vars : List _root_.String)
    (defs : List (_root_.String × List _root_.String × Expr)) (e : Expr) : Bool :=
  propAtomMOk? θ O R vars defs [] e

theorem invMOk?_sound {O R vars : List _root_.String} {defs : List (_root_.String × List _root_.String × Expr)} {e : Expr}
    (h : invMOk? θ O R vars defs e = true) : InvM θ O R vars defs e :=
  propAtomMOk?_sound h

/-- Whether a part of the initial predicate is of the fragment. -/
def initOk? (θ : Kinds) (O R : List _root_.String) : Formula → Bool
  | .atom (e, ρ) _ => ρ.isEmpty && core? θ O R e
  | _ => false

/-- Whether what `ref model` checks of the module is of the fragment: its
initial predicate's conjuncts, its actions and constraints, with no
universe. An action of `[]` is an atom (`AtomE`: `ENABLED` of an action of
the fragment too), the first, which ref's search enumerates the next states
from, of `Core`. -/
def specOk? (θ : Kinds) (O R : List _root_.String)
    (defs : List (_root_.String × List _root_.String × Expr)) (md : Ref.Model) : Bool :=
  md.univ.isNone &&
  md.init.all (initOk? θ O R) &&
  md.box.all (fun a => a.2.isEmpty && atomOk? θ O R a.1) &&
  (md.box.head?.all fun a => core? θ O R a.1) &&
  md.constraints.all (invOk? θ O R defs) && md.actionConstraints.all (invOk? θ O R defs)

theorem specOk?_sound {O R : List _root_.String} {defs : List (_root_.String × List _root_.String × Expr)}
    {md : Ref.Model} (h : specOk? θ O R defs md = true) :
    md.univ = none ∧ (∀ f ∈ md.init, ∃ e pos, f = .atom (e, []) pos ∧ Core θ O R e) ∧
    (∀ a ∈ md.box, a.2 = [] ∧ AtomE θ O R a.1) ∧ (∀ a rest, md.box = a :: rest → Core θ O R a.1) ∧
    (∀ e ∈ md.constraints, InvE θ O R defs e) ∧ (∀ e ∈ md.actionConstraints, InvE θ O R defs e) := by
  simp only [specOk?, initOk?, Bool.and_eq_true, List.all_eq_true, Option.isNone_iff_eq_none, List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨hu, hi⟩, hb⟩, hh⟩, hk⟩, hak⟩ := h
  have hhd : ∀ a rest, md.box = a :: rest → Core θ O R a.1 := fun a rest hbx => by
    rw [hbx] at hh
    simp only [List.head?_cons, Option.all_some] at hh
    exact core?_sound hh
  refine ⟨hu, fun f hf => ?_, fun a ha => ⟨(hb a ha).1, atomOk?_sound (hb a ha).2⟩, hhd,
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

/-- The world `mkWorld` makes has no universe of states and no `ENABLED` answer. -/
theorem mkWorld_blind {m : Module} {cfg : Config} {w : World} (h : mkWorld m cfg = .ok w) :
    w.states = none ∧ (w.enabled = none ∧ w.cdot = none) := by
  unfold mkWorld at h
  obtain ⟨consts, -, h⟩ := bind_ok h
  obtain ⟨substs, -, h⟩ := bind_ok h
  cases h
  exact ⟨rfl, rfl, rfl⟩

/-- `mkModel` evaluates in the world `mkWorld` makes, with what ENABLED
enumerates added, and, of no universe, has none. -/
theorem mkModel_ctx {m : Module} {cfg : Config} {md : Ref.Model} (h : mkModel m cfg none = .ok md) :
    ∃ w w' : World, mkWorld m cfg = .ok w ∧ md.c = tie Oracle.exec w' fuel ∧ w'.defs = w.defs ∧
      w'.vars = w.vars ∧ md.univ = none ∧ w'.states = none ∧
      (w'.enabled = some (enabledAt (tie Oracle.exec { w with states := none } fuel)) ∧
        w'.cdot = some (cdotBy (tie Oracle.exec { w with states := none } fuel))) ∧ (w.enabled = none ∧ w.cdot = none) := by
  unfold mkModel at h
  obtain ⟨w, hw, h⟩ := bind_ok h
  obtain ⟨states, -, h⟩ := bind_ok h
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · obtain ⟨_, -, h⟩ := bind_ok h; cases h; exact ⟨w, _, hw, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, (mkWorld_blind hw).2⟩
  · cases h; exact ⟨w, _, hw, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, (mkWorld_blind hw).2⟩
  · exfalso; revert h; simp [undef, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

/-- The world `mkModel` evaluates in answers `ENABLED` as every model does (`EnabledOk`). -/
theorem mkModel_enabledOk {m : Module} {cfg : Config} {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {w' : World} {n : _root_.Nat} (hc : md.c = tie Oracle.exec w' n) {V : Type _} {M : Model V} (hM : M.Axioms)
    {ι : _root_.String → V} (hι : M.Fresh ι) {θ : Kinds} (hk : fuel + 1000 ≤ θ.depth)
    (hv : ∀ x ∈ ["BOOLEAN", "Nat", "Int", "STRING", "$any"], x ∉ w'.vars) : EnabledOk M ι θ w'.defs w' := by
  obtain ⟨w₁, w'', -, hc'', hd'', hv'', -, hst, hen, hen₁⟩ := mkModel_ctx hmd
  obtain rfl : w' = w'' := by simpa [tie_w] using congrArg Ctx.w (hc.symm.trans hc'')
  exact enabledOk_oracle hM hι (w₀ := { w₁ with states := none }) ⟨hd''.symm, hv''.symm, rfl, hen₁.1, hen₁.2⟩ hv hst hen hk

/-- The world `mkWorld` gives, of a configuration that gives constants
values and substitutes for constants or definitions `C <- D` only
definitions `D` of the module: its definitions are the module's, each
`C` defined as its `D` is, in an order `order` that names each, and its
constants `mkWorld`'s. -/
theorem mkWorld_defs {m : Module} {cfg : Config}
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {order : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true) :
    w.vars = m.vars ∧ ∀ y, w.defs.lookup y =
      (modWorld (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)
        (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars).defs.lookup y := by
  have hs : ∀ p ∈ cfg.allSubsts, p.2 ∉ cfg.allConsts.map (·.1) ∧ p.2 ∈ m.defs.map (·.1) := by simpa using hsub
  obtain ⟨Γ, hΓ, rfl⟩ := mkWorld_substs m cfg hs hw
  rw [constsOf_eq]
  refine ⟨rfl, fun y => ?_⟩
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

/-- The world `ref model` evaluates in, of such a configuration: its
definitions `mkWorld`'s. -/
theorem model_world {m : Module} {cfg : Config}
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true) :
    ∃ w' n, md.c = tie Oracle.exec w' n ∧ w'.vars = m.vars ∧ md.univ = none ∧ ∀ y, w'.defs.lookup y =
      (modWorld (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)
        (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars).defs.lookup y := by
  obtain ⟨hv₀, hd₀⟩ := mkWorld_defs hsub hw hord
  obtain ⟨w₀, w', hw₀, hc, hd, hv, hu, -⟩ := mkModel_ctx hmd
  rw [hw] at hw₀; cases hw₀
  exact ⟨w', _, hc, hv.trans hv₀, hu, fun y => hd ▸ hd₀ y⟩

universe u in
/-- Where `ref model` reports an invariant of a module violated, of a
configuration that gives constants values and substitutes for constants
or definitions `C <- D` only definitions `D` of the module, and the
checkers find the module (its constants `Γ`, as `mkWorld` gives them; its
definitions, each `C` defined as its `D` is, in an order `order` that
names each) and what `ref model` checks of it of the fragment, a run of
the specification ends at a state the invariant is false of, in every
model of TLAPS's axioms where the constants are as ref has them. -/
theorem model_invariant_violated {m : Module} {cfg : Config}
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)
      (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true)
    {x d} (h : md.ReportsInvariant x d) (hinv : ∀ e, (x, e) ∈ md.invariants → invOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs
      (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) e = true) :
    ∃ e, (x, e) ∈ md.invariants ∧ ∃ (k : _root_.Nat) (p : _root_.Nat → State), ∀ (V : Type u) (M : Model V),
      M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      (specSys M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)
        (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md).init (p 0) ∧
      (∀ i < k, (specSys M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)
        (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md).step (p i) (p (i + 1))) ∧
      ¬ M.holds (M.sem (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length))
        (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) e (M.moment ι (p k) (p k))) := by
  obtain ⟨w', n, hc, hv, hu, hwd⟩ := model_world hsub hw hmd hord
  obtain ⟨w₁, w'', hw₁, hc'', hd'', hv'', -, hst, hen, hen₁⟩ := mkModel_ctx hmd
  obtain rfl : w' = w'' := by simpa [tie_w] using congrArg Ctx.w (hc.symm.trans hc'')
  obtain ⟨-, hi, hbA, hhA, hk, hak⟩ := specOk?_sound hspec
  have hb := BoxOk.mk hbA hhA hst ⟨_, _, hen, (modOk?_sound hok).depth, hd''.symm, hv''.symm, rfl, hen₁⟩
  obtain ⟨e, hxe, k, p, hp⟩ := invariant_violated (modOk?_sound hok) hc hwd hv hu hst hen (modOk?_sound hok).depth hd''.symm hv''.symm rfl hen₁ hi hb h
    fun e he => invOk?_sound (hinv e he)
  exact ⟨e, hxe, k, p, fun V M hM ι hι => hp V M hM ι hι ((modOk?_sound hok).wf hM hι)⟩

universe u in
/-- Where `ref model` reports an invariant of a module not violated, of
such a configuration and the checkers find the
module and what `ref model` checks of it of the fragment, the invariant
holds at every state of every behavior of the specification, in every
model of TLAPS's axioms where the constants are as ref has them. -/
theorem model_invariant_holds {m : Module} {cfg : Config}
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)
      (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true)
    {r} (h : md.check = .ok r) {x e} (hxe : (x, e) ∈ md.invariants)
    (hinv : invOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) e = true) (hx : ∀ d, (x, d) ∉ r.invariants) :
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      ∀ b : _root_.Nat → _root_.String → V,
      modelInit M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)
        (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars md (b 0) →
      (∀ i, b (i + 1) = b i ∨ modelStep M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)
        (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars md (b i) (b (i + 1))) →
      ∀ k, M.holds (M.sem (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length))
        (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) e ⟨b k, b k, false⟩) := by
  obtain ⟨w', n, hc, hv, hu, hwd⟩ := model_world hsub hw hmd hord
  obtain ⟨w₁, w'', hw₁, hc'', hd'', hv'', -, hst, hen, hen₁⟩ := mkModel_ctx hmd
  obtain rfl : w' = w'' := by simpa [tie_w] using congrArg Ctx.w (hc.symm.trans hc'')
  obtain ⟨-, hi, hbA, hhA, hk, hak⟩ := specOk?_sound hspec
  have hb := BoxOk.mk hbA hhA hst ⟨_, _, hen, (modOk?_sound hok).depth, hd''.symm, hv''.symm, rfl, hen₁⟩
  exact fun V M hM ι hι => invariant_holds (modOk?_sound hok) hc hwd hv hu hst hen (modOk?_sound hok).depth hd''.symm hv''.symm rfl hen₁ hk hak hi hb h hxe
    (invOk?_sound hinv) hx V M hM ι hι ((modOk?_sound hok).wf hM hι)

universe u in
/-- Where `ref model` reports an invariant of a module violated, of a
configuration that gives constants values and substitutes for constants
or definitions `C <- D` only definitions `D` of the module, and the
checkers find the module (its constants `Γ`, as `mkWorld` gives them; its
definitions, each `C` defined as its `D` is, in an order `order` that
names each) and what `ref model` checks of it of the fragment, a run of
the specification ends at a state the invariant is false of, in every
model of TLAPS's axioms where the constants are as ref has them. -/
theorem model_invariant_violatedM {m : Module} {cfg : Config}
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)
      (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true)
    {x d} (h : md.ReportsInvariant x d) (hinv : ∀ e, (x, e) ∈ md.invariants → invMOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs m.vars
      (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) e = true) :
    ∃ e, (x, e) ∈ md.invariants ∧ ∃ (k : _root_.Nat) (p : _root_.Nat → State), ∀ (V : Type u) (M : Model V),
      M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      (specSys M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)
        (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md).init (p 0) ∧
      (∀ i < k, (specSys M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)
        (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md).step (p i) (p (i + 1))) ∧
      ¬ M.holds (atomM M ι (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length))
        (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) [] e (M.moment ι (p k) (p k))) := by
  obtain ⟨w', n, hc, hv, hu, hwd⟩ := model_world hsub hw hmd hord
  obtain ⟨w₁, w'', hw₁, hc'', hd'', hv'', -, hst, hen, hen₁⟩ := mkModel_ctx hmd
  obtain rfl : w' = w'' := by simpa [tie_w] using congrArg Ctx.w (hc.symm.trans hc'')
  obtain ⟨-, hi, hbA, hhA, hk, hak⟩ := specOk?_sound hspec
  have hb := BoxOk.mk hbA hhA hst ⟨_, _, hen, (modOk?_sound hok).depth, hd''.symm, hv''.symm, rfl, hen₁⟩
  obtain ⟨e, hxe, k, p, hp⟩ := invariantM_violated (modOk?_sound hok) hc hwd hv hu hst hen (modOk?_sound hok).depth hd''.symm hv''.symm rfl hen₁ hi hb h
    fun e he => invMOk?_sound (hinv e he)
  exact ⟨e, hxe, k, p, fun V M hM ι hι => hp V M hM ι hι ((modOk?_sound hok).wf hM hι)⟩

universe u in
/-- Where `ref model` reports an invariant of a module not violated, of
such a configuration and the checkers find the
module and what `ref model` checks of it of the fragment, the invariant
holds at every state of every behavior of the specification, in every
model of TLAPS's axioms where the constants are as ref has them. -/
theorem model_invariant_holdsM {m : Module} {cfg : Config}
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)
      (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true)
    {r} (h : md.check = .ok r) {x e} (hxe : (x, e) ∈ md.invariants)
    (hinv : invMOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs m.vars (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) e = true) (hx : ∀ d, (x, d) ∉ r.invariants) :
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      ∀ b : _root_.Nat → _root_.String → V,
      modelInit M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)
        (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars md (b 0) →
      (∀ i, b (i + 1) = b i ∨ modelStep M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)
        (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars md (b i) (b (i + 1))) →
      ∀ k, M.holds (atomM M ι (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length))
        (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) [] e ⟨b k, b k, false⟩) := by
  obtain ⟨w', n, hc, hv, hu, hwd⟩ := model_world hsub hw hmd hord
  obtain ⟨w₁, w'', hw₁, hc'', hd'', hv'', -, hst, hen, hen₁⟩ := mkModel_ctx hmd
  obtain rfl : w' = w'' := by simpa [tie_w] using congrArg Ctx.w (hc.symm.trans hc'')
  obtain ⟨-, hi, hbA, hhA, hk, hak⟩ := specOk?_sound hspec
  have hb := BoxOk.mk hbA hhA hst ⟨_, _, hen, (modOk?_sound hok).depth, hd''.symm, hv''.symm, rfl, hen₁⟩
  exact fun V M hM ι hι => invariantM_holds (modOk?_sound hok) hc hwd hv hu hst hen (modOk?_sound hok).depth hd''.symm hv''.symm rfl hen₁ hk hak hi hb h hxe
    (invMOk?_sound hinv) hx V M hM ι hι ((modOk?_sound hok).wf hM hι)

universe u in
/-- Where `ref model` reports a deadlock, of such a configuration, and the
checkers find the module, what `ref model` checks of it and its
next-state action of the fragment, a run of the specification ends at a
state from which the action allows no step, in every model where the
constants are as ref has them. -/
theorem model_deadlock_reached {m : Module} {cfg : Config}
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true) (hnext : nextOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs md = true)
    {d} (h : md.ReportsDeadlock d) :
    ∃ a, md.next = some a ∧ ∃ (k : _root_.Nat) (p : _root_.Nat → State), ∀ (V : Type u) (M : Model V),
      M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      (specSys M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md).init (p 0) ∧ (∀ i < k, (specSys M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md).step (p i) (p (i + 1))) ∧
      ∀ m' : _root_.String → V, (∀ x ∉ m.vars, m' x = M.default) →
        ¬ M.holds (M.sem (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) a.1 ⟨(M.moment ι (p k) (p k)).cur, m', false⟩) := by
  obtain ⟨w', n, hc, hv, hu, hwd⟩ := model_world hsub hw hmd hord
  obtain ⟨w₁, w'', hw₁, hc'', hd'', hv'', -, hst, hen, hen₁⟩ := mkModel_ctx hmd
  obtain rfl : w' = w'' := by simpa [tie_w] using congrArg Ctx.w (hc.symm.trans hc'')
  obtain ⟨-, hi, hbA, hhA, hk, hak⟩ := specOk?_sound hspec
  have hb := BoxOk.mk hbA hhA hst ⟨_, _, hen, (modOk?_sound hok).depth, hd''.symm, hv''.symm, rfl, hen₁⟩
  obtain ⟨a, ha, k, p, hp⟩ := deadlock_reached (modOk?_sound hok) hc hwd hv hu hi hb (nextOk?_sound hnext) h
  exact ⟨a, ha, k, p, fun V M hM ι hι => hp V M hM ι hι ((modOk?_sound hok).wf hM hι)⟩

universe u in
/-- Where `ref model` checks deadlock and reports none, of such a
configuration and the checkers find the module,
what `ref model` checks of it and its next-state action of the fragment,
the action allows a step from each state of each behavior of the
specification, in every model where the constants are as ref has
them. -/
theorem model_deadlock_free {m : Module} {cfg : Config}
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true) (hnext : nextOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs md = true)
    (hdl : md.deadlock = true) {r} (h : md.check = .ok r) (hd : r.deadlock = none) {a} (hna : md.next = some a) :
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      ∀ b : _root_.Nat → _root_.String → V, modelInit M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars md (b 0) →
      (∀ i, b (i + 1) = b i ∨ modelStep M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars md (b i) (b (i + 1))) →
      ∀ k, ∃ m' : _root_.String → V, (∀ x ∉ m.vars, m' x = M.default) ∧
        M.holds (M.sem (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) a.1 ⟨b k, m', false⟩) := by
  obtain ⟨w', n, hc, hv, hu, hwd⟩ := model_world hsub hw hmd hord
  obtain ⟨w₁, w'', hw₁, hc'', hd'', hv'', -, hst, hen, hen₁⟩ := mkModel_ctx hmd
  obtain rfl : w' = w'' := by simpa [tie_w] using congrArg Ctx.w (hc.symm.trans hc'')
  obtain ⟨-, hi, hbA, hhA, hk, hak⟩ := specOk?_sound hspec
  have hb := BoxOk.mk hbA hhA hst ⟨_, _, hen, (modOk?_sound hok).depth, hd''.symm, hv''.symm, rfl, hen₁⟩
  exact fun V M hM ι hι => deadlock_free (modOk?_sound hok) hc hwd hv hu hst hen (modOk?_sound hok).depth hd''.symm hv''.symm rfl hen₁ hk hak hi hb
    (nextOk?_sound hnext) hdl h hd hna V M hM ι hι ((modOk?_sound hok).wf hM hι)

universe u in
/-- Where `ref model` reports a property holds, of such a configuration
and the checkers find the module, what `ref model`
checks of it, and the atoms of the formula it searched for (the
fairness and the property's negation, as `toLtl` writes them) of
`PropAtom`: no behavior of the specification in a model of TLAPS's
axioms, where the constants are as ref has them, satisfies that formula, its atoms meaning what
`atomIn` has them mean in the model; and the guards of each `CASE` the
formula was written with leave no value open at any moment of it (`CalmIn`). -/
theorem model_property_holds_model {m : Module} {cfg : Config}
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true)
    {r} (h : md.check = .ok r) {x} (hx : (x, .ok true) ∈ r.properties) :
    ∃ e f Z, (x, e) ∈ md.properties ∧ toLtl md.c [] false e 0 Z = .ok f ∧
      ((md.fairness.foldl .and f).All (fun a => valsOk? Rs a.2 = true ∧
          propAtomOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs m.vars
            (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) a.2 a.1 = true) →
      ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      ∀ b : _root_.Nat → _root_.String → V, modelInit M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars md (b 0) →
      (∀ i, modelStep M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars md (b i) (b (i + 1))) →
      CalmIn M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md.c
        (AtomOkP θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs m.vars (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order)) Z b ∧
      ¬ (md.fairness.foldl .and f).Sat (fun a s t pos => M.holds (atomIn M ι (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) a.2 a.1 ⟨s, t, false⟩) ↔ pos = true) b) := by
  obtain ⟨w', n, hc, hv, hu, hwd⟩ := model_world hsub hw hmd hord
  obtain ⟨w₁, w'', hw₁, hc'', hd'', hv'', -, hst, hen, hen₁⟩ := mkModel_ctx hmd
  obtain rfl : w' = w'' := by simpa [tie_w] using congrArg Ctx.w (hc.symm.trans hc'')
  obtain ⟨-, hi, hbA, hhA, hk, hak⟩ := specOk?_sound hspec
  have hb := BoxOk.mk hbA hhA hst ⟨_, _, hen, (modOk?_sound hok).depth, hd''.symm, hv''.symm, rfl, hen₁⟩
  obtain ⟨e, f, Z, hxe, hf, hn⟩ := property_holds_model (modOk?_sound hok) hc hwd hv hu hk hak hst hen (modOk?_sound hok).depth
    hd''.symm hv''.symm rfl hen₁ hi hb h hx
  exact ⟨e, f, Z, hxe, hf, fun ha V M hM ι hι => hn (ha.imp fun _ ⟨h1, h2⟩ =>
    ⟨valsOk?_sound h1, valsOk?_apart h1, propAtomOk?_sound h2⟩) V M hM ι hι ((modOk?_sound hok).wf hM hι)⟩

universe u in
/-- Where `ref model` reports a property violated, of such a
configuration with no constraints, and the checkers find the module,
what `ref model` checks of it, and the atoms of the formula it searched
for (the fairness and the property's negation, as `toLtl` writes them)
of `PropAtom`: it has a lasso of states that, in every model of TLAPS's
axioms where the constants are as ref has them, draws a behavior of the
specification satisfying that formula, its atoms meaning what `atomIn` has them mean
in the model. -/
theorem model_property_violated_model {m : Module} {cfg : Config}
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    (hcon : md.constraints = []) (hacon : md.actionConstraints = [])
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true)
    {r} (h : md.check = .ok r) {x} (hx : (x, .ok false) ∈ r.properties) :
    ∃ e f, (x, e) ∈ md.properties ∧
      ∃ (trace : List State) (j : _root_.Nat) (hj : j < trace.length), toLtl md.c [] false e 0 (md.settledOn trace j hj) = .ok f ∧
      ((md.fairness.foldl .and f).All (fun a => valsOk? Rs a.2 = true ∧
          propAtomOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs m.vars
            (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) a.2 a.1 = true) →
      ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      let b := fun i x => (((lasso trace j hj i).lookup x).map (M.ofVal ι)).getD M.default
      modelInit M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars md (b 0) ∧
      (∀ i, modelStep M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars md (b i) (b (i + 1))) ∧
      CalmIn M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md.c
        (AtomOkP θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs m.vars (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order)) (md.settledOn trace j hj) b ∧
      (md.fairness.foldl .and f).Sat (fun a s t pos => M.holds (atomIn M ι (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) a.2 a.1 ⟨s, t, false⟩) ↔ pos = true) b) := by
  obtain ⟨w', n, hc, hv, -, hwd⟩ := model_world hsub hw hmd hord
  obtain ⟨w₁, w'', hw₁, hc'', hd'', hv'', -, hst, hen, hen₁⟩ := mkModel_ctx hmd
  obtain rfl : w' = w'' := by simpa [tie_w] using congrArg Ctx.w (hc.symm.trans hc'')
  obtain ⟨-, hi, hbA, hhA, hk, hak⟩ := specOk?_sound hspec
  have hb := BoxOk.mk hbA hhA hst ⟨_, _, hen, (modOk?_sound hok).depth, hd''.symm, hv''.symm, rfl, hen₁⟩
  obtain ⟨e, f, hxe, trace, j, hj, hf, hn⟩ := property_violated_model (modOk?_sound hok) hc hwd hv hcon hacon hst hen (modOk?_sound hok).depth
    hd''.symm hv''.symm rfl hen₁ hi hb h hx
  exact ⟨e, f, hxe, trace, j, hj, hf, fun ha V M hM ι hι => hn (ha.imp fun _ ⟨h1, h2⟩ =>
    ⟨valsOk?_sound h1, valsOk?_apart h1, propAtomOk?_sound h2⟩) V M hM ι hι ((modOk?_sound hok).wf hM hι)⟩

universe u in
/-- Where `ref model` reports a property holds, of such a configuration
and the checkers find the module, what `ref model`
checks of it, and the atoms of the formula it searched for (the
fairness and the property's negation, as `toLtl` writes them) of
`PropAtom`: no behavior of the specification in a model of TLAPS's
axioms, where the constants are as ref has them, satisfies that formula, its atoms meaning what
`atomM` has them mean in the model; and the guards of each `CASE` the
formula was written with leave no value open at any moment of it (`CalmIn`). -/
theorem model_property_holds_modelM {m : Module} {cfg : Config}
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true)
    {r} (h : md.check = .ok r) {x} (hx : (x, .ok true) ∈ r.properties) :
    ∃ e f Z, (x, e) ∈ md.properties ∧ toLtl md.c [] false e 0 Z = .ok f ∧
      ((md.fairness.foldl .and f).All (fun a => valsOk? Rs a.2 = true ∧
          propAtomMOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs m.vars
            (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) a.2 a.1 = true) →
      ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      ∀ b : _root_.Nat → _root_.String → V, modelInit M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars md (b 0) →
      (∀ i, modelStep M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars md (b i) (b (i + 1))) →
      CalmIn M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md.c
        (AtomOkP θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs m.vars (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order)) Z b ∧
      ¬ (md.fairness.foldl .and f).Sat (fun a s t pos => M.holds (atomM M ι (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) a.2 a.1 ⟨s, t, false⟩) ↔ pos = true) b) := by
  obtain ⟨w', n, hc, hv, hu, hwd⟩ := model_world hsub hw hmd hord
  obtain ⟨w₁, w'', hw₁, hc'', hd'', hv'', -, hst, hen, hen₁⟩ := mkModel_ctx hmd
  obtain rfl : w' = w'' := by simpa [tie_w] using congrArg Ctx.w (hc.symm.trans hc'')
  obtain ⟨-, hi, hbA, hhA, hk, hak⟩ := specOk?_sound hspec
  have hb := BoxOk.mk hbA hhA hst ⟨_, _, hen, (modOk?_sound hok).depth, hd''.symm, hv''.symm, rfl, hen₁⟩
  obtain ⟨e, f, Z, hxe, hf, hn⟩ := propertyM_holds_model (modOk?_sound hok) hc hwd hv hu hk hak hst hen (modOk?_sound hok).depth
    hd''.symm hv''.symm rfl hen₁ hi hb h hx
  exact ⟨e, f, Z, hxe, hf, fun ha V M hM ι hι => hn (ha.imp fun _ ⟨h1, h2⟩ =>
    ⟨valsOk?_sound h1, valsOk?_apart h1, propAtomMOk?_sound h2⟩) V M hM ι hι ((modOk?_sound hok).wf hM hι)⟩

universe u in
/-- Where `ref model` reports a property violated, of such a
configuration with no constraints, and the checkers find the module,
what `ref model` checks of it, and the atoms of the formula it searched
for (the fairness and the property's negation, as `toLtl` writes them)
of `PropAtomM`: it has a lasso of states that, in every model of TLAPS's
axioms where the constants are as ref has them, draws a behavior of the
specification satisfying that formula, its atoms meaning what `atomM` has them mean
in the model. -/
theorem model_property_violated_modelM {m : Module} {cfg : Config}
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    (hcon : md.constraints = []) (hacon : md.actionConstraints = [])
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true)
    {r} (h : md.check = .ok r) {x} (hx : (x, .ok false) ∈ r.properties) :
    ∃ e f, (x, e) ∈ md.properties ∧
      ∃ (trace : List State) (j : _root_.Nat) (hj : j < trace.length), toLtl md.c [] false e 0 (md.settledOn trace j hj) = .ok f ∧
      ((md.fairness.foldl .and f).All (fun a => valsOk? Rs a.2 = true ∧
          propAtomMOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs m.vars
            (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) a.2 a.1 = true) →
      ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      let b := fun i x => (((lasso trace j hj i).lookup x).map (M.ofVal ι)).getD M.default
      modelInit M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars md (b 0) ∧
      (∀ i, modelStep M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars md (b i) (b (i + 1))) ∧
      CalmIn M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md.c
        (AtomOkP θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs m.vars (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order)) (md.settledOn trace j hj) b ∧
      (md.fairness.foldl .and f).Sat (fun a s t pos => M.holds (atomM M ι (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) a.2 a.1 ⟨s, t, false⟩) ↔ pos = true) b) := by
  obtain ⟨w', n, hc, hv, -, hwd⟩ := model_world hsub hw hmd hord
  obtain ⟨w₁, w'', hw₁, hc'', hd'', hv'', -, hst, hen, hen₁⟩ := mkModel_ctx hmd
  obtain rfl : w' = w'' := by simpa [tie_w] using congrArg Ctx.w (hc.symm.trans hc'')
  obtain ⟨-, hi, hbA, hhA, hk, hak⟩ := specOk?_sound hspec
  have hb := BoxOk.mk hbA hhA hst ⟨_, _, hen, (modOk?_sound hok).depth, hd''.symm, hv''.symm, rfl, hen₁⟩
  obtain ⟨e, f, hxe, trace, j, hj, hf, hn⟩ := propertyM_violated_model (modOk?_sound hok) hc hwd hv hcon hacon hst hen (modOk?_sound hok).depth
    hd''.symm hv''.symm rfl hen₁ hi hb h hx
  exact ⟨e, f, hxe, trace, j, hj, hf, fun ha V M hM ι hι => hn (ha.imp fun _ ⟨h1, h2⟩ =>
    ⟨valsOk?_sound h1, valsOk?_apart h1, propAtomMOk?_sound h2⟩) V M hM ι hι ((modOk?_sound hok).wf hM hι)⟩

/-- An order of `defs` putting each after those it mentions, where one
does, but operators that apply each other (`cyclic?`), which it keeps
together: a guess `modOk?` confirms. -/
def topo (defs : List (_root_.String × List _root_.String × Expr)) : List _root_.String := Id.run do
  let names := defs.map (·.1)
  let env := defsEnv defs
  let mut placed : List _root_.String := []
  let mut rest := defs
  for _ in [0:defs.length] do
    match rest.find? (fun q => names.all fun y => placed.contains y || !mentions? y q.2.2 ||
        (!q.2.1.isEmpty && (y == q.1 || reaches env q.1 32 [y]))) with
    | some q =>
      placed := placed ++ [q.1]
      rest := rest.filter (·.1 != q.1)
    | none => pure ()
  pure (placed ++ rest.map (·.1))

/-- `f` applied to `a` until it gives `a` back, at most `n` times. -/
def fixpoint {α} [BEq α] (f : α → α) : _root_.Nat → α → α
  | 0, a => a
  | n + 1, a => let b := f a; if b == a then a else fixpoint f n b

/-- Which definitions of `defs` are sets (`S`) and which are read only as
recursive functions or not at all (`Rs`: of the rest, those outside
`Core`, operators too): a guess `modOk?` confirms. -/
def setsOf (θ : Kinds) (defs : List (_root_.String × List _root_.String × Expr)) : List _root_.String × List _root_.String :=
  let N := (defs.filter fun q => q.2.1.isEmpty && (θ.fcns q.1 || !θ.flat && match q.2.2 with
    | .bind .recfcn _ (.name "Nat") (.letIn _ [] (.name "$self") _) => true
    | _ => false)).map (·.1)
  let step := fun ((S, Rs) : List _root_.String × List _root_.String) =>
    let O := opsOf defs S
    let S := N ++ (defs.filter fun q => q.2.1.isEmpty && !N.contains q.1 && !core? θ O N q.2.2 &&
      setE? θ O N q.2.2).map (·.1)
    let O := opsOf defs S
    (S, N ++ (defs.filter fun q => !N.contains q.1 && !(q.2.1.isEmpty && S.contains q.1) &&
      !core? θ (opsIn q.2.1 (θ q.1) ++ O) Rs q.2.2 &&
      !(θ.sets q.1 && setE? θ (opsIn q.2.1 (θ q.1) ++ O) Rs q.2.2)).map (·.1))
  fixpoint step (2 * defs.length + 2) (N, N)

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

/-- Which operators are recursive: those of `defs` that apply themselves through others. -/
def recsOf (defs : List (_root_.String × List _root_.String × Expr)) : _root_.String → Bool :=
  let spans := spanNames defs
  fun x => defs.any (fun q => q.1 == x && !q.2.1.isEmpty) && spans.contains x

/-- The adjacent pairs of definitions that are written as `fixPair?` asks, but for what it checks of them. -/
def fixShapes : List (_root_.String × List _root_.String × Expr) →
    List ((_root_.String × List _root_.String × Expr) × (_root_.String × List _root_.String × Expr))
  | A :: B :: rest =>
    (if A.2.1.isEmpty && B.2.1.isEmpty && (match fixFcnOf? A.2.2 with
        | some (_, f2) => f2 == B.1 && (fixLitOf? B.2.2).isSome
        | none => false) then [(A, B)] else []) ++ fixShapes (B :: rest)
  | _ => []

/-- Each operator's parameters, whether each is an operator, and whether
it is a set, its body a set expression but not `Core`: guessed again until
no more become one, as one may through another. A parameter is an
operator where the body applies it, and along each call `o(.., q, ..)` in
`y`: where `q` names an operator, a set or an operator parameter of `y`,
`o`'s parameter is one; where `o`'s parameter is one, so is `y`'s `q`. A
guess the checkers above check. -/
def kindsOfGen (shadow : Bool) (defs : List (_root_.String × List _root_.String × Expr)) : Kinds :=
  -- each operator with its scope, the index of the definition it is or is in, and whether it is a `LET`'s
  let allS : List (_root_.Nat × Bool × _root_.String × List _root_.String × Expr) :=
    defs.zipIdx.map (fun (q, i) => (i, false, q.1, q.2.1, q.2.2)) ++
    defs.zipIdx.flatMap fun (q, i) => (subs q.2.2).filterMap fun
      | .letIn y ps d _ => some (i, true, y, ps, d)
      | _ => none
  let all := allS.map fun (_, _, y, ps, d) => (y, ps, d)
  -- the operators of scope `c` that a call in `c` of `o` may mean: the `LET`s of `c`, and the definitions
  -- (those a `LET` of `c` called `o` hides, where `shadow`): no other definition's `LET` is one
  let recv (c : _root_.Nat) (o : _root_.String) (e : _root_.Nat × Bool × _root_.String × List _root_.String × Expr) : Bool :=
    e.2.2.1 == o && (if e.2.1 then e.1 == c else
      !shadow || e.1 == c || !allS.any fun e' => e'.2.1 && e'.1 == c && e'.2.2.1 == o)
  -- the names of operators and of sets, with their scopes; those in sight of scope `c`
  let vis := fun (N : List (_root_.Nat × Bool × _root_.String)) (c : _root_.Nat) =>
    (N.filter fun e => !e.2.1 || e.1 == c).map (·.2.2)
  let named := fixpoint (fun N => (allS.filter fun (s, _, _, ps, d) => let θ₀ : Kinds := { params := fun _ => [] }
    !ps.isEmpty || !core? θ₀ (vis N s) [] d && setE? θ₀ (vis N s) [] d).map fun (s, m, y, _) => (s, m, y))
    (all.length + 1) []
  let calls := allS.map fun (c, _, _, _, d) => (c, subs d)
  -- an argument that is a set expression, no name: its parameter is bound to a set, one of the names that are sets
  let isSetArg (c : _root_.Nat) (a : Expr) : Bool := (match a with | .name _ | .lambda .. => false | _ => true) &&
    !core? { params := fun _ => [] } (vis named c) [] a && setE? { params := fun _ => [] } (vis named c) [] a
  let params (ks : List (List Bool)) := allS.zipIdx.map fun (e, ix) => (e.2.2.2.1.zipIdx.map fun (p, i) =>
    (subs e.2.2.2.2).any (fun | .op o (_ :: _) => o == p | _ => false) ||
    calls.zipIdx.any fun ((c, es), iy) => es.any fun
      | .op o args => (List.range args.length).any fun j => match args[j]? with
        | some (.name q) =>
          (recv c o e && j == i && ((vis named c).contains q || q ∈ ["Nat", "Int", "STRING"] ||
              (((ks.getD iy []).zip (allS.getD iy e).2.2.2.1).any fun (k, q') => k && q' == q))) ||
          (iy == ix && q == p && allS.zipIdx.any fun (e', ie') => recv c o e' && (ks.getD ie' []).getD j false)
        | some a => recv c o e && j == i && isSetArg c a
        | _ => false
      | _ => false)
  let ks := fixpoint params (all.foldl (· + ·.2.1.length) 1) []
  -- an operator parameter that a call passes a set-valued lambda for may be set-valued: it is a set, as its operator's
  -- body is, which calls it
  let isSetLam (c : _root_.Nat) (a : Expr) : Bool := match a with
    | .lambda _ b => !core? { params := fun _ => [] } (vis named c) [] b && setE? { params := fun _ => [] } (vis named c) [] b
    | _ => false
  let sps := allS.zipIdx.map fun (e, ix) => e.2.2.2.1.zipIdx.map fun (_, i) =>
    (ks.getD ix []).getD i false && calls.any fun (c, es) => es.any fun
      | .op o args => recv c o e && match args[i]? with | some a => isSetLam c a | none => false
      | _ => false
  let θ : Kinds := { params := fun x => match allS.zipIdx.find? (fun (e, _) => e.2.2.1 == x) with
    | some (_, ix) => ks.getD ix []
    | none => [] }
  let θ : Kinds := { θ with setPar := fun x => match allS.zipIdx.find? (fun (e, _) => e.2.2.1 == x) with
    | some (_, ix) => sps.getD ix []
    | none => [] }
  let setParams := allS.zipIdx.flatMap fun (e, ix) => e.2.2.2.1.zipIdx.filterMap fun (p, i) =>
    if (sps.getD ix []).getD i false then some p else none
  let O := opsOf defs (setsOf θ defs).1
  let recs := recsOf defs
  -- the operators that are sets: those a LET defines too, as letKinds has them
  let sets (Ss : List _root_.String) := (all.filter fun
    | (x, ps@(_ :: _), d) =>
      let θ := { θ with sets := (· ∈ Ss), recursive := recs }
      (!mentions? x d || finSet? θ (opsIn ps (θ x) ++ O) [] d) && !core? θ (opsIn ps (θ x) ++ O) [] d &&
        setE? θ (opsIn ps (θ x) ++ O) [] d
    | _ => false).map (·.1)
  let Ss := fixpoint (fun Ss => sets Ss ++ setParams) (defs.length + 1) []
  let θ := { θ with sets := (· ∈ Ss), recursive := recs }
  -- the definitions `f == [x \in S |-> e]` that ref keeps unevaluated: of the sets and functions `θ` has without them
  let (S, Rs) := setsOf θ defs
  let O := opsOf defs S
  -- and a `LET f == [x \in S |-> e]` inside a definition, as `letKinds` has it, where nothing else of the module
  -- (a definition, a `LET`, a parameter) is called `f`: a kind is by name
  let isFcn := fun (q : _root_.String × List _root_.String × Expr) => q.2.1.isEmpty && match q.2.2 with
    | .bind .fcn .. => true
    | _ => false
  let θ0 : Kinds := { θ with fcns := fun x => (defs.any fun q => q.1 == x && q.2.1.isEmpty && !core? θ O Rs q.2.2 && fcnLit? θ O Rs q.2.2) ||
      (all.any (fun q => q.1 == x && isFcn q) && all.all fun q => (q.1 != x || isFcn q) && !q.2.1.contains x &&
        defs.all fun q' => q'.1 != x) }
  -- and two functions that apply each other, `f1[n \in Nat] == f2[n]` before `f2[y \in Nat] == IF ...` (`fixPair?`),
  -- each a function where both are (`FixRun`)
  let cand := fixShapes defs
  let θ1 : Kinds := { θ0 with fcns := fun x => θ0.fcns x || cand.any fun (A, B) => A.1 == x || B.1 == x }
  let (S1, Rs1) := setsOf θ1 defs
  let O1 := opsOf defs S1
  let good := cand.filter fun (A, B) => fcnLit? θ1 O1 Rs1 A.2.2 && fcnLit? θ1 O1 Rs1 B.2.2
  { θ0 with fcns := fun x => θ0.fcns x || good.any fun (A, B) => A.1 == x || B.1 == x }

/-- Whether the definitions a module's claims reach have an `ENABLED` or an `A \cdot B` and no recursive function: a
recursive operator may stand beside them, whose meaning `Kinds.shift` moves to the search's depth. `ENABLED` is then of the
fragment (`Core.enabled`, `Kinds.flat`). A recursive function no claim reaches is kept unread (`setsOf`), as a definition
outside the fragment is. -/
def flatOf (defs reached : List (_root_.String × List _root_.String × Expr)) : Bool :=
  (reached.any fun q => (subs q.2.2).any fun | .op "ENABLED" _ | .op "\\cdot" _ => true | _ => false) &&
  reached.all fun q => (subs q.2.2).all fun | .bind .recfcn .. => false | _ => true

/-- Whether they have an `ENABLED` or an `A \cdot B` and the module no recursive operator: `ENABLED` is then of the
fragment (`Core.enabled`, `Kinds.enab`) beside recursive functions, which `EnvRep.raiseFcn` carries to the search's depth. -/
def enabOf (defs reached : List (_root_.String × List _root_.String × Expr)) : Bool :=
  (reached.any fun q => (subs q.2.2).any fun | .op "ENABLED" _ | .op "\\cdot" _ => true | _ => false) &&
  defs.all (fun q => !recsOf defs q.1)

/-- Whether they have an `A \cdot B` and the module a recursive operator: `\cdot` is then of the fragment
(`Core.cdotU`, `Kinds.cdotU`) where its operands read only the definitions `cleanOf` finds. -/
def cdotOf (defs reached : List (_root_.String × List _root_.String × Expr)) : Bool :=
  (reached.any fun q => (subs q.2.2).any fun | .op "\\cdot" _ => true | _ => false) &&
  !defs.all (fun q => !recsOf defs q.1)

/-- The definitions `\cdot`'s operands may read beside a recursive operator: those reading only reserved names, names the
module does not define, and their own parameters (`cleanOk?`), so neither recursive nor reading a definition that is. -/
def cleanOf (defs : List (_root_.String × List _root_.String × Expr)) : List _root_.String :=
  (defs.filter fun q => (namesIn q.2.2).all fun y =>
    decide (y ∈ reserved) || !decide (y ∈ defs.map (·.1)) || decide (y ∈ q.2.1)).map (·.1)

/-- The names the module defines or binds as parameters (`Kinds.bound`). -/
def boundOf (defs : List (_root_.String × List _root_.String × Expr)) : List _root_.String :=
  defs.map (·.1) ++ defs.flatMap (·.2.1)

/-- The kinds of a module's operators: those of a `LET` are of calls in its own definition alone
(`kindsOfGen`, hiding what a `LET` of the definition calling it is called). -/
def kindsOf (defs : List (_root_.String × List _root_.String × Expr)) : Kinds := kindsOfGen true defs

/-- The kinds of the operators an expression's `LET`s define, as a module's definitions have them
(`kindsOf`), but for the recursive operators and the functions kept unevaluated, which no `LET` makes
(a `LET` operator's body does not see the operator itself). -/
def letKinds (e : Expr) : Kinds :=
  -- the expression itself stands as a definition, whose calls are the calls of the operators
  -- a `LET f == [x \in S |-> e]` is a function ref keeps unevaluated where `S` is a set it does not enumerate
  let fcns := fun f => (subs e).any (fun
    | .letIn y [] (.bind .fcn _ _ _) _ => y == f
    | _ => false)
  { kindsOfGen false (((subs e).filterMap fun
      | .letIn y ps d _ => some (y, ps, d)
      | _ => none) ++ [("$main", [], e)]) with recursive := fun _ => false, fcns := fcns }

theorem letKinds_depth (e : Expr) : fuel + 1000 ≤ (letKinds e).depth := by
  show fuel + 1000 ≤ 11000
  decide

universe u in
/-- Where `ref model` finds an assumption of a module TRUE or FALSE, of
such a configuration, and the checkers find the module and the
assumption of the fragment, so does every model of TLAPS's axioms where
the constants are as ref has them, at the moment of no variables' values
(an assumption is of constants only: at every moment). -/
theorem model_assume_holds {m : Module} {cfg : Config}
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)
      (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    {a : Expr} (ha : core? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs a = true)
    {n : _root_.Nat} {b : Bool} (ev : ((tie Oracle.exec w n).ev .empty [] a >>= asBool) = .ok b) :
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      (M.holds (M.sem (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length))
        (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) a (M.moment ι [] [])) ↔ b = true) := by
  intro V M hM ι hι
  have hΓw := (modOk?_sound hok).wf hM hι
  obtain ⟨hv, hwd⟩ := mkWorld_defs hsub hw hord
  exact (fragment_holds hM hι (modOk?_sound hok) hΓw hwd hv (enabledOk_blind rfl (mkWorld_blind hw).1 (mkWorld_blind hw).2)
    (stRep_state (vars := m.vars) fun _ h => by cases h)
    (core?_sound ha) ev)

universe u in
/-- Where `ref trace` says a trace is a behavior, of such a module and
configuration, its states as `ref` checks them: its first state is
initial and each step one the specification allows, in every model of
TLAPS's axioms where the constants are as ref has them. -/
theorem model_trace_behaves {m : Module} {cfg : Config}
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)
      (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true)
    {trace : List State} (htr : ∀ s ∈ trace, (s.plain m.vars && s.canonical && s.apart) = true)
    (h : md.firstWrong trace = .ok none) :
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      ∃ s0, trace.head? = some s0 ∧ (specSys M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md).init s0 ∧
        ∀ i (hi : i + 1 < trace.length), (specSys M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md).step trace[i] trace[i + 1] := by
  obtain ⟨w', n, hc, hv, hu, hwd⟩ := model_world hsub hw hmd hord
  obtain ⟨w₁, w'', hw₁, hc'', hd'', hv'', -, hst, hen, hen₁⟩ := mkModel_ctx hmd
  obtain rfl : w' = w'' := by simpa [tie_w] using congrArg Ctx.w (hc.symm.trans hc'')
  obtain ⟨-, hi, hbA, hhA, hk, hak⟩ := specOk?_sound hspec
  have hb := BoxOk.mk hbA hhA hst ⟨_, _, hen, (modOk?_sound hok).depth, hd''.symm, hv''.symm, rfl, hen₁⟩
  intro V M hM ι hι
  exact trace_behaves (modOk?_sound hok) hc hwd hv hi hb hM hι (hb.enabledOk hM hι (by rw [hv]; exact (modOk?_sound hok).hv)) ((modOk?_sound hok).wf hM hι) htr h

universe u in
/-- Where `ref trace` says state `k` of a trace is the first not of a
behavior, of such a module and configuration, its states as `ref`
checks them, in every model: the trace is empty, or its first state is
not initial (`k = 1`), or it is and each step before state `k` is one
the specification allows and the step to state `k` is not. -/
theorem model_trace_wrong {m : Module} {cfg : Config}
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)
      (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true)
    {trace : List State} (htr : ∀ s ∈ trace, (s.plain m.vars && s.canonical && s.apart) = true)
    {k : _root_.Nat} (h : md.firstWrong trace = .ok (some k)) :
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      trace = [] ∨ ∃ s0 rest, trace = s0 :: rest ∧ (k = 1 → ¬ (specSys M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md).init s0) ∧
        ((h2 : 2 ≤ k) → (specSys M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md).init s0 ∧ ∃ hk : k ≤ trace.length,
          (∀ i (hi : i + 2 < k), (specSys M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md).step trace[i] trace[i + 1]) ∧
          ¬ (specSys M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md).step trace[k - 2] trace[k - 1]) := by
  obtain ⟨w', n, hc, hv, hu, hwd⟩ := model_world hsub hw hmd hord
  obtain ⟨w₁, w'', hw₁, hc'', hd'', hv'', -, hst, hen, hen₁⟩ := mkModel_ctx hmd
  obtain rfl : w' = w'' := by simpa [tie_w] using congrArg Ctx.w (hc.symm.trans hc'')
  obtain ⟨-, hi, hbA, hhA, hk, hak⟩ := specOk?_sound hspec
  have hb := BoxOk.mk hbA hhA hst ⟨_, _, hen, (modOk?_sound hok).depth, hd''.symm, hv''.symm, rfl, hen₁⟩
  intro V M hM ι hι
  exact trace_wrong (modOk?_sound hok) hc hwd hv hi hb hM hι (hb.enabledOk hM hι (by rw [hv]; exact (modOk?_sound hok).hv)) ((modOk?_sound hok).wf hM hι) htr h

universe u in
/-- Where `ref trace` says state `k` of a trace is the first an
invariant `I` of the fragment (`invOk?`) is false of, of such a module
and configuration, its states as `ref` checks them, `I` is false there
and true at each state before, in every model; where it says none, `I`
is true at each. -/
theorem model_trace_invariant {m : Module} {cfg : Config}
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)
      (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true)
    {trace : List State} (htr : ∀ s ∈ trace, (s.plain m.vars && s.canonical && s.apart) = true)
    {e : Expr}
    (hinv : invOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) e = true)
    {r : Option _root_.Nat} (h : md.firstViolation trace e = .ok r) :
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      ∀ i (hi : i < trace.length), (∀ k, r = some k → i + 1 ≤ k) →
        (M.holds (M.sem (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) e (M.moment ι trace[i] trace[i])) ↔ r ≠ some (i + 1)) := by
  obtain ⟨w', n, hc, hv, hu, hwd⟩ := model_world hsub hw hmd hord
  obtain ⟨w₁, w'', hw₁, hc'', hd'', hv'', -, hst, hen, hen₁⟩ := mkModel_ctx hmd
  obtain rfl : w' = w'' := by simpa [tie_w] using congrArg Ctx.w (hc.symm.trans hc'')
  obtain ⟨-, hi, hbA, hhA, hk, hak⟩ := specOk?_sound hspec
  have hb := BoxOk.mk hbA hhA hst ⟨_, _, hen, (modOk?_sound hok).depth, hd''.symm, hv''.symm, rfl, hen₁⟩
  intro V M hM ι hι
  exact first_violation (modOk?_sound hok) hc hwd hv hst hen (modOk?_sound hok).depth hd''.symm hv''.symm rfl hen₁ hM hι (hb.enabledOk hM hι (by rw [hv]; exact (modOk?_sound hok).hv)) ((modOk?_sound hok).wf hM hι)
    htr (invOk?_sound hinv) h

universe u in
/-- Where `ref trace` says a trace is a behavior and its last state
steps back to state `j` (`loop`) or not (`not a lasso`), of such a
module and configuration, its states as `ref` checks them: in every
model of TLAPS's axioms where the constants are as ref has them, the
lasso starts in an initial state, and each of its steps is one the
specification allows exactly where ref says the step back is. -/
theorem model_trace_lasso {m : Module} {cfg : Config}
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)
      (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true)
    {trace : List State} (htr : ∀ s ∈ trace, (s.plain m.vars && s.canonical && s.apart) = true)
    (h : md.firstWrong trace = .ok none) {j : _root_.Nat} (hj : j < trace.length) {b : Bool}
    (hl : md.step (trace[trace.length - 1]'(by omega)) trace[j] = .ok b) :
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      (specSys M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md).init (lasso trace j hj 0) ∧
      ((∀ i, (specSys M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md).step (lasso trace j hj i) (lasso trace j hj (i + 1))) ↔ b = true) := by
  obtain ⟨w', n, hc, hv, hu, hwd⟩ := model_world hsub hw hmd hord
  obtain ⟨w₁, w'', hw₁, hc'', hd'', hv'', -, hst, hen, hen₁⟩ := mkModel_ctx hmd
  obtain rfl : w' = w'' := by simpa [tie_w] using congrArg Ctx.w (hc.symm.trans hc'')
  obtain ⟨-, hi, hbA, hhA, hk, hak⟩ := specOk?_sound hspec
  have hb := BoxOk.mk hbA hhA hst ⟨_, _, hen, (modOk?_sound hok).depth, hd''.symm, hv''.symm, rfl, hen₁⟩
  intro V M hM ι hι
  exact trace_lasso (modOk?_sound hok) hc hwd hv hi hb hM hι (hb.enabledOk hM hι (by rw [hv]; exact (modOk?_sound hok).hv)) ((modOk?_sound hok).wf hM hι) htr h hj hl

universe u in
/-- Where `ref trace` finds whether a formula holds of a trace's lasso
(`fair`, `property`), of such a module and configuration, its states as
`ref` checks them and the formula's atoms of `PropAtom`: in every model
of TLAPS's axioms where the constants are as ref has them, the formula
holds of the lasso exactly where ref says it does. -/
theorem model_trace_sat {m : Module} {cfg : Config}
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)
      (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true)
    {trace : List State} (htr : ∀ s ∈ trace, (s.plain m.vars && s.canonical && s.apart) = true)
    {j : _root_.Nat} (hj : j < trace.length) {f : Formula}
    (hf : f.All fun a => valsOk? Rs a.2 = true ∧ propAtomOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs m.vars (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) a.2 a.1 = true)
    {b : Bool} (h : holdsOnLasso md.atom trace j hj f 0 = .ok b) :
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      (f.Sat (fun a s t pos => M.holds (atomIn M ι (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) a.2 a.1 (M.moment ι s t)) ↔ pos = true)
        (lasso trace j hj) ↔ b = true) := by
  obtain ⟨w', n, hc, hv, hu, hwd⟩ := model_world hsub hw hmd hord
  obtain ⟨w₁, w'', hw₁, hc'', hd'', hv'', -, hst, hen, hen₁⟩ := mkModel_ctx hmd
  obtain rfl : w' = w'' := by simpa [tie_w] using congrArg Ctx.w (hc.symm.trans hc'')
  intro V M hM ι hι
  exact trace_sat (modOk?_sound hok) hc hwd hv hst hen (modOk?_sound hok).depth hd''.symm hv''.symm rfl hen₁ hM hι (enabledOk_oracle hM hι (w₀ := { w₁ with states := none })
      ⟨hd''.symm, hv''.symm, rfl, hen₁.1, hen₁.2⟩ (by rw [hv]; exact (modOk?_sound hok).hv) hst hen (modOk?_sound hok).depth) ((modOk?_sound hok).wf hM hι)
    htr hj (hf.imp fun _ ⟨h1, h2⟩ => ⟨valsOk?_sound h1, valsOk?_apart h1, propAtomOk?_sound h2⟩) h

/-- Whether the next-state action `A` (of `[A]_v`) is of `Core`, evaluated
with no binding: as `ref validate` checks each step against it. -/
def actOk? (θ : Kinds) (O R : List _root_.String) (md : Ref.Model) : Bool :=
  match md.next with
  | some (a, []) => core? θ O R a
  | some _ => false
  | none => true

theorem actOk?_sound {O R : List _root_.String} {md : Ref.Model} (h : actOk? θ O R md = true) :
    ∀ a ρ, md.next = some (a, ρ) → ρ = [] ∧ Core θ O R a := by
  intro a ρ hn
  unfold actOk? at h
  rw [hn] at h
  cases ρ with
  | nil => exact ⟨rfl, core?_sound h⟩
  | cons => cases h

/-- Whether each state of an ITF trace names only variables, each value
whole, canonical and its functions' arguments apart, as `ref` checks a
state's. -/
def eventsOk? (vars : List _root_.String) (trace : List Event) : Bool :=
  trace.all fun e => e.all fun q => decide (q.1 ∈ vars) && (q.2.ground && q.2.canon.code == q.2.code && q.2.apart)

theorem eventsOk?_sound {vars : List _root_.String} {trace : List Event} (h : eventsOk? vars trace = true) :
    ∀ e ∈ trace, ∀ q ∈ e, q.1 ∈ vars ∧ (q.2.ground && q.2.canon.code == q.2.code && q.2.apart) = true := by
  unfold eventsOk? at h
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  intro e he q hq
  obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := h e he q hq
  exact ⟨h1, by simp [h2, h3, h4]⟩

universe u in
/-- Where `ref validate` finds the first `c` states of a trace some
behavior's (`Model.followed`), of such a module and configuration, its
next-state action of the fragment and the trace's values as `ref`
checks them: in every model of TLAPS's axioms where the constants are
as ref has them, for each `k < c` a run of states, the first initial,
each step one the specification allows and one of the next-state action,
each state as the trace's has it by the model's `=`. -/
theorem model_validate_follows {m : Module} {cfg : Config}
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)
      (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true)
    (hact : actOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs md = true)
    {trace : List Event} (hev : eventsOk? m.vars trace = true) {c : _root_.Nat} (h : md.followed trace = .ok c) :
    ∀ k < c, ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      ∃ p : _root_.Nat → State, (∀ i ≤ k, StateOk M ι m.vars (p i)) ∧
        (specSys M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md).init (p 0) ∧
        (∀ i < k, (specSys M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md).step (p i) (p (i + 1)) ∧
          ∃ a, md.next = some (a, []) ∧ M.holds (M.sem (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) a (M.moment ι (p i) (p (i + 1))))) ∧
        ∀ i ≤ k, ∃ e, trace[i]? = some e ∧
          ∀ q ∈ e, ∃ u, (p i).lookup q.1 = some u ∧ M.ofVal ι u = M.ofVal ι q.2 := by
  obtain ⟨w', n, hc, hv, hu, hwd⟩ := model_world hsub hw hmd hord
  obtain ⟨w₁, w'', hw₁, hc'', hd'', hv'', -, hst, hen, hen₁⟩ := mkModel_ctx hmd
  obtain rfl : w' = w'' := by simpa [tie_w] using congrArg Ctx.w (hc.symm.trans hc'')
  obtain ⟨-, hi, hbA, hhA, hk, hak⟩ := specOk?_sound hspec
  have hb := BoxOk.mk hbA hhA hst ⟨_, _, hen, (modOk?_sound hok).depth, hd''.symm, hv''.symm, rfl, hen₁⟩
  obtain ⟨init, out, hin, hiff⟩ := Model.followed_iff h
  intro k hk' V M hM ι hι
  obtain ⟨s, f⟩ := (hiff k).1 hk'
  have hev' : ∀ e ∈ trace, ∀ q ∈ e, (q.2.ground && q.2.canon.code == q.2.code && q.2.apart) = true :=
    fun e he q hq => (eventsOk?_sound hev e he q hq).2
  obtain ⟨p, -, rest⟩ := follows_model (modOk?_sound hok) hc hwd hv hu hi hb (actOk?_sound hact) hev' hin hM hι (hb.enabledOk hM hι (by rw [hv]; exact (modOk?_sound hok).hv))
    ((modOk?_sound hok).wf hM hι) f
  exact ⟨p, rest⟩

universe u in
/-- Where `ref validate` finds the first `c` states of a trace some
behavior's, of such a module and configuration, its next-state action of
the fragment and the trace's states as `ref` checks them: in every model
of TLAPS's axioms where the constants are as ref has them, no run of the
specification, its first state initial, each step one it allows in its
constraints and one of the next-state action, has the trace's first
`k + 1` states, each as the trace's has it by the model's `=`, unless
`k < c`: where ref says `not a behavior c + 1`, none has the trace's
first `c + 1`. -/
theorem model_validate_none {m : Module} {cfg : Config}
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)
      (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true)
    (hact : actOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs md = true)
    {trace : List Event} (hev : eventsOk? m.vars trace = true) {c : _root_.Nat} (h : md.followed trace = .ok c) :
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      ∀ k < trace.length, ∀ x : _root_.Nat → _root_.String → V,
        modelInit M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars md (x 0) →
        (∀ i < k, modelStep M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars md (x i) (x (i + 1)) ∧
          ∃ a, md.next = some (a, []) ∧ M.holds (M.sem (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) a ⟨x i, x (i + 1), false⟩)) →
        (∀ i ≤ k, ∀ e, trace[i]? = some e → ∀ q ∈ e, x i q.1 = M.ofVal ι q.2) → k < c := by
  obtain ⟨w', n, hc, hv, hu, hwd⟩ := model_world hsub hw hmd hord
  obtain ⟨w₁, w'', hw₁, hc'', hd'', hv'', -, hst, hen, hen₁⟩ := mkModel_ctx hmd
  obtain rfl : w' = w'' := by simpa [tie_w] using congrArg Ctx.w (hc.symm.trans hc'')
  obtain ⟨-, hi, hbA, hhA, hk, hak⟩ := specOk?_sound hspec
  have hb := BoxOk.mk hbA hhA hst ⟨_, _, hen, (modOk?_sound hok).depth, hd''.symm, hv''.symm, rfl, hen₁⟩
  intro V M hM ι hι k hkt x hx0 hxs hfit
  exact follows_complete (modOk?_sound hok) hc hwd hv hu hi hb (actOk?_sound hact) hst hen (modOk?_sound hok).depth hd''.symm hv''.symm rfl hen₁
    hk hak (eventsOk?_sound hev) h hM hι (hb.enabledOk hM hι (by rw [hv]; exact (modOk?_sound hok).hv)) ((modOk?_sound hok).wf hM hι) hkt hx0 hxs hfit

universe u in
/-- Each state `ref next` gives after a trace, of such a module and
configuration, its next-state action of the fragment and the trace's
states as `ref` checks them, is, in every model of TLAPS's axioms where
the constants are as ref has them, the last of a run of the
specification, its first state initial, each step one it allows and one
of the next-state action, its states before the last each as the
trace's has it by the model's `=`. -/
theorem model_next_follows {m : Module} {cfg : Config}
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)
      (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true)
    (hact : actOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs md = true)
    {trace : List Event} (hev : eventsOk? m.vars trace = true) {ts : List State} (h : md.reachedNext trace = .ok ts) :
    ∀ t ∈ ts, ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      ∃ p : _root_.Nat → State, p trace.length = t ∧ (∀ i ≤ trace.length, StateOk M ι m.vars (p i)) ∧
        (specSys M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md).init (p 0) ∧
        (∀ i < trace.length, (specSys M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md).step (p i) (p (i + 1)) ∧
          ∃ a, md.next = some (a, []) ∧ M.holds (M.sem (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) a (M.moment ι (p i) (p (i + 1))))) ∧
        ∀ i < trace.length, ∀ e, trace[i]? = some e →
          ∀ q ∈ e, ∃ u, (p i).lookup q.1 = some u ∧ M.ofVal ι u = M.ofVal ι q.2 := by
  obtain ⟨w', n, hc, hv, hu, hwd⟩ := model_world hsub hw hmd hord
  obtain ⟨w₁, w'', hw₁, hc'', hd'', hv'', -, hst, hen, hen₁⟩ := mkModel_ctx hmd
  obtain rfl : w' = w'' := by simpa [tie_w] using congrArg Ctx.w (hc.symm.trans hc'')
  obtain ⟨-, hi, hbA, hhA, -, -⟩ := specOk?_sound hspec
  have hb := BoxOk.mk hbA hhA hst ⟨_, _, hen, (modOk?_sound hok).depth, hd''.symm, hv''.symm, rfl, hen₁⟩
  obtain ⟨init, out, hin, hiff⟩ := Model.reachedNext_iff h
  intro t ht V M hM ι hι
  have hev' : ∀ e ∈ trace ++ [[]], ∀ q ∈ e, (q.2.ground && q.2.canon.code == q.2.code && q.2.apart) = true := by
    intro e he q hq
    rcases List.mem_append.1 he with he | he
    · exact (eventsOk?_sound hev e he q hq).2
    · simp only [List.mem_singleton] at he; subst he; cases hq
  obtain ⟨p, hpk, ok, h0, hst, hfit⟩ := follows_model (modOk?_sound hok) hc hwd hv hu hi hb (actOk?_sound hact) hev'
    hin hM hι (hb.enabledOk hM hι (by rw [hv]; exact (modOk?_sound hok).hv)) ((modOk?_sound hok).wf hM hι) ((hiff t).1 ht)
  refine ⟨p, hpk, ok, h0, hst, fun i hi' e he q hq => ?_⟩
  obtain ⟨e', he', hq'⟩ := hfit i (by omega)
  rw [List.getElem?_append_left hi', he] at he'
  cases he'
  exact hq' q hq

universe u in
/-- Of such a module and configuration, its next-state action of the
fragment and the trace's states as `ref` checks them: in every model of
TLAPS's axioms where the constants are as ref has them, each run of the
specification, its first state initial, each step one it allows in its
constraints and one of the next-state action, its states before the
last each as the trace's has it by the model's `=`, ends at a state
`ref next` gives, by the model's values. -/
theorem model_next_all {m : Module} {cfg : Config}
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)
      (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true)
    (hact : actOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs md = true)
    {trace : List Event} (hev : eventsOk? m.vars trace = true) {ts : List State} (h : md.reachedNext trace = .ok ts) :
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      ∀ x : _root_.Nat → _root_.String → V,
        modelInit M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars md (x 0) →
        (∀ i < trace.length, modelStep M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars md (x i) (x (i + 1)) ∧
          ∃ a, md.next = some (a, []) ∧ M.holds (M.sem (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) a ⟨x i, x (i + 1), false⟩)) →
        (∀ i < trace.length, ∀ e, trace[i]? = some e → ∀ q ∈ e, x i q.1 = M.ofVal ι q.2) →
        ∃ t ∈ ts, x trace.length = fun y => ((t.lookup y).map (M.ofVal ι)).getD M.default := by
  obtain ⟨w', n, hc, hv, hu, hwd⟩ := model_world hsub hw hmd hord
  obtain ⟨w₁, w'', hw₁, hc'', hd'', hv'', -, hst, hen, hen₁⟩ := mkModel_ctx hmd
  obtain rfl : w' = w'' := by simpa [tie_w] using congrArg Ctx.w (hc.symm.trans hc'')
  obtain ⟨-, hi, hbA, hhA, hk, hak⟩ := specOk?_sound hspec
  have hb := BoxOk.mk hbA hhA hst ⟨_, _, hen, (modOk?_sound hok).depth, hd''.symm, hv''.symm, rfl, hen₁⟩
  obtain ⟨init, out, first, hin, hfirst, hiff, hnext⟩ := Model.reachedNext_next h
  intro V M hM ι hι x hx0 hxs hfit
  have hev' : ∀ e ∈ trace ++ [[]], ∀ q ∈ e, q.1 ∈ m.vars ∧
      (q.2.ground && q.2.canon.code == q.2.code && q.2.apart) = true := by
    intro e he q hq
    rcases List.mem_append.1 he with he | he
    · exact eventsOk?_sound hev e he q hq
    · simp only [List.mem_singleton] at he; subst he; cases hq
  have hfit' : ∀ i ≤ trace.length, ∀ e, (trace ++ [[]])[i]? = some e → ∀ q ∈ e, x i q.1 = M.ofVal ι q.2 := by
    intro i hi' e he q hq
    rcases Nat.lt_or_ge i trace.length with hlt | hge
    · rw [List.getElem?_append_left hlt] at he
      exact hfit i hlt e he q hq
    · obtain rfl : i = trace.length := by omega
      rw [List.getElem?_append_right (Nat.le_refl _)] at he
      simp at he; subst he; cases hq
  obtain ⟨t, f, -, hx⟩ := follows_reach (modOk?_sound hok) hc hwd hv hu hi hb (actOk?_sound hact) hst hen (modOk?_sound hok).depth hd''.symm
    hv''.symm rfl hen₁ hk hak hev' hin hfirst hnext hM hι (hb.enabledOk hM hι (by rw [hv]; exact (modOk?_sound hok).hv)) ((modOk?_sound hok).wf hM hι)
    (by simp) hx0 hxs hfit'
  exact ⟨t, (hiff t).2 f, hx⟩

universe u in
/-- The value ref gives an expression read on standard input, of the
fragment with no module, is its meaning in every model of TLAPS's
axioms, at every moment not primed. -/
theorem model_value {θ : Kinds} (hk : fuel + 1000 ≤ θ.depth) {e : Expr} (hc : core? θ [] [] e = true) {v : Val}
    (ev : (world .exec {}).ev .empty [] e = .ok v) :
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      ∀ m : Moment V, m.primed = false → M.Wf ι v ∧ M.sem [] [] e m = M.ofVal ι v := by
  intro V M hM ι hι m hm
  have mo : ModOk θ [] [] [] [] [] := modOk?_sound (by simp [modOk?, spanOk?, hk, cleanOk?])
  have hs : StRep M ι .empty m := by
    unfold St.empty StRep
    exact ⟨fun h => absurd (hm.symm.trans h) Bool.false_ne_true, fun _ _ h => (by simp at h), fun _ _ h => (by cases h)⟩
  have r : Rep M ι v (M.sem [] [] e m) := fragment_rep hM hι mo (fun _ h => by cases h) (w := {})
    (fun _ => rfl) rfl (enabledOk_blind rfl rfl ⟨rfl, rfl⟩) hs (core?_sound hc) ev
  exact ⟨r.2.1, r.2.2⟩

universe u in
/-- Where ref finds two expressions read on standard input, of the
fragment with no module, `same` or not, every model of TLAPS's axioms
has them equal or not. -/
theorem model_same {θ : Kinds} (hk : fuel + 1000 ≤ θ.depth) {e₁ e₂ : Expr} (hc₁ : core? θ [] [] e₁ = true) (hc₂ : core? θ [] [] e₂ = true)
    {a b : Val} (ea : (world .exec {}).ev .empty [] e₁ = .ok a) (eb : (world .exec {}).ev .empty [] e₂ = .ok b)
    {r : Bool} (h : (world .exec {}).eq a b = .ok r) :
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      ∀ m : Moment V, m.primed = false → (r = true ↔ M.sem [] [] e₁ m = M.sem [] [] e₂ m) := by
  intro V M hM ι hι m hm
  have mo : ModOk θ [] [] [] [] [] := modOk?_sound (by simp [modOk?, spanOk?, hk, cleanOk?])
  have hs : StRep M ι .empty m := by
    unfold St.empty StRep
    exact ⟨fun h => absurd (hm.symm.trans h) Bool.false_ne_true, fun _ _ h => (by simp at h), fun _ _ h => (by cases h)⟩
  have ra : Rep M ι a (M.sem [] [] e₁ m) := fragment_rep hM hι mo (fun _ h => by cases h) (w := {})
    (fun _ => rfl) rfl (enabledOk_blind rfl rfl ⟨rfl, rfl⟩) hs (core?_sound hc₁) ea
  have rb : Rep M ι b (M.sem [] [] e₂ m) := fragment_rep hM hι mo (fun _ h => by cases h) (w := {})
    (fun _ => rfl) rfl (enabledOk_blind rfl rfl ⟨rfl, rfl⟩) hs (core?_sound hc₂) eb
  rw [ra.2.2, rb.2.2]
  exact eq_sound hM hι {} _ ra.1 rb.1 ra.2.1 rb.2.1 h

/-- The definitions of `defs` that the names `xs` reach, in order: those named, and those a reached
definition's body names (`namesIn`: through definitions, `LET` operators, operator parameters and their
arguments alike, and through the mangled names of `LOCAL`, `INSTANCE` and recursive operators, which a
body names as they are). -/
def reachedDefs (defs : List (_root_.String × List _root_.String × Expr)) (xs : List _root_.String) :
    List (_root_.String × List _root_.String × Expr) :=
  let reached := fixpoint (fun ys => (ys ++ (defs.filter fun q => ys.contains q.1).flatMap fun q => namesIn q.2.2).eraseDups)
    (defs.length + 2) xs.eraseDups
  defs.filter fun q => reached.contains q.1

/-- The kinds of the operators a module's claims reach (`kindsOf`): its assumptions (each stands as a
definition, so that a call it makes, `F(Nat)`, gives `F`'s parameters their kinds as a named
assumption's body does), and what the
configuration names to check; which operators are recursive is of all its definitions, as `modOk?` checks
every one. One guess for the module: where two claims reach `LET`s of one name that
need different kinds, the first's kinds stand for both. -/
def kindsAt (m : Module) (cfg : Config) (defs : List (_root_.String × List _root_.String × Expr)) : Kinds :=
  let reached := reachedDefs defs (cfg.init.toList ++ cfg.next.toList ++ cfg.spec.toList ++ cfg.invariants ++
      cfg.properties ++ cfg.constraints ++ cfg.actionConstraints ++ m.assumes.flatMap namesIn) ++
      m.assumes.map fun a => ("$assume", [], a)
  { kindsOf reached with
    recursive := recsOf defs, flat := flatOf defs reached, enab := enabOf defs reached
    cdotU := cdotOf defs reached, clean := cleanOf defs, bound := boundOf defs }

/-- The order, sets and opaque definitions the `model_` theorems above
take, where the module (flattened, as `ref model` reads it) and the
configuration are of the fragment. -/
def moduleOf? (m : Module) (cfg : Config) (w : World) :
    Option (List _root_.String × List _root_.String × List _root_.String) :=
  let all := substDefs cfg.allSubsts m.defs ++ m.defs
  let order := topo ((all.foldl (fun acc q => if acc.any (·.1 == q.1) then acc else acc ++ [q]) []).filter
    fun q => !decide (q.1 ∈ cfg.allConsts.map (·.1)))
  let defs := reorder all order
  let θ := kindsAt m cfg defs
  let S := (setsOf θ defs).1
  let Rs := (setsOf θ defs).2
  if cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) &&
    all.all (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) &&
    modOk? θ (constsOf w.defs all.length) defs m.vars S Rs
  then some (order, S, Rs) else none

/-- `moduleOf?`, where what `ref model` checks of the module is of the
fragment too. -/
def fragmentOf? (m : Module) (cfg : Config) (w : World) (md : Ref.Model) :
    Option (List _root_.String × List _root_.String × List _root_.String) :=
  (moduleOf? m cfg w).filter fun (order, S, Rs) =>
    let defs := reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order
    specOk? (kindsAt m cfg defs) (opsOf defs S) Rs defs md

/-- What `moduleOf?` finds meets the premises the `model_` theorems share. -/
theorem moduleOf?_sound {m : Module} {cfg : Config} {w : World} {order S Rs : List _root_.String}
    (h : moduleOf? m cfg w = some (order, S, Rs)) :
    cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true ∧
    (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true ∧
    modOk? (kindsAt m cfg (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order))
      (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)
      (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true := by
  unfold moduleOf? at h
  dsimp only at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨hs, ho⟩, hm⟩ := hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨hs, ho, hm⟩
  · cases h

/-- What `fragmentOf?` finds meets the premises the `model_` theorems
share, as checked with the guess of kinds `θ` it has: any guess, the checkers confirm it. -/
theorem fragmentOf?_sound_gen {θ : Kinds} {m : Module} {cfg : Config} {w : World} {md : Ref.Model}
    {order S Rs : List _root_.String}
    (hθ : kindsAt m cfg (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) = θ)
    (h : fragmentOf? m cfg w md = some (order, S, Rs)) :
    cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true ∧
    (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true ∧
    modOk? θ
      (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)
      (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true ∧
    specOk? θ
      (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true := by
  subst hθ
  unfold fragmentOf? at h
  obtain ⟨h, hp⟩ := Option.filter_eq_some_iff.1 h
  exact ⟨(moduleOf?_sound h).1, (moduleOf?_sound h).2.1, (moduleOf?_sound h).2.2, hp⟩

/-- What `fragmentOf?` finds meets the premises the `model_` theorems
share. -/
theorem fragmentOf?_sound {m : Module} {cfg : Config} {w : World} {md : Ref.Model} {order S Rs : List _root_.String}
    (h : fragmentOf? m cfg w md = some (order, S, Rs)) :
    cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true ∧
    (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true ∧
    modOk? (kindsAt m cfg (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order))
      (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)
      (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true ∧
    specOk? (kindsAt m cfg (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order))
      (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true :=
  fragmentOf?_sound_gen rfl h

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

/-- The operator a configuration gives by rows, `F(1) = 5`, as a
definition: `F(p) == CASE p = 1 -> 5`, with no `OTHER`, so unspecified
elsewhere. -/
def rowDefs (rows : List (_root_.String × List Expr × Expr)) :
    List (_root_.String × List _root_.String × Expr) :=
  (rows.map (·.1)).eraseDups.map fun f =>
    let rs := rows.filter (·.1 == f)
    let ps := (List.range ((rs.head?.map (·.2.1.length)).getD 0)).map (s!"#{·}")
    let guard (args : List Expr) : Expr :=
      (ps.zip args).foldr (fun (p, a) g => Expr.op "/\\" [.op "=" [.name p, a], g]) (.bool true)
    (f, ps, Expr.case (rs.map fun (_, args, e) => (guard args, e)) none)

/-- The names of `ds`' bodies that nothing binds: not a parameter, not
`Nat`, `Int`, `BOOLEAN` nor `STRING`. `mkWorld` reads each as a model value
of its name, a definition's too, as TLC reads a configuration. -/
def rowNames (ds : List (_root_.String × List _root_.String × Expr)) : List _root_.String :=
  (ds.flatMap fun (_, ps, e) => e.names.filter fun n =>
    !ps.contains n && !["Nat", "Int", "BOOLEAN", "STRING"].contains n).eraseDups

/-- The constant that is the model value `n`, as a row reads `n`. -/
def rowConst (n : _root_.String) : _root_.String := s!"$row!{n}"

/-- `ds` with each name `ns` of a body, free there and no parameter, written
as the constant `rowConst` of it. -/
def rowRenamed (ns : List _root_.String) (ds : List (_root_.String × List _root_.String × Expr)) :
    List (_root_.String × List _root_.String × Expr) :=
  ds.map fun (f, ps, e) => (f, ps, e.rename fun z =>
    if ns.contains z && !ps.contains z then some fun | none => .name (rowConst z) | some args => .op z args else none)

/-- `m` and `cfg` with the operators `cfg` gives by rows defined first, as
`F(p) == CASE ...` (`rowDefs`), each model value a row names, `a`, read as
the constant `$row!a` that `cfg` gives it, the model value `a`: the operator
`ref` checks, `mkWorld`'s, and what the theorems are of. The rows of an
operator `cfg` substitutes, `F <- G`, are dropped, as in TLC: `G` replaces them. -/
def rowsAsDefs (m : Module) (cfg : Config) : Module × Config :=
  let ds := (rowDefs cfg.rows).filter fun q => !cfg.allSubsts.any (·.1 == q.1)
  let ns := rowNames ds
  let ds' := rowRenamed ns ds
  let used := ns.filter fun n => ds'.any fun (_, _, e) => e.names.contains (rowConst n)
  ({ m with defs := ds' ++ m.defs },
   { cfg with rows := [], consts := cfg.consts ++ used.map fun n => (rowConst n, .name n) })

/-- `rowsAsDefs` leaves no row to the configuration. -/
theorem rowsAsDefs_rows (m : Module) (cfg : Config) : (rowsAsDefs m cfg).2.rows = [] := rfl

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
    | .record fs | .recordSet fs => fs.map (([], [], ·.2))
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

/-- Of `e`, which `atomOk?` refuses, where it stops, as `coreWhy`: through
the connectives, quantifiers and `ENABLED` it takes, and the definition a
name stands for. -/
partial def atomWhy (θ : Kinds) (defs : List (_root_.String × List _root_.String × Expr))
    (O R : List _root_.String) (e : Expr) : List Expr :=
  let inner : List Expr := match e with
    | .op "ENABLED" [y] => coreWhy θ defs O R y
    | .op "~" [a] => atomWhy θ defs O R a
    | .op o [a, b] =>
      if !atomOk? θ O R a && ["<=>", "/\\", "\\/", "=>", "[A]_", "<<A>>_"].contains o then atomWhy θ defs O R a
      else if ["<=>", "/\\", "\\/", "=>"].contains o then atomWhy θ defs O R b
      else coreWhy θ defs O R e
    | .bind .all _ s body | .bind .ex _ s body =>
      if setE? θ O R s then atomWhy θ defs O R body else coreWhy θ defs O R s
    | .name y => match defs.lookup y with
      | some ([], d) => atomWhy θ (defs.filter (·.1 != y)) O R d
      | _ => []
    | _ => coreWhy θ defs O R e
  inner ++ [e]

/-- The first of `es` TLA⁺ writes, cut short. -/
def shortly (es : List Expr) : _root_.String :=
  match es.findSome? print with
  | some s => if s.length ≤ 60 then s else (s.take 57).toString ++ "..."
  | none => "a part"

/-- Where `moduleOf?` finds `m` and `cfg` not of the fragment, the first
part that is not; else, of what `ref model` checks of them. -/
def fragmentWhy (m : Module) (cfg : Config) (w : World) (md : Option Ref.Model) : _root_.String :=
  let all := substDefs cfg.allSubsts m.defs ++ m.defs
  let consts := cfg.allConsts.map (·.1)
  let order := topo ((all.foldl (fun acc q => if acc.any (·.1 == q.1) then acc else acc ++ [q]) []).filter
    fun q => !decide (q.1 ∈ consts))
  let defs := reorder all order
  let θ := kindsAt m cfg defs
  let S := (setsOf θ defs).1
  let Rs := (setsOf θ defs).2
  let O := opsOf defs S
  match cfg.allSubsts.find? (fun p => decide (p.2 ∈ consts) || !decide (p.2 ∈ m.defs.map (·.1))) with
  | some (x, y) => s!"the substitution {x} <- {y}"
  | none =>
  match all.find? (fun q => !decide (q.1 ∈ order) && !decide (q.1 ∈ consts)) with
  | some q => s!"{q.1}, which applies itself through others"
  | none =>
  match defs.find? (fun q => !defOk? θ defs S Rs q) with
  | some q => s!"the definition {q.1}, of {shortly (coreWhy θ defs (opsIn q.2.1 (θ q.1) ++ O) Rs q.2.2)}"
  | none =>
  match all.find? (fun q => decide (q.1 ∈ reserved)) with
  | some q => s!"the override of {q.1}"
  | none =>
  let Γ := constsOf w.defs all.length
  match Γ.find? (fun p => decide (p.1 ∈ reserved) || decide (p.1 ∈ defs.map (·.1)) || !groundCanon? p.2 || !p.2.apart) with
  | some p => s!"the constant {p.1}"
  | none =>
  match ["BOOLEAN", "Nat", "Int", "STRING"].find? (· ∈ m.vars) with
  | some x => s!"the variable {x}"
  | none =>
  match defs.find? (fun q => decide (q.1 ∈ reserved) || q.2.1.any fun p => decide (p ∈ reserved) || decide (p ∈ Rs)) with
  | some q => s!"the definition {q.1}, a name of which the language has or a parameter of which a recursive function's"
  | none =>
  match (defs.map (·.1)).find? (fun x => (defs.filter (·.1 == x)).length > 1) with
  | some x => s!"{x}, defined twice"
  | none =>
  -- as `spanOk?`: from a definition to one at or after it that it mentions, operators applying each other
  let ok := fun x => θ.recs x && cyclic? (constEnv Γ ++ defsEnv defs) x
  let rec later : List (_root_.String × List _root_.String × Expr) → Option _root_.String
    | [] => none
    | q :: post =>
      let l := q :: post
      match (List.range l.length).find? (fun k => mentions? (l.getD k q).1 q.2.2 &&
          !(((l.take (k + 1)).all fun p => !p.2.1.isEmpty && ok p.1) || (k == 1 && fixPair? θ O Rs (l.getD 0 q) (l.getD 1 q)))) with
      | some 0 => some s!"{q.1}, which mentions itself"
      | some k => some s!"{q.1}, which mentions {(l.getD k q).1} defined after it"
      | none => later post
  match later defs with
  | some why => why
  | none =>
  if !modOk? θ Γ defs m.vars S Rs then "a name the module defines or binds" else
  match md with
  | none => "the module"
  | some md =>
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

/-- The expressions `modelInit` and `modelStep` read of `md`. -/
def modelExprs (md : Ref.Model) : List Expr :=
  md.init.filterMap (fun | .atom (e, _) _ => some e | _ => none) ++ md.box.map (·.1) ++ md.constraints ++
    md.actionConstraints

/-- The expressions `atomIn` reads of an atom `e`: `e`, and of an
`ENABLED` an instance marks, its twin and the names it binds. -/
def atomExprs (e : Expr) : List Expr :=
  e :: match e with
  | .op "ENABLED" [y] => match enabledMarks y with
    | some (xs, t) => t :: xs.map fun p => .name p.2
    | none => []
  | _ => []

/-- The value ref finds of `d`, of the fragment, in the world `w`, the
same in a state and in a state primed. -/
def worldVal? (θ : Kinds) (O Rs : List _root_.String) (w : World) (n : _root_.Nat) (d : Expr) : Option Val :=
  if core? θ O Rs d then
    match (tie Oracle.exec w n).ev .empty [] d, (tie Oracle.exec w n).ev (.mk [] none true) [] d with
    | .ok a, .ok b => match (tie Oracle.exec w n).eq a b with
      | .ok true => some a
      | _ => none
    | _, _ => none
  else none

end Manyanlib.Ref.Spec.Model
