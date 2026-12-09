import Ref.Spec.Verdict

/-!
# Deciding the fragment

Checkers that decide whether an expression, a module, and what `ref
model` checks of it are of the fragment the proofs cover, each proved to
answer `true` only where they are (`predOnly?_sound`).
-/
namespace Ref.Spec.Model
open Ref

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
  | .lambda _ _ => false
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
    | lambda ps body => rw [predOnly?] at h; cases h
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

mutual
/-- Whether `e` is of the fragment `Core O R`. -/
def core? (O R : List _root_.String) : Expr → Bool
  | .bool _ | .int _ | .str _ => true
  | .name x => !decide (x ∈ reserved) && !decide (x ∈ ["Nat", "Int", "STRING", "$any", "TRUE", "FALSE"]) &&
      !decide (x ∈ O)
  | .op o args =>
    ((decide (o ∈ coreOps) || decide (o ∈ O) || decide ((o, args.length) ∈ preOps)) &&
      args.attach.all fun ⟨a, _⟩ => core? O R a) ||
    match args with
    | [a] => (o == "'" || o == "UNCHANGED") && core? O R a
    | [a, b] => ((o == "\\in" || o == "\\notin" || o == "\\subseteq") && core? O R a && setE? O R b) ||
        (o == "[A]_" && core? O R a && core? O R b) ||
        match a with
        | .name f => o == "app" && decide (f ∈ R) && core? O R b
        | _ => false
    | _ => false
  | .bind b y s body => !decide (y ∈ reserved) && !decide (y ∈ R) &&
    match b with
    | .recfcn =>
      match body with
      | .letIn f ps (.name z) b' => ps.isEmpty && z == "$self" && !decide (f ∈ reserved) && core? O R s &&
          core? (f :: O) (f :: R) b'
      | _ => false
    | .select => core? O R s && core? O R body
    | _ => (if quantB b then setE? O R s else core? O R s) && core? O R body
  | .letIn x ps d body => !decide (x ∈ reserved) &&
    if ps.isEmpty then
      (!decide (x ∈ R) && core? O R d && core? O R body) ||
      (!decide (x ∈ R) && setE? O R d && core? (x :: O) R body) ||
      match d with
      | .bind .recfcn y (.name nat) (.letIn g qs (.name self) i) =>
        nat == "Nat" && g == x && qs.isEmpty && self == "$self" && !decide (y ∈ reserved) && !decide (y ∈ R) &&
          y != x && core? (x :: O) (x :: R) i && core? (x :: O) (x :: R) body &&
          match i with
          | .op ifo [.op eqo [.name y', .int z], a, b] => ifo == "IF" && eqo == "=" && y' == y && z == 0 &&
              predOnly? x y false a && predOnly? x y true b
          | _ => false
      | _ => false
    else ps.all (fun p => !decide (p ∈ reserved) && !decide (p ∈ R)) && core? O R d && core? (x :: O) R body
  | .record fs => fs.attach.all fun ⟨fe, _⟩ => core? O R fe.2
  | .except f us => !decide ("@" ∈ R) && core? O R f &&
      us.attach.all fun ⟨q, _⟩ => (q.1.attach.all fun ⟨k, _⟩ => core? O R k) && core? O R q.2
  | .case arms other => (arms.attach.all fun ⟨a, _⟩ => core? O R a.1 && core? O R a.2) &&
      match other with
      | some o => core? O R o
      | none => true
  | .recordSet _ | .lambda _ _ => false
termination_by e => (sizeOf e, 0)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.left; have := List.sizeOf_lt_of_mem ‹_ ∈ args›; omega)
    | (apply Prod.Lex.left; have := List.sizeOf_lt_of_mem ‹_ ∈ fs›; cases fe; simp at *; omega)
    | (apply Prod.Lex.left; have h1 := List.sizeOf_lt_of_mem ‹_ ∈ us›; have h2 := List.sizeOf_lt_of_mem ‹_ ∈ q.1›;
       cases q; simp at *; omega)
    | (apply Prod.Lex.left; have := List.sizeOf_lt_of_mem ‹_ ∈ us›; cases q; simp at *; omega)
    | (apply Prod.Lex.left; have := List.sizeOf_lt_of_mem ‹_ ∈ arms›; cases a; simp at *; omega)

/-- Whether `e` is a set expression of the fragment, `SetE O R`. -/
def setE? (O R : List _root_.String) : Expr → Bool
  | .name x => core? O R (.name x) ||
      (!decide (x ∈ reserved) && !decide (x ∈ ["Nat", "Int", "STRING", "$any", "TRUE", "FALSE"]) && !decide (x ∈ R)) ||
      x == "Nat" || x == "Int" || x == "STRING"
  | .op o args => core? O R (.op o args) || (o == "\\X" && args.attach.all fun ⟨a, _⟩ => setE? O R a) ||
    match args with
    | [a] => (o == "SUBSET" || o == "Seq") && setE? O R a
    | [a, b] => o == "->" && core? O R a && setE? O R b
    | _ => false
  | .recordSet fs => fs.attach.all fun ⟨fe, _⟩ => setE? O R fe.2
  | e => core? O R e
termination_by e => (sizeOf e, 1)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.right; omega)
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.left; have := List.sizeOf_lt_of_mem ‹_ ∈ args›; omega)
    | (apply Prod.Lex.left; have := List.sizeOf_lt_of_mem ‹_ ∈ fs›; cases fe; simp at *; omega)
end

theorem fragment?_sound_n : ∀ n, (∀ O R (e : Expr), sizeOf e < n → core? O R e = true → Core O R e) ∧
    (∀ O R (e : Expr), sizeOf e < n → setE? O R e = true → SetE O R e)
  | 0 => ⟨fun _ _ _ hn => absurd hn (Nat.not_lt_zero _), fun _ _ _ hn => absurd hn (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨ihc, ihs⟩ := fragment?_sound_n n
    have hc : ∀ O R (e : Expr), sizeOf e < n + 1 → core? O R e = true → Core O R e := by
      intro O R e hn h
      cases e with
      | bool b => exact .bool b
      | int i => exact .int i
      | str t => exact .str t
      | name x =>
        unfold core? at h
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
        exact .name h.1.1 h.1.2 h.2
      | op o args =>
        unfold core? at h
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_attach,
          true_implies, Subtype.forall] at h
        rcases h with ⟨ho, ha⟩ | h
        · have hargs : ∀ a ∈ args, Core O R a := fun a hm =>
            ihc O R a (by have := List.sizeOf_lt_of_mem hm; simp at hn; omega) (ha a hm)
          rcases ho with (ho | ho) | ho
          · exact .op ho hargs
          · exact .call ho hargs
          · exact .pre ho hargs
        · split at h
          · rename_i a
            simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
            obtain ⟨ho | ho, ha⟩ := h <;> subst ho
            · exact .prime (ihc O R a (by simp at hn; omega) ha)
            · exact .unchanged (ihc O R a (by simp at hn; omega) ha)
          · rename_i a b
            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
            rcases h with (⟨⟨ho, ha⟩, hb⟩ | ⟨⟨rfl, ha⟩, hb⟩) | h
            · exact .memSet (by simpa [or_assoc] using ho) (ihc O R a (by simp at hn; omega) ha)
                (ihs O R b (by simp at hn; omega) hb)
            · exact .boxAct (ihc O R a (by simp at hn; omega) ha) (ihc O R b (by simp at hn; omega) hb)
            · split at h
              · rename_i f
                simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
                obtain ⟨⟨rfl, hf⟩, hb⟩ := h
                exact .appSelf hf (ihc O R b (by simp at hn; omega) hb)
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
            exact .recfcn hy hyR hf (ihc O R s hs hcs) (ihc _ _ b' (by simp at hb; omega) hcb)
          · cases h
        · simp only [Bool.and_eq_true] at h
          exact .select hy hyR (ihc O R s hs h.1) (ihc O R body hb h.2)
        · rename_i hb1 hb2
          simp only [Bool.and_eq_true] at h
          obtain ⟨h1, h2⟩ := h
          split at h1
          · rename_i hq
            have hq' : b = .all ∨ b = .ex ∨ b = .choose ∨ b = .map := quantB_eq hq
            exact .quant hq' hy hyR (ihs O R s hs h1) (ihc O R body hb h2)
          · exact .bind (fun e => hb1 e) (fun e => hb2 e) hy hyR (ihc O R s hs h1) (ihc O R body hb h2)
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
                  (predOnly?_sound pb) (ihc _ _ body hb hcb) : Core O R (.letIn g [] (natRec g y a b) body))
              · cases h
            · cases h
        · rename_i hps
          simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
          obtain ⟨⟨hp, h1⟩, h2⟩ := h
          exact .letOp hx (by rintro rfl; exact hps rfl) (fun p hm => (hp p hm).1) (fun p hm => (hp p hm).2)
            (ihc O R d hd h1) (ihc _ R body hb h2)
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
      rcases h with (h | ⟨rfl, ha⟩) | h
      · exact .core (hc O R _ hn h)
      · exact .product fun a hm => ihs O R a (by have := List.sizeOf_lt_of_mem hm; simp at hn; omega) (ha a hm)
      · split at h
        · rename_i a
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
          obtain ⟨ho | ho, ha⟩ := h <;> subst ho
          · exact .subset (ihs O R a (by simp at hn; omega) ha)
          · exact .seq (ihs O R a (by simp at hn; omega) ha)
        · rename_i a b
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨⟨rfl, ha⟩, hb⟩ := h
          exact .funSet (hc O R a (by simp at hn; omega) ha) (ihs O R b (by simp at hn; omega) hb)
        · cases h
    | recordSet fs =>
      unfold setE? at h
      simp only [List.all_eq_true, List.mem_attach, true_implies, Subtype.forall] at h
      exact .recordSet fun fe hm => ihs O R fe.2 (by have := List.sizeOf_lt_of_mem hm; cases fe; simp at *; omega)
        (h fe hm)
    | _ => unfold setE? at h; exact .core (hc O R _ hn h)

theorem core?_sound {O R : List _root_.String} {e : Expr} (h : core? O R e = true) : Core O R e :=
  (fragment?_sound_n _).1 O R e (Nat.lt_succ_self _) h

theorem setE?_sound {O R : List _root_.String} {e : Expr} (h : setE? O R e = true) : SetE O R e :=
  (fragment?_sound_n _).2 O R e (Nat.lt_succ_self _) h

end Ref.Spec.Model
