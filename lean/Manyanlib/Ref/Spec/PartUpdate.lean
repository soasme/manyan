import Manyanlib.Ref.Spec.Binders
import Manyanlib.Ref.Spec.PartRep
import Manyanlib.Ref.Spec.FcnLazy

/-!
# `EXCEPT` of a function ref has written out, whose values are sets, by a value that does not name `@`

`[<<{n} \X {2}>> EXCEPT ![1] = {}]`: the old value at the key is a set ref may keep unevaluated, which
`EnvRep.val` (it wants a `Rep`) cannot bind to `@`. A new value that does not name `@` never reads it: `plain`
expressions evaluate, and mean, the same where `@` is bound or not (`plain_ev`, `den_plain`), so no `@` is bound at
all, and the update keeps each other value as it is and puts a set (`SetRep`) at the key (`update_partRep`).
-/
namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref

variable {U : Type _} {M : Model U} {ι : _root_.String → U} {w : World} {K : _root_.Nat}

theorem plain_ops {c : Ctx} {σ ρ o args} (hl : c.lookup ρ o = none) (ho : o ∈ plainOps) :
    c.op σ ρ o args = Ctx.op.strictOp c σ ρ o args := by
  simp only [plainOps, List.mem_cons, List.not_mem_nil, or_false] at ho
  unfold Ctx.op; rw [hl]
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨f, rest⟩⟩⟩⟩ <;> rfl

theorem mapM_congr {f g : Expr → Ref.M Val} : ∀ {args : List Expr}, (∀ a ∈ args, f a = g a) → args.mapM f = args.mapM g
  | [], _ => rfl
  | a :: args, h => by
    rw [List.mapM_cons, List.mapM_cons, h a (.head _), mapM_congr fun b hb => h b (.tail _ hb)]

omit M in
omit M in
/-- The value of a set written out is a set. -/
theorem setlit_ev {w : World} {j : _root_.Nat} {σ : St} {ρ : Env} {es : List Expr} {S : Val}
    (hl : (ρ.lookup "{}" <|> w.defs.lookup "{}") = none)
    (h : ((tie Oracle.exec w j).ev σ ρ (.op "{}" es) >>= (tie Oracle.exec w j).force) = .ok S) : ∃ l, S = .set l := by
  cases j with
  | zero => cases h
  | succ j =>
    obtain ⟨a, ea, ef⟩ := bind_ok h
    rw [ev_succ] at ea
    simp only [Ctx.eval] at ea
    have hl' : (tie Oracle.exec w j).lookup ρ "{}" = none := by rw [lookup_eq]; exact hl
    rw [plain_ops hl' (by simp [plainOps])] at ea
    unfold Ctx.op.strictOp at ea
    have hs : Ctx.strictOps.contains "{}" = true := by decide
    simp only [hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte, predicate] at ea
    have h1 : (["=", "#", "\\in", "\\notin", "\\subseteq", "~", "<=>", "/\\", "\\/", "=>"].contains "{}") = false := by decide
    have h2 : ("{}" == "app") = false := by decide
    simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at ea
    have mapok : ∀ {α β : Type} {X : Ref.M α} {f : α → β} {a}, f <$> X = .ok a → ∃ b, X = .ok b ∧ f b = a := by
      intro α β X f a hx; cases X <;> simp_all [Functor.map, Except.map]
    obtain ⟨b, eb, rfl⟩ := mapok ea
    obtain ⟨vs, e1, eb⟩ := bind_ok eb
    obtain ⟨vs', e2, eb⟩ := bind_ok eb
    unfold Ctx.strict at eb
    simp only [Ctx.mkSet] at eb
    have : ∃ l, b = .set l := by
      split at eb
      · simp [unknown, throw, throwThe, MonadExceptOf.throw] at eb
      · obtain ⟨l, -, eb⟩ := mapok eb
        exact ⟨l, eb.symm⟩
    obtain ⟨l, rfl⟩ := this
    obtain ⟨l', e⟩ : ∃ l', (Val.set l).canon = .set l' := by unfold Val.canon; exact ⟨_, rfl⟩
    rw [e] at ef
    simp only [Ctx.force] at ef
    cases ef
    exact ⟨l', rfl⟩

omit M in
theorem filterAuxM_congr {f g : Val → Ref.M Bool} : ∀ {l : List Val} {acc : List Val},
    (∀ a ∈ l, f a = g a) → List.filterAuxM f l acc = List.filterAuxM g l acc
  | [], _, _ => rfl
  | a :: l, acc, h => by
    simp only [List.filterAuxM]
    rw [h a (.head _)]
    congr 1; funext b
    exact filterAuxM_congr fun x hx => h x (.tail _ hx)

theorem filterM_congr {f g : Val → Ref.M Bool} {l : List Val} (h : ∀ a ∈ l, f a = g a) :
    l.filterM f = l.filterM g := by
  simp only [List.filterM, filterAuxM_congr h]

omit M in
theorem binder_filter_set (c : Ctx) (σ : St) (ρ : Env) (x : _root_.String) (l : List Val) (body : Expr) :
    c.binder σ ρ .filter x (.set l) body =
      (do c.mkSet (← l.filterM fun v => soft "a set whose members TLA⁺ leaves open"
        (c.ev σ ((x, .val v) :: ρ) body >>= asBool))) := rfl

omit M in
theorem plain_ev_gen {w : World} :
    ∀ (n : _root_.Nat) (e : Expr), plain e = true → ∀ σ (ρ₁ ρ₂ : Env),
      (∀ y, y ≠ "@" → ρ₁.lookup y = ρ₂.lookup y) →
      (∀ o ∈ plainOps, (ρ₂.lookup o <|> w.defs.lookup o) = none) →
      (tie Oracle.exec w n).ev σ ρ₁ e = (tie Oracle.exec w n).ev σ ρ₂ e := by
  intro n
  induction n with
  | zero => intro e _ σ ρ₁ ρ₂ _ _; rfl
  | succ j ih =>
    intro e he σ ρ₁ ρ₂ hρ hl
    rw [ev_succ, ev_succ]
    congr 1
    cases e with
    | bool _ => rfl
    | int _ => rfl
    | str _ => rfl
    | name x =>
      have hx : x ≠ "@" := by simpa [plain] using he
      simp only [Ctx.eval, lookup_eq, hρ x hx]
    | op o args =>
      simp only [plain, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_attach, true_implies,
        Subtype.forall] at he
      obtain ⟨ho, ha⟩ := he
      have hn : o ≠ "@" := by rintro rfl; revert ho; decide
      have hl2 : (tie Oracle.exec w j).lookup ρ₂ o = none := by rw [lookup_eq]; exact hl o ho
      have hl1 : (tie Oracle.exec w j).lookup ρ₁ o = none := by rw [lookup_eq, hρ o hn]; exact hl o ho
      simp only [Ctx.eval]
      rw [plain_ops hl1 ho, plain_ops hl2 ho]
      unfold Ctx.op.strictOp
      have : args.mapM (fun a => operand o ((tie Oracle.exec w j).ev σ ρ₁ a)) =
          args.mapM (fun a => operand o ((tie Oracle.exec w j).ev σ ρ₂ a)) :=
        mapM_congr fun a ha' => by rw [ih a (ha a ha') σ ρ₁ ρ₂ hρ hl]
      rw [this]
    | bind b x s body =>
      cases b <;> simp only [plain, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, Bool.false_eq_true] at he
      obtain ⟨⟨⟨⟨hx, hxo⟩, hsl⟩, hs⟩, hb⟩ := he
      obtain ⟨es, rfl⟩ : ∃ es, s = .op "{}" es := by
        cases s <;> try (simp only [isSetLit, Bool.false_eq_true] at hsl; done)
        rename_i o es
        by_cases ho : o = "{}"
        · subst ho; exact ⟨_, rfl⟩
        · exfalso; revert hsl; unfold isSetLit; split <;> simp_all
      have hls : (ρ₂.lookup "{}" <|> w.defs.lookup "{}") = none := hl "{}" (by simp [plainOps])
      simp only [Ctx.eval]
      rw [(tie Oracle.exec w j).unbind_of_ne ρ₁ .filter x body (by simp), (tie Oracle.exec w j).unbind_of_ne ρ₂ .filter x body (by simp)]
      dsimp only
      rw [ih _ hs σ ρ₁ ρ₂ hρ hl]
      rcases hS : (tie Oracle.exec w j).ev σ ρ₂ (.op "{}" es) >>= (tie Oracle.exec w j).force with _ | S
      · rfl
      · obtain ⟨l, rfl⟩ := setlit_ev hls hS
        simp only [bind, Except.bind]
        rw [binder_filter_set, binder_filter_set]
        congr 1
        rw [filterM_congr (g := fun v => soft "a set whose members TLA⁺ leaves open"
          ((tie Oracle.exec w j).ev σ ((x, .val v) :: ρ₂) body >>= asBool)) (fun v _ => by
            rw [ih body hb σ ((x, .val v) :: ρ₁) ((x, .val v) :: ρ₂) (fun y hy => by
                by_cases hyx : y = x
                · subst hyx; simp [List.lookup]
                · simp [List.lookup, hyx, hρ y hy]) (fun o ho => by
                have hox : o ≠ x := fun e => hxo (e ▸ ho)
                have hb' : (o == x) = false := beq_eq_false_iff_ne.2 hox
                simp only [List.lookup, hb']; exact hl o ho)])]
    | lambda _ _ | record _ | recordSet _ | except _ _ | letIn _ _ _ _ | case _ _ => simp [plain] at he

omit M in
/-- Where no name of `plainOps` is defined, a plain expression is what ref gives it with `@` bound or not. -/
theorem plain_ev {w : World} {old : Val} {ρ : Env}
    (hl : ∀ o ∈ plainOps, (ρ.lookup o <|> w.defs.lookup o) = none) :
    ∀ (n : _root_.Nat) (e : Expr), plain e = true → ∀ σ,
      (tie Oracle.exec w n).ev σ (("@", .val old) :: ρ) e = (tie Oracle.exec w n).ev σ ρ e :=
  fun n e he σ => plain_ev_gen n e he σ _ _ (fun y hy => by
    have : (y == "@") = false := beq_eq_false_iff_ne.2 hy
    simp [List.lookup, this]) hl

omit M in
theorem plain_mentions {e : Expr} (he : plain e = true) {x : _root_.String} (hm : Mentions x e) : x ≠ "@" := by
  induction hm with
  | name => simpa [plain] using he
  | @op args =>
    simp only [plain, Bool.and_eq_true, decide_eq_true_eq] at he
    rintro rfl; exact absurd he.1 (by decide)
  | arg ha _ ih =>
    simp only [plain, Bool.and_eq_true, List.all_eq_true, List.mem_attach, true_implies, Subtype.forall] at he
    exact ih (he.2 _ ha)
  | @bindSet b y s body _ ih =>
    cases b <;> simp only [plain, Bool.and_eq_true, Bool.false_eq_true] at he
    exact ih he.1.2
  | @bindBody b y s body _ _ ih =>
    cases b <;> simp only [plain, Bool.and_eq_true, Bool.false_eq_true] at he
    exact ih he.2
  | _ => simp [plain] at he

/-- A plain expression means the same under `@`. -/
theorem den_plain {e : Expr} (he : plain e = true) {u : U} {ρ : Scope U} {m : Moment U} :
    M.den (("@", .exp fun _ => u) :: ρ) e m = M.den ρ e m := by
  refine congrFun (den_agree e (ρ' := ρ) fun x hx => ?_) m
  have : (x == "@") = false := by simpa using plain_mentions he hx
  simp [List.lookup, this]

/-- `[F EXCEPT ![k] = E(@)]` at `k`, in `F`'s domain. -/
theorem fapply_update_at (h : M.Axioms) {F k : U} {E : U → U} (hk : M.holds (M.mem k (M.DOMAIN F))) :
    M.fapply (M.update F [k] E) k = E (M.fapply F k) := by
  show M.fapply (M.Fcn _ _) k = _
  rw [Fcn_apply h hk]; exact cond_pos (holds_eq.2 rfl) _ _

/-- Elsewhere in the domain, `F`'s value. -/
theorem fapply_update_other (h : M.Axioms) {F k x : U} {E : U → U} (hx : M.holds (M.mem x (M.DOMAIN F))) (ne : x ≠ k) :
    M.fapply (M.update F [k] E) x = M.fapply F x := by
  show M.fapply (M.Fcn _ _) x = _
  rw [Fcn_apply h hx]; exact cond_neg (fun e => ne (holds_eq.1 e)) _ _

/-- `[f EXCEPT ![k] = e]` of a function ref has written out, standing for `F`, whose values are sets kept
unevaluated or not, and of an `e` whose value is a set `E u` wherever `@` is bound to a set standing for `u`. -/
theorem update_partRep (h : M.Axioms) (hι : M.Fresh ι) {n : _root_.Nat} {c : Ctx} (hc : c = tie Oracle.exec w n)
    {σ : St} {ρ : Env} {e : Expr} {E : U → U}
    (hE : ∀ old u, SetRep M ι w K old u → ∀ r, part (c.ev σ (("@", .val old) :: ρ) e) = .ok r →
      SetRep M ι w K r (E u))
    {k f r : Val} {F : U} (hk : Ground k ∧ M.Wf ι k) (rf : PartRep M ι w K f F)
    (ev : c.update σ ρ f [k] e = .ok r) : PartRep M ι w K r (M.update F [M.ofVal ι k] E) := by
  obtain ⟨g, rfl, wf, gk, hF, hd, hv⟩ := rf
  rw [Ctx.update] at ev
  change Val.fcn <$> g.mapM (updStep c σ ρ k [] e) = .ok r at ev
  obtain ⟨g', eg', ev⟩ := bind_ok (show (g.mapM (updStep c σ ρ k [] e) >>= fun g' => pure (Val.fcn g')) = .ok r
    from ev)
  cases ev
  obtain ⟨hlen, hst⟩ := mapM_getElem eg'
  obtain ⟨wk, nd⟩ := wf_fcn.1 wf
  have hdom : ∀ i (hi : i < g.length), M.holds (M.mem (M.ofVal ι g[i].1) (M.DOMAIN F)) := fun i hi => by
    rw [hd]; exact (holds_mem_enum h).2 (List.mem_map_of_mem (List.getElem_mem hi))
  -- each pair: its key kept, its value `C`'s where the key is `k`, as it was elsewhere
  have step : ∀ i (hi : i < g.length), (g'[i]'(hlen ▸ hi)).1 = g[i].1 ∧
      SetRep M ι w K (g'[i]'(hlen ▸ hi)).2 (M.fapply (M.update F [M.ofVal ι k] E) (M.ofVal ι g[i].1)) :=
    fun i hi => by
    have hgi := hst i hi
    unfold updStep at hgi
    obtain ⟨b, eb, hgi⟩ := bind_ok hgi
    have hb := eq_sound h hι w n hk.1 (gk _ (List.getElem_mem hi)) hk.2 (wk _ (List.getElem_mem hi)).1 (hc ▸ eb)
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hgi
      rw [← hgi]
      refine ⟨rfl, ?_⟩
      rw [fapply_update_other h (hdom i hi) (fun e' => absurd (hb.2 e'.symm) Bool.false_ne_true)]
      exact hv _ (List.getElem_mem hi)
    · simp only [↓reduceIte] at hgi
      obtain ⟨r', er', hgi⟩ := bind_ok hgi
      simp only [pure, Except.pure, Except.ok.injEq] at hgi
      rw [← hgi]
      refine ⟨rfl, ?_⟩
      have ek : M.ofVal ι k = M.ofVal ι g[i].1 := hb.1 rfl
      rw [← ek, fapply_update_at h (ek ▸ hdom i hi)]
      exact hE _ _ (ek ▸ hv _ (List.getElem_mem hi)) r' er'
  have hkeys : g'.map Prod.fst = g.map Prod.fst :=
    List.ext_getElem (by simp [hlen]) fun i h1 h2 => by simpa using (step i (by simpa using h2)).1
  have hkeys' : (g'.map fun p => M.ofVal ι p.1) = g.map fun p => M.ofVal ι p.1 := by
    rw [show (fun p : Val × Val => M.ofVal ι p.1) = M.ofVal ι ∘ Prod.fst from rfl, ← List.map_map,
      hkeys, List.map_map]
  have mem' : ∀ p ∈ g', ∃ i, ∃ hi : i < g.length, p = g'[i]'(hlen ▸ hi) := fun p hp => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
    exact ⟨i, hlen ▸ hi, rfl⟩
  have nd' : (g'.map fun p => M.ofVal ι p.1).Nodup := hkeys' ▸ nd
  refine ⟨g', rfl, wf_fcn.2 ⟨fun p hp => ?_, nd'⟩, fun p hp => ?_, h.fcnIsAFcn _ _, ?_, fun p hp => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := mem' p hp
    rw [(step i hi).1]
    exact ⟨(wk _ (List.getElem_mem hi)).1, setRep_wf (step i hi).2⟩
  · obtain ⟨i, hi, rfl⟩ := mem' p hp
    rw [(step i hi).1]
    exact gk _ (List.getElem_mem hi)
  · rw [show M.DOMAIN (M.update F [M.ofVal ι k] E) = M.DOMAIN F from DOMAIN_Fcn h _ _, hd, hkeys']
  · obtain ⟨i, hi, rfl⟩ := mem' p hp
    rw [(step i hi).1]
    exact (step i hi).2

end Manyanlib.Ref.Spec.Model
