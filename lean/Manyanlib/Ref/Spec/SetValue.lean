import Manyanlib.Ref.Spec.Decide
import Manyanlib.Ref.Spec.FixRun
import Manyanlib.Ref.Spec.SetVal

/-!
# A finite set written out, where a value is needed

`Correct.lean` covers `\cup`, `\cap`, `\`, `SUBSET`, `[S -> T]`, `\X`, a record set and `{x \in S : P}` of
set expressions (`SetE`) only where a set is asked for: the value's `SetRep` says what `\in` answers of it.
Where the set is a value, the answer `{1, 2} \X {3}`, `SUBSET {1, 2}`, `[{1, 2} -> {3}]`, `[a : {1, 2}, b : {3}]`
or `{x \in SUBSET {1, 2} : x # {}}` is written out, nothing in it kept unevaluated, `SetRep` is `Rep`.

Each operator has its `Rep` lemma on the pattern of `cup_setRep` (`cup_valRep`, `cap_valRep`, `setminus_valRep`,
`subset_valRep`, `funSet_valRep`, `product_valRep`, `recordSet_valRep`): its operands' values stand for sets,
ref's value is written out, and it is a value every model has. `model_setvalue` is the whole expression, of
`SetE`, and `model_partvalue` a tuple, record or function of set expressions (`<<SUBSET {1, 2}>>`).
-/
namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref

variable {U : Type _} {M : Model U}

section
variable {ι : _root_.String → U} {w : World} {K : _root_.Nat} (h : M.Axioms)
include h

/-! ## One lemma per operator -/

/-- `a \cup b` written out. -/
theorem cup_valRep (hι : M.Fresh ι) {k : _root_.Nat} {a b r : Val} {A B : U}
    (ra : SetRep M ι w K a A) (rb : SetRep M ι w K b B) (e : (tie Oracle.exec w k).strict "\\cup" [a, b] = .ok r)
    (g : Ground r) : Rep M ι r (M.union A B) :=
  (cup_setRep h hι ra rb e).rep_of_ground g

/-- `a \cap b` written out. -/
theorem cap_valRep (hι : M.Fresh ι) {k : _root_.Nat} (hk : k ≤ K) {a b r : Val} {A B : U}
    (ra : SetRep M ι w K a A) (rb : SetRep M ι w K b B) (e : (tie Oracle.exec w k).strict "\\cap" [a, b] = .ok r)
    (g : Ground r) : Rep M ι r (M.inter A B) :=
  (cap_setRep h hι hk ra rb e).rep_of_ground g

/-- `a \ b` written out. -/
theorem setminus_valRep (hι : M.Fresh ι) {k : _root_.Nat} (hk : k ≤ K) {a b r : Val} {A B : U}
    (ra : SetRep M ι w K a A) (rb : SetRep M ι w K b B) (e : (tie Oracle.exec w k).strict "\\" [a, b] = .ok r)
    (g : Ground r) : Rep M ι r (M.setminus A B) :=
  (setminus_setRep h hι hk ra rb e).rep_of_ground g

/-- `SUBSET a` written out (ref keeps it unevaluated over a set of more than 16 members). -/
theorem subset_valRep (hι : M.Fresh ι) {k : _root_.Nat} {a r : Val} {A : U}
    (ra : SetRep M ι w K a A) (e : (tie Oracle.exec w k).strict "SUBSET" [a] = .ok r)
    (g : Ground r) : Rep M ι r (M.SUBSET A) :=
  (subset_setRep h hι ra e).rep_of_ground g

/-- `[a -> b]` written out. -/
theorem funSet_valRep (hι : M.Fresh ι) {k : _root_.Nat} {a b r : Val} {A B : U}
    (ra : SetRep M ι w K a A) (rb : SetRep M ι w K b B) (e : (tie Oracle.exec w k).strict "->" [a, b] = .ok r)
    (g : Ground r) : Rep M ι r (M.FuncSet A B) :=
  (funSet_setRep h hι ra rb e).rep_of_ground g

/-- `S1 \X ... \X Sn` written out. -/
theorem product_valRep (hι : M.Fresh ι) {vs : List Val} {Ss : List U}
    (hl : vs.length = Ss.length) (rs : ∀ i (h1 : i < vs.length) (h2 : i < Ss.length), SetRep M ι w K vs[i] Ss[i])
    {r : Val} (e : Ctx.product vs = .ok r) (g : Ground r) : Rep M ι r (M.Product (M.tuple Ss)) :=
  (product_setRep h hι hl rs e).rep_of_ground g

/-- `[f1 : S1, ..., fn : Sn]` written out. -/
theorem recordSet_valRep (hι : M.Fresh ι) {fields : List (_root_.String × Val)} {Ss : List U}
    (hl : fields.length = Ss.length)
    (rs : ∀ i (h1 : i < fields.length) (h2 : i < Ss.length), SetRep M ι w K fields[i].2 Ss[i])
    {r : Val} (e : Ctx.recordSet fields = .ok r) (g : Ground r) :
    Rep M ι r (M.EnumFuncSet (M.tuple (fields.map fun f => M.str f.1)) (M.tuple Ss)) :=
  (recordSet_setRep h hι hl rs e).rep_of_ground g

omit h in
/-- A tuple, record or function of set expressions, `PartE`. -/
theorem partE?_sound' {θ : Kinds} {O R : List _root_.String} {e : Expr} (hp : partE? θ O R e = true) :
    PartE θ O R e :=
  (fragment?_sound_n _).2.2.2 O R e (Nat.lt_succ_self _) hp

end

section
variable {θ : Kinds} {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
  {vars S Rs : List _root_.String}

/-- What ref gives a set expression of the fragment in the module, at a moment its state stands for, stands
for the set every model gives it. -/
theorem fragment_set_rep (h : M.Axioms) {ι : _root_.String → U} (hι : M.Fresh ι)
    (mo : ModOk θ Γ defs vars S Rs) (hw : ∀ p ∈ Γ, M.Wf ι p.2) {w : World}
    (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) (hE : EnabledOk M ι θ w.defs w) {σ : St} {m : Moment U} (hs : StRep M ι σ m)
    {e : Expr} (ce : SetE θ (opsOf defs S) Rs e) {n : _root_.Nat} {v : Val}
    (ev : (tie Oracle.exec w n).ev σ [] e = .ok v) :
    SetRep M ι w n v (M.sem (M.constScope ι Γ) defs e m) := by
  subst hwv
  exact ev_set_sound h hι (w := w) rfl mo.hv hE (N := n) hs ((mo.envNil hw hwd))
    (Nat.le_refl _) ce ev

/-- What ref gives a tuple, record or function of set expressions of the fragment in the module stands for
the function every model gives it, written out or kept unevaluated. -/
theorem fragment_part_rep (h : M.Axioms) {ι : _root_.String → U} (hι : M.Fresh ι)
    (mo : ModOk θ Γ defs vars S Rs) (hw : ∀ p ∈ Γ, M.Wf ι p.2) {w : World}
    (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) (hE : EnabledOk M ι θ w.defs w) {σ : St} {m : Moment U} (hs : StRep M ι σ m)
    {e : Expr} (ce : PartL θ (opsOf defs S) Rs e) {n : _root_.Nat} {v : Val}
    (ev : (tie Oracle.exec w n).ev σ [] e = .ok v) :
    PartValRep M ι w n v (M.sem (M.constScope ι Γ) defs e m) := by
  subst hwv
  exact ev_part_sound h hι (w := w) rfl mo.hv hE (N := n) hs ((mo.envNil hw hwd))
    (Nat.le_refl _) ce ev

end

section
variable {θ : Kinds} {Δ : Env}

/-- `{S1, ..., Sn}` of set expressions, where ref gives a value of it: a set of values standing for the
sets. -/
theorem sets_rep (h : M.Axioms) {ι : _root_.String → U} (hι : M.Fresh ι) {w : World} (hw : w.defs = Δ)
    (hv : ∀ x ∈ ["BOOLEAN", "Nat", "Int", "STRING", "$any"], x ∉ w.vars) (hE : EnabledOk M ι θ Δ w) {n N : _root_.Nat} {O R : List _root_.String}
    {σ : St} {m : Moment U} (hs : StRep M ι σ m) {ρ : Env} {ρ' : Scope U} {bs : List Expr} {va : Val}
    (hr : EnvRep M ι θ Δ w N O R ρ ρ') (hN : n ≤ N) (cbs : ∀ b ∈ bs, SetE θ O R b)
    (ea : (tie Oracle.exec w n).ev σ ρ (.op "{}" bs) = .ok va) :
    ∃ out K, va = .set out ∧ SetsRep M ι w K out (M.den ρ' (.op "{}" bs) m) := by
  obtain rfl | ⟨n', rfl⟩ : n = 0 ∨ ∃ n', n = n' + 1 := by cases n <;> simp
  · simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ea
  change Val.canon <$> (tie Oracle.exec w n').eval σ ρ _ = .ok va at ea
  rcases e1 : (tie Oracle.exec w n').eval σ ρ (.op "{}" bs) with _ | v₀
  · rw [e1] at ea; cases ea
  rw [e1] at ea; cases ea
  have ihB : ∀ e v, SetE θ O R e → (tie Oracle.exec w n').ev σ ρ e = .ok v → SetRep M ι w n' v (M.den ρ' e m) :=
    fun e v ce ee => ev_set_sound h hι hw hv hE hs hr (by omega) ce ee
  obtain ⟨l2, vs, e2, e3⟩ := eval_setOp hw hr (show "{}" ∈ setOps by decide) e1
    fun d hd vd ed => (ihB d vd (cbs d hd) ed).force _
  obtain ⟨hl, hv'⟩ := mapM_getElem e2
  rw [den_setOp (show "{}" ∈ setOps by decide) l2]
  have e3' : (tie Oracle.exec w n').mkSet vs = .ok v₀ := by rw [← e3]; unfold Ctx.strict; rfl
  have hmem : ∀ Y, M.holds (M.mem Y (M.op "{}" (bs.map (M.den ρ' · m)))) ↔ Y ∈ bs.map (M.den ρ' · m) :=
    fun Y => holds_mem_enum h
  obtain ⟨out, rfl, rs⟩ := mkSet_setsRep h hι (X := M.op "{}" (bs.map (M.den ρ' · m)))
    (fun v hvs => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hvs
      exact ⟨_, (hmem _).2 (List.mem_map_of_mem (List.getElem_mem (by omega))),
        ihB _ _ (cbs _ (List.getElem_mem (by omega))) (hv' i (by omega))⟩)
    (fun Y hY => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 ((hmem Y).1 hY)
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
      exact ⟨_, List.getElem_mem (by omega), ihB _ _ (cbs _ (List.getElem_mem _)) (hv' i hi)⟩) e3'
  obtain ⟨out', e', rs'⟩ := setsRep_canon h rs
  exact ⟨out', n', e', rs'⟩

end

universe u in
/-- Where ref gives a set expression read on standard input, of the fragment with no module, a value
written out (nothing kept unevaluated in it), that value is its meaning in every model of TLAPS's axioms,
at every moment not primed. -/
theorem model_setvalue {θ : Kinds} (hk : fuel + 1000 ≤ θ.depth) {e : Expr} (hc : setE? θ [] [] e = true) {v : Val}
    (ev : (world .exec {}).ev .empty [] e = .ok v) (gv : groundCanon? v = true) :
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      ∀ m : Moment V, m.primed = false → M.Wf ι v ∧ M.sem [] [] e m = M.ofVal ι v := by
  intro V M hM ι hι m hm
  have mo : ModOk θ [] [] [] [] [] := modOk?_sound (by simp [modOk?, spanOk?, hk])
  have hs : StRep M ι .empty m := by
    unfold St.empty StRep
    exact ⟨fun h => absurd (hm.symm.trans h) Bool.false_ne_true, fun _ _ h => (by simp at h), fun _ _ h => (by cases h)⟩
  have r : SetRep M ι {} _ v (M.sem [] [] e m) := fragment_set_rep hM hι mo (fun _ h => by cases h) (w := {})
    (fun _ => rfl) rfl (enabledOk_blind rfl rfl ⟨rfl, rfl⟩) hs (setE?_sound hc) ev
  have r' := r.rep_of_ground (groundCanon?_sound gv)
  exact ⟨r'.2.1, r'.2.2⟩

universe u in
/-- Where ref gives a tuple, record or function of set expressions read on standard input, of the fragment
with no module, a value written out (nothing kept unevaluated in it), that value is its meaning in every
model of TLAPS's axioms, at every moment not primed. -/
theorem model_partvalue {θ : Kinds} (hk : fuel + 1000 ≤ θ.depth) {e : Expr} (hc : partE? θ [] [] e = true) {v : Val}
    (ev : (world .exec {}).ev .empty [] e = .ok v) (gv : groundCanon? v = true) :
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      ∀ m : Moment V, m.primed = false → M.Wf ι v ∧ M.sem [] [] e m = M.ofVal ι v := by
  intro V M hM ι hι m hm
  have mo : ModOk θ [] [] [] [] [] := modOk?_sound (by simp [modOk?, spanOk?, hk])
  have hs : StRep M ι .empty m := by
    unfold St.empty StRep
    exact ⟨fun h => absurd (hm.symm.trans h) Bool.false_ne_true, fun _ _ h => (by simp at h), fun _ _ h => (by cases h)⟩
  have r : PartValRep M ι {} _ v (M.sem [] [] e m) := fragment_part_rep hM hι mo (fun _ h => by cases h) (w := {})
    (fun _ => rfl) rfl (enabledOk_blind rfl rfl ⟨rfl, rfl⟩) hs (.part (partE?_sound' hc)) ev
  have r' := r.rep hM (groundCanon?_sound gv)
  exact ⟨r'.2.1, r'.2.2⟩


/-- `{S1, ..., Sn}` of set expressions. -/
theorem setsE?_sound {θ : Kinds} {O R : List _root_.String} {e : Expr} (hp : setsE? θ O R e = true) :
    ∃ bs, e = .op "{}" bs ∧ ∀ b ∈ bs, SetE θ O R b := by
  cases e with
  | op o bs =>
    by_cases ho : o = "{}"
    · subst ho
      simp only [setsE?, List.all_eq_true, List.mem_attach, true_implies, Subtype.forall] at hp
      exact ⟨bs, rfl, fun b hb => setE?_sound (hp b hb)⟩
    · simp [setsE?, ho] at hp
  | _ => simp [setsE?] at hp

universe u in
/-- Where ref gives `{S1, ..., Sn}` of set expressions read on standard input, a set of sets written out
(nothing kept unevaluated in it), that value is its meaning in every model of TLAPS's axioms, at every
moment not primed. -/
theorem model_setsvalue {θ : Kinds} (hk : fuel + 1000 ≤ θ.depth) {e : Expr} (hc : setsE? θ [] [] e = true) {v : Val}
    (ev : (world .exec {}).ev .empty [] e = .ok v) (gv : groundCanon? v = true) :
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      ∀ m : Moment V, m.primed = false → M.Wf ι v ∧ M.sem [] [] e m = M.ofVal ι v := by
  intro V M hM ι hι m hm
  obtain ⟨bs, rfl, cbs⟩ := setsE?_sound hc
  have mo : ModOk θ [] [] [] [] [] := modOk?_sound (by simp [modOk?, spanOk?, hk])
  have hs : StRep M ι .empty m := by
    unfold St.empty StRep
    exact ⟨fun h => absurd (hm.symm.trans h) Bool.false_ne_true, fun _ _ h => (by simp at h), fun _ _ h => (by cases h)⟩
  obtain ⟨out, K, rfl, rs⟩ := sets_rep hM hι (w := {}) (Δ := []) (N := _) rfl mo.hv (enabledOk_blind rfl rfl ⟨rfl, rfl⟩) hs
    (.nil ((mo.defsRep (fun _ h => by cases h)).congr fun x => rfl)) (Nat.le_refl _) cbs ev
  have r' := rs.rep_of_ground hM (groundCanon?_sound gv)
  exact ⟨r'.2.1, r'.2.2⟩

/-- Whether `e` is read as the set `n`, one of `Nat`, `Int` and `STRING`, which ref keeps unevaluated. `Ps` are the names
bound to `n` and `Xs` the operators that give back the set they are applied to. `e` is `n`, a name of `Ps`, `DOMAIN` of a
function over such a set, a call of an operator of `Xs` on such a set, or `LET x(p) == d IN b` where `d` reads `p` as
each of the three sets and `b` reads `x` as an operator of `Xs`. -/
def lazily? (n : _root_.String) (Xs Ps : List _root_.String) : Expr → Bool
  | .name g => g == n || decide (g ∈ Ps)
  | .op "DOMAIN" [.bind .fcn _ s _] => lazily? n Xs Ps s
  | .op o [a] => decide (o ∈ Xs) && lazily? n Xs Ps a
  | .letIn x [p] d b =>
    !decide (x ∈ reserved) && !decide (x ∈ Ps) && !decide (p ∈ reserved) && !decide (p ∈ Xs) &&
      ["Nat", "Int", "STRING"].all (fun n' => lazily? n' Xs [p] d) && lazily? n (x :: Xs) Ps b
  | _ => false
termination_by e => sizeOf e
decreasing_by all_goals simp_wf <;> omega

theorem builtin_reserved {n : _root_.String} (hn : n ∈ ["Nat", "Int", "STRING"]) : n ∈ reserved := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl <;> simp [reserved]

theorem denArgs_lazily {n : _root_.String} {Xs Ps : List _root_.String} {a : Expr} (ha : lazily? n Xs Ps a = true)
    {ρ : Scope U} (l1 : ρ.lookup n = none) (l3 : ∀ p ∈ Ps, ρ.lookup p = some (.exp (M.free n)))
    (hd : M.den ρ a = M.free n) : M.denArgs ρ [a] = [.exp (M.free n)] := by
  cases a with
  | name g =>
    simp only [lazily?, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at ha
    rcases ha with rfl | hq
    · simp only [denArgs, l1, hd]
    · simp only [denArgs, l3 _ hq, hd]
  | op o args => simp only [denArgs, hd]
  | letIn y qs b c => simp only [denArgs, hd]
  | _ => simp [lazily?] at ha

/-- What `lazily?` reads as `n` means `n`, where the scope binds neither `n` nor `DOMAIN`, binds each of `Ps` to `n`, and
each of `Xs` to an operator that gives any of the three sets it is applied to. -/
theorem den_lazily (hM : M.Axioms) (n : _root_.String) (hn : n ∈ ["Nat", "Int", "STRING"]) (Xs Ps : List _root_.String)
    (e : Expr) (h : lazily? n Xs Ps e = true) (ρ : Scope U) (l1 : ∀ n' ∈ ["Nat", "Int", "STRING"], ρ.lookup n' = none) (l2 : ρ.lookup "DOMAIN" = none)
    (l3 : ∀ p ∈ Ps, ρ.lookup p = some (.exp (M.free n)))
    (l4 : ∀ o ∈ Xs, ∃ f, ρ.lookup o = some (.op f) ∧ ∀ n' ∈ ["Nat", "Int", "STRING"], f [.exp (M.free n')] = M.free n') :
    M.den ρ e = M.free n := by
  induction n, Xs, Ps, e using lazily?.induct generalizing ρ with
  | case1 n Xs Ps g =>
    rw [lazily?] at h
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rw [den]
    rcases h with rfl | hp
    · rw [l1 _ hn]
    · rw [l3 _ hp]
  | case2 n Xs Ps y s b ih =>
    rw [lazily?] at h
    funext m
    rw [den_coreOp (show "DOMAIN" ∈ coreOps by decide) l2, List.map_cons, List.map_nil, den]
    exact (DOMAIN_Fcn hM _ _).trans (congrFun (ih hn h ρ l1 l2 l3 l4) m)
  | case3 n Xs Ps o a hne ih =>
    rw [lazily?.eq_3 _ _ _ _ _ hne] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨ho, ha⟩ := h
    obtain ⟨f, hf, hfn⟩ := l4 o ho
    rw [den, hf]
    simp only
    rw [denArgs_lazily ha (l1 n hn) l3 (ih hn ha ρ l1 l2 l3 l4)]
    exact hfn n hn
  | case4 n Xs Ps x p d b ih1 ih2 =>
    rw [lazily?] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨⟨hx, hxP⟩, hp⟩, hpX⟩, hd⟩, hb⟩ := h
    have hpn : ∀ n' ∈ ["Nat", "Int", "STRING"], p ≠ n' := fun n' hn' e => hp (e ▸ builtin_reserved hn')
    have hpD : p ≠ "DOMAIN" := fun e => hp (e ▸ reserved_of_core (by decide))
    have hxD : x ≠ "DOMAIN" := fun e => hx (e ▸ reserved_of_core (by decide))
    let F : List (Arg U) → Exp U := fun as => M.den (M.bindParams [p] as ++ ρ) d
    have hF : ∀ n' ∈ ["Nat", "Int", "STRING"], F [.exp (M.free n')] = M.free n' := fun n' hn' => by
      show M.den (M.bindParams [p] [.exp (M.free n')] ++ ρ) d = M.free n'
      have hb' : M.bindParams [p] [.exp (M.free n')] = [(p, .exp (M.free n'))] := by simp [bindParams]
      rw [hb']
      refine ih1 n' hn' (hd n' hn') ((p, .exp (M.free n')) :: ρ) ?_ ?_ ?_ ?_
      · intro n'' hn''; rw [lookup_cons_ne (Ne.symm (hpn n'' hn'')) _ _]; exact l1 n'' hn''
      · rw [lookup_cons_ne (Ne.symm hpD) _ _, l2]
      · intro q hq; simp at hq; subst hq; simp [List.lookup]
      · intro o ho
        obtain ⟨f, hf, hfn⟩ := l4 o ho
        exact ⟨f, by rw [lookup_cons_ne (fun e => hpX (by rw [← e]; exact ho)) _ _]; exact hf, hfn⟩
    rw [den]
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    refine ih2 hn hb ((x, .op F) :: ρ) ?_ ?_ ?_ ?_
    · intro n'' hn''; rw [lookup_cons_ne (fun e => hx (by rw [← e]; exact builtin_reserved hn'')) _ _]; exact l1 n'' hn''
    · rw [lookup_cons_ne (Ne.symm hxD) _ _, l2]
    · intro q hq; rw [lookup_cons_ne (fun e => hxP (by rw [← e]; exact hq)) _ _, l3 q hq]
    · intro o ho
      by_cases e : o = x
      · subst e; exact ⟨F, by simp [List.lookup], hF⟩
      · obtain ⟨f, hf, hfn⟩ := l4 o (by simpa [e] using ho)
        exact ⟨f, by rw [lookup_cons_ne e _ _]; exact hf, hfn⟩
  | case5 n Xs Ps e h1 h2 h3 h4 =>
    unfold lazily? at h
    split at h <;> first | (exfalso; simp_all; done) | skip
    exact (h4 _ _ _ _ rfl).elim

universe u in
/-- A set expression that `lazily?` reads as `n`, one of `Nat`, `Int` and `STRING`, which ref keeps unevaluated so
that no value written out says what it is, means `n` in every model of TLAPS's axioms, at every moment not primed
(`DOMAIN [x \in Nat |-> e]` whatever `e` is, `LET Id(S) == S IN Id(Nat)`). -/
theorem model_lazily_same {θ : Kinds} (hk : fuel + 1000 ≤ θ.depth) {n : _root_.String} (hn : n ∈ ["Nat", "Int", "STRING"])
    {e : Expr} (he : lazily? n [] [] e = true) :
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      ∀ m : Moment V, M.sem [] [] e m = M.sem [] [] (.name n) m := by
  intro V M hM ι hι m
  have mo : ModOk θ [] [] [] [] [] := modOk?_sound (by simp [modOk?, spanOk?, hk])
  have hr : EnvRep M ι θ ([] : Env) ({} : World) 0 (opsOf [] []) [] []
      (M.scopeRec (M.constScope ι [] ++ M.preludeScope) []) :=
    .nil ((mo.defsRep (fun _ h => by cases h)).congr fun x => rfl)
  have l1 : ∀ n' ∈ ["Nat", "Int", "STRING"], (M.scopeRec (M.constScope ι [] ++ M.preludeScope) []).lookup n' = none :=
    fun n' hn' => (hr.lookup_op (builtin_reserved hn') (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hn'; rcases hn' with rfl | rfl | rfl <;> decide)
      (by rintro rfl; simp at hn')).2
  have l2 := (hr.lookup_core (show "DOMAIN" ∈ coreOps by decide)).2
  show M.den (M.scopeRec (M.constScope ι [] ++ M.preludeScope) []) e m =
    M.den (M.scopeRec (M.constScope ι [] ++ M.preludeScope) []) (.name n) m
  rw [den_lazily hM n hn [] [] e he _ l1 l2 (fun _ h => by cases h) (fun _ h => by cases h), den, l1 n hn]

universe u in
/-- `DOMAIN [x \in S |-> e]` means what `S` does, whatever `e` is, in every model of TLAPS's axioms, at every
moment not primed: where ref keeps `S` unevaluated (`Nat`, `Int`, `STRING`), so is `DOMAIN` of the function, and
no value written out says so. -/
theorem model_domain_same {θ : Kinds} (hk : fuel + 1000 ≤ θ.depth) {x : _root_.String} {s b : Expr} (hx : x ∉ reserved) :
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      ∀ m : Moment V, M.sem [] [] (.op "DOMAIN" [.bind .fcn x s b]) m = M.sem [] [] s m := by
  intro V M hM ι hι m
  have mo : ModOk θ [] [] [] [] [] := modOk?_sound (by simp [modOk?, spanOk?, hk])
  have hr : EnvRep M ι θ ([] : Env) ({} : World) 0 (opsOf [] []) [] []
      (M.scopeRec (M.constScope ι [] ++ M.preludeScope) []) :=
    .nil ((mo.defsRep (fun _ h => by cases h)).congr fun x => rfl)
  have ⟨l1, l2⟩ := hr.lookup_core (show "DOMAIN" ∈ coreOps by decide)
  show M.den (M.scopeRec (M.constScope ι [] ++ M.preludeScope) []) (.op "DOMAIN" [.bind .fcn x s b]) m =
    M.den (M.scopeRec (M.constScope ι [] ++ M.preludeScope) []) s m
  rw [den_coreOp (show "DOMAIN" ∈ coreOps by decide) l2]
  simp only [List.map_cons, List.map_nil]
  rw [den]
  exact DOMAIN_Fcn hM _ _

end Manyanlib.Ref.Spec.Model
