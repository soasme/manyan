import Manyanlib.Ref.Spec.MonoAssume

/-!
# Assumptions that a recursive set leaves out

`R(n) == {x \in Nat : x = n \/ (n < 5 /\ x \in R(n + 1))}` has a fixed
point in every model (`Mono.exists`), and `Den.knotFn` takes one that
need not be the least, so `7 \notin R(0)` is not true of what `R` gives
by being a fixed point alone. It holds of every fixed point `G` when
`G` lies inside a finite expansion's upper bound: `Q0(y, ps) == y \in S`
and each level `y \in S /\ p` with `Q` read for `R` (`Pos.fold`,
`chain_foldU`), and the assumption of a negated atom `t \notin R(a)` is
found TRUE of that bound (`mono_assume_neg`).
-/
namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref
universe u
variable {U : Type u}

/-- `e` uses the operator `x` only where `t \notin x(args)` of `t` and
arguments that do not use it, under `/\` and `\/`. -/
inductive Neg (x : _root_.String) : Expr → Prop
  | free {e} : ¬ Mentions x e → Neg x e
  | and {a b} : Neg x a → Neg x b → Neg x (.op "/\\" [a, b])
  | or {a b} : Neg x a → Neg x b → Neg x (.op "\\/" [a, b])
  | notin {t args} : ¬ Mentions x t → (∀ a ∈ args, ¬ Mentions x a) → Neg x (.op "\\notin" [t, .op x args])

theorem neg?_sound {x : _root_.String} : ∀ {e : Expr}, neg? x e = true → Neg x e
  | .op o [a, b], h => by
    unfold neg? at h
    by_cases hm : (!mentions? x (.op o [a, b])) = true
    · exact .free (not_mentions_of hm)
    · simp only [hm, Bool.false_or] at h
      by_cases hc : (o == "/\\" || o == "\\/") = true
      · simp only [hc, ↓reduceIte, Bool.and_eq_true] at h
        rcases Bool.or_eq_true_iff.1 hc with hc | hc
        · obtain rfl := beq_iff_eq.1 hc
          exact .and (neg?_sound h.1) (neg?_sound h.2)
        · obtain rfl := beq_iff_eq.1 hc
          exact .or (neg?_sound h.1) (neg?_sound h.2)
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hi : (o == "\\notin") = true
        · simp only [hi, ↓reduceIte] at h
          obtain rfl := beq_iff_eq.1 hi
          match b, h with
          | .op x' args, h =>
            simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
            obtain ⟨⟨rfl, h1⟩, h2⟩ := h
            exact .notin (not_mentions_of h1) fun c hc => not_mentions_of (h2 c hc)
          | .bool _, h | .int _, h | .str _, h | .name _, h | .bind .., h | .lambda .., h | .record _, h
          | .recordSet _, h | .except .., h | .letIn .., h | .case .., h => simp at h
        · simp [hi] at h
  | .op o [], h | .op o [_], h | .op o (_ :: _ :: _ :: _), h => .free (not_mentions_of (by simpa [neg?] using h))
  | .bool _, h | .int _, h | .str _, h | .name _, h | .lambda .., h | .record _, h | .recordSet _, h
  | .except .., h | .letIn .., h | .case .., h | .bind .., h => .free (not_mentions_of (by simpa [neg?] using h))
termination_by e => sizeOf e
decreasing_by all_goals (simp_wf; omega)

/-- `t \notin x(args)` as `~(\E z \in {t} : Q(z, args))`. -/
def repNAtom (x Q z o : _root_.String) (a b : Expr) : Expr :=
  match b with
  | .op x' args => if x' == x then .op "~" [.bind .ex z (.op "{}" [a]) (.op Q (.name z :: args))] else .op o [a, b]
  | _ => .op o [a, b]

/-- `e` where each `t \notin x(args)` of its negative positions is read as
`~(\E z \in {t} : Q(z, args))`. -/
def repN (x Q z : _root_.String) : Expr → Expr
  | .op o [a, b] =>
    if o == "/\\" || o == "\\/" then .op o [repN x Q z a, repN x Q z b]
    else if o == "\\notin" then repNAtom x Q z o a b
    else .op o [a, b]
  | e => e
termination_by e => sizeOf e
decreasing_by all_goals (simp_wf; omega)

theorem repN_free {x Q z : _root_.String} : ∀ {e : Expr}, ¬ Mentions x e → repN x Q z e = e
  | .op o [a, b], h => by
    have ha : ¬ Mentions x a := fun m => h (.arg (by simp) m)
    have hb : ¬ Mentions x b := fun m => h (.arg (by simp) m)
    unfold repN
    by_cases hc : (o == "/\\" || o == "\\/") = true
    · simp only [hc, ↓reduceIte]; rw [repN_free ha, repN_free hb]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      by_cases hi : (o == "\\notin") = true
      · simp only [hi, ↓reduceIte]
        unfold repNAtom
        match b, hb with
        | .op x' args, hb =>
          have : (x' == x) = false := by
            rw [beq_eq_false_iff_ne]; rintro rfl; exact hb .op
          simp only [this]; simp
        | .bool _, _ | .int _, _ | .str _, _ | .name _, _ | .bind .., _ | .lambda .., _ | .record _, _
        | .recordSet _, _ | .except .., _ | .letIn .., _ | .case .., _ => rfl
      · simp only [hi]; simp
  | .op o [], _ => by simp [repN]
  | .op o [_], _ => by simp [repN]
  | .op o (_ :: _ :: _ :: _), _ => by simp [repN]
  | .bool _, _ | .int _, _ | .str _, _ | .name _, _ | .lambda .., _ | .record _, _ | .recordSet _, _
  | .except .., _ | .letIn .., _ | .case .., _ | .bind .., _ => by simp [repN]
termination_by e => sizeOf e
decreasing_by all_goals (simp_wf; omega)

theorem repN_and {x Q z : _root_.String} (a b : Expr) :
    repN x Q z (.op "/\\" [a, b]) = .op "/\\" [repN x Q z a, repN x Q z b] := by
  rw [repN]; simp

theorem repN_or {x Q z : _root_.String} (a b : Expr) :
    repN x Q z (.op "\\/" [a, b]) = .op "\\/" [repN x Q z a, repN x Q z b] := by
  rw [repN]; simp

variable (M : Model U)

/-- `σ'` gives `Q` at least what `σ` gives `x`: a member `u` of `x`'s set is
one of `Q`'s set (where `Q` takes `u` first); and is `σ` elsewhere. -/
structure RelU (x Q : _root_.String) (σ σ' : Scope U) : Prop where
  hx : ∃ G FQ : List (Arg U) → Exp U, σ.lookup x = some (.op G) ∧ σ'.lookup Q = some (.op FQ) ∧
    ∀ as m u, M.holds (M.mem u (G as m)) → M.holds (FQ (.exp (fun _ => u) :: as) m)
  ag : ∀ w, w ≠ Q → σ.lookup w = σ'.lookup w

variable {M}

theorem RelU.cons {x Q y : _root_.String} {σ σ' : Scope U} (r : RelU M x Q σ σ') (hyx : y ≠ x)
    (hyQ : y ≠ Q) (w : Meaning U) : RelU M x Q ((y, w) :: σ) ((y, w) :: σ') := by
  obtain ⟨⟨G, FQ, h1, h2, h3⟩, h4⟩ := r
  refine ⟨⟨G, FQ, ?_, ?_, h3⟩, fun z hz => ?_⟩
  · simp only [List.lookup, beq_false_of_ne (Ne.symm hyx)]; exact h1
  · simp only [List.lookup, beq_false_of_ne (Ne.symm hyQ)]; exact h2
  · simp only [List.lookup]; split
    · rfl
    · exact h4 z hz

/-- What `t \in x(args)` says in `σ` it says of `Q` in `σ'`, for `Q` above `x`. -/
theorem RelU.atom (h : M.Axioms) {x Q z : _root_.String} (hzQ : z ≠ Q) {σ σ' : Scope U} (r : RelU M x Q σ σ')
    (c : Clean σ) (c' : Clean σ') {t : Expr} {args : List Expr} (hqt : ¬ Mentions Q t)
    (hqa : ∀ a ∈ args, ¬ Mentions Q a) (hza : ∀ a ∈ args, ¬ Mentions z a) (m : Moment U)
    (hd : M.holds (M.den σ (.op "\\in" [t, .op x args]) m)) :
    M.holds (M.den σ' (.bind .ex z (.op "{}" [t]) (.op Q (.name z :: args))) m) := by
  obtain ⟨⟨G, FQ, h1, h2, h3⟩, h4⟩ := r
  rw [mf_den_conn (c _ (by simp [posOps])) _ _ (by decide)] at hd
  have l1 : M.den σ (.op x args) = G (M.denArgs σ args) := by rw [den, h1]
  change M.holds (M.mem (M.den σ t m) (M.den σ (.op x args) m)) at hd
  rw [l1] at hd
  have et : M.den σ t = M.den σ' t := den_agree _ fun w hw => h4 w (fun e => hqt (e ▸ hw))
  have ea : M.denArgs σ args = M.denArgs σ' args := mf_denArgs_agree (M := M) (x := Q) h4 hqa
  have e2 : M.den σ' (.bind .ex z (.op "{}" [t]) (.op Q (.name z :: args))) m =
      M.bEx (M.den σ' (.op "{}" [t]) m) (fun u => M.den ((z, Meaning.exp fun _ => u) :: σ') (.op Q (.name z :: args)) m) := by
    rw [den]
    all_goals first | rfl | simp
  rw [e2]
  refine holds_bEx.2 ⟨M.den σ t m, ?_, ?_⟩
  · rw [mf_den_conn1 (c' _ (by simp [posOps])) _ (by decide)]
    change M.holds (M.mem _ (M.enum [M.den σ' t m]))
    rw [holds_mem_enum h, ← et]; simp
  · have hl : ((z, Meaning.exp fun _ => M.den σ t m) :: σ').lookup Q = some (.op FQ) := by
      simp only [List.lookup, beq_false_of_ne hzQ.symm]; exact h2
    have e3 : M.den ((z, Meaning.exp fun _ => M.den σ t m) :: σ') (.op Q (.name z :: args)) m =
        FQ (.exp (fun _ => M.den σ t m) :: M.denArgs σ' args) m := by
      rw [den, hl]; simp only [denArgs]
      have : ((z, Meaning.exp fun _ => M.den σ t m) :: σ').lookup z = some (.exp fun _ => M.den σ t m) := by
        simp [List.lookup]
      rw [den, this]; simp only
      rw [mf_denArgs_agree (M := M) (x := z) (ρ := (z, Meaning.exp fun _ => M.den σ t m) :: σ') (ρ' := σ')
        (fun y hy => by simp only [List.lookup, beq_false_of_ne hy]) hza]
    rw [e3, ← ea]
    exact h3 _ _ _ hd

theorem Pos.fold (h : M.Axioms) {x Q z : _root_.String} (hx : x ∉ posOps) (hzQ : z ≠ Q) (hzx : z ≠ x)
    {e : Expr} (pe : Pos x [Q, z] e) :
    ∀ {σ σ' : Scope U}, RelU M x Q σ σ' → Clean σ → Clean σ' → ¬ Mentions Q e → ¬ Mentions z e →
      ∀ m, M.holds (M.den σ e m) → M.holds (M.den σ' (rep x Q z e) m) := by
  induction pe with
  | free hm =>
    intro σ σ' r _ _ hq _ m hd
    rw [rep_free hm, ← den_agree _ (fun w hw => r.ag w (fun e => hq (e ▸ hw)))]; exact hd
  | @and a b pa pb ia ib =>
    intro σ σ' r c c' hq hz m hd
    have hqa : ¬ Mentions Q a := fun m => hq (.arg (by simp) m)
    have hqb : ¬ Mentions Q b := fun m => hq (.arg (by simp) m)
    have hza : ¬ Mentions z a := fun m => hz (.arg (by simp) m)
    have hzb : ¬ Mentions z b := fun m => hz (.arg (by simp) m)
    rw [mf_den_conn (c _ (by simp [posOps])) _ _ (by decide)] at hd
    rw [rep_and, mf_den_conn (c' _ (by simp [posOps])) _ _ (by decide)]
    exact holds_conj.2 ⟨ia r c c' hqa hza m (holds_conj.1 hd).1, ib r c c' hqb hzb m (holds_conj.1 hd).2⟩
  | @or a b pa pb ia ib =>
    intro σ σ' r c c' hq hz m hd
    have hqa : ¬ Mentions Q a := fun m => hq (.arg (by simp) m)
    have hqb : ¬ Mentions Q b := fun m => hq (.arg (by simp) m)
    have hza : ¬ Mentions z a := fun m => hz (.arg (by simp) m)
    have hzb : ¬ Mentions z b := fun m => hz (.arg (by simp) m)
    rw [mf_den_conn (c _ (by simp [posOps])) _ _ (by decide)] at hd
    rw [rep_or, mf_den_conn (c' _ (by simp [posOps])) _ _ (by decide)]
    rcases holds_disj.1 hd with hd | hd
    · exact holds_disj.2 (.inl (ia r c c' hqa hza m hd))
    · exact holds_disj.2 (.inr (ib r c c' hqb hzb m hd))
  | @ex y s b hy hyav hyx hs pb ib =>
    intro σ σ' r c c' hq hz m hd
    have hyQ : y ≠ Q := fun e => hyav (e ▸ by simp)
    have hqs : ¬ Mentions Q s := fun m => hq (.bindSet m)
    have hqb : ¬ Mentions Q b := fun m => hq (.bindBody (Ne.symm hyQ) m)
    have hzs : ¬ Mentions z s := fun m => hz (.bindSet m)
    have hzy : y ≠ z := fun e => hyav (e ▸ by simp)
    have hzb : ¬ Mentions z b := fun m => hz (.bindBody (Ne.symm hzy) m)
    have e1 : rep x Q z (.bind .ex y s b) = .bind .ex y s (rep x Q z b) := by
      simp [rep, beq_false_of_ne hyx]
    have es : M.den σ s = M.den σ' s := den_agree _ fun w hw => r.ag w (fun e => hqs (e ▸ hw))
    rw [e1]
    by_cases h0 : s = .name "$any"
    · subst h0
      have e2 : ∀ ρ'' : Scope U, M.den ρ'' (.bind .ex y (.name "$any") (rep x Q z b)) m =
          M.Ex (fun u => M.den ((y, Meaning.exp fun _ => u) :: ρ'') (rep x Q z b) m) := fun ρ'' => by rw [den]; rfl
      have e3 : ∀ ρ'' : Scope U, M.den ρ'' (.bind .ex y (.name "$any") b) m =
          M.Ex (fun u => M.den ((y, Meaning.exp fun _ => u) :: ρ'') b m) := fun ρ'' => by rw [den]; rfl
      rw [e3] at hd; rw [e2]
      obtain ⟨u, hu⟩ := holds_Ex.1 hd
      exact holds_Ex.2 ⟨u, ib (r.cons hyx hyQ _) (c.cons hy _) (c'.cons hy _) hqb hzb m hu⟩
    · have e2 : ∀ ρ'' : Scope U, M.den ρ'' (.bind .ex y s (rep x Q z b)) m =
          M.bEx (M.den ρ'' s m) (fun u => M.den ((y, Meaning.exp fun _ => u) :: ρ'') (rep x Q z b) m) := fun ρ'' => by
        rw [den]
        · rfl
        · exact h0
      have e3 : ∀ ρ'' : Scope U, M.den ρ'' (.bind .ex y s b) m =
          M.bEx (M.den ρ'' s m) (fun u => M.den ((y, Meaning.exp fun _ => u) :: ρ'') b m) := fun ρ'' => by
        rw [den]
        · rfl
        · exact h0
      rw [e3, es] at hd; rw [e2]
      obtain ⟨u, hu1, hu2⟩ := holds_bEx.1 hd
      exact holds_bEx.2 ⟨u, hu1, ib (r.cons hyx hyQ _) (c.cons hy _) (c'.cons hy _) hqb hzb m hu2⟩
  | @mem t args ht ha =>
    intro σ σ' r c c' hq hz m hd
    have hqt : ¬ Mentions Q t := fun m => hq (.arg (by simp) m)
    have hqa : ∀ a ∈ args, ¬ Mentions Q a := fun a hm mm => hq (Mentions.arg (a := .op x args) (by simp) (Mentions.arg hm mm))
    have hza : ∀ a ∈ args, ¬ Mentions z a := fun a hm mm => hz (Mentions.arg (a := .op x args) (by simp) (Mentions.arg hm mm))
    have e1 : rep x Q z (.op "\\in" [t, .op x args]) = .bind .ex z (.op "{}" [t]) (.op Q (.name z :: args)) := by
      simp [rep, repAtom]
    rw [e1]
    exact r.atom h hzQ c c' hqt hqa hza m hd

theorem Neg.fold (h : M.Axioms) {x Q z : _root_.String} (hzQ : z ≠ Q) {e : Expr} (ne : Neg x e) :
    ∀ {σ σ' : Scope U}, RelU M x Q σ σ' → Clean σ → Clean σ' → ¬ Mentions Q e → ¬ Mentions z e →
      ∀ m, M.holds (M.den σ' (repN x Q z e) m) → M.holds (M.den σ e m) := by
  induction ne with
  | free hm =>
    intro σ σ' r _ _ hq _ m hd
    rw [repN_free hm] at hd
    rw [den_agree _ (fun w hw => r.ag w (fun e => hq (e ▸ hw)))]; exact hd
  | @and a b pa pb ia ib =>
    intro σ σ' r c c' hq hz m hd
    have hqa : ¬ Mentions Q a := fun m => hq (.arg (by simp) m)
    have hqb : ¬ Mentions Q b := fun m => hq (.arg (by simp) m)
    have hza : ¬ Mentions z a := fun m => hz (.arg (by simp) m)
    have hzb : ¬ Mentions z b := fun m => hz (.arg (by simp) m)
    rw [repN_and, mf_den_conn (c' _ (by simp [posOps])) _ _ (by decide)] at hd
    rw [mf_den_conn (c _ (by simp [posOps])) _ _ (by decide)]
    exact holds_conj.2 ⟨ia r c c' hqa hza m (holds_conj.1 hd).1, ib r c c' hqb hzb m (holds_conj.1 hd).2⟩
  | @or a b pa pb ia ib =>
    intro σ σ' r c c' hq hz m hd
    have hqa : ¬ Mentions Q a := fun m => hq (.arg (by simp) m)
    have hqb : ¬ Mentions Q b := fun m => hq (.arg (by simp) m)
    have hza : ¬ Mentions z a := fun m => hz (.arg (by simp) m)
    have hzb : ¬ Mentions z b := fun m => hz (.arg (by simp) m)
    rw [repN_or, mf_den_conn (c' _ (by simp [posOps])) _ _ (by decide)] at hd
    rw [mf_den_conn (c _ (by simp [posOps])) _ _ (by decide)]
    rcases holds_disj.1 hd with hd | hd
    · exact holds_disj.2 (.inl (ia r c c' hqa hza m hd))
    · exact holds_disj.2 (.inr (ib r c c' hqb hzb m hd))
  | @notin t args ht ha =>
    intro σ σ' r c c' hq hz m hd
    have hqt : ¬ Mentions Q t := fun m => hq (.arg (by simp) m)
    have hqa : ∀ a ∈ args, ¬ Mentions Q a := fun a hm mm => hq (Mentions.arg (a := .op x args) (by simp) (Mentions.arg hm mm))
    have hza : ∀ a ∈ args, ¬ Mentions z a := fun a hm mm => hz (Mentions.arg (a := .op x args) (by simp) (Mentions.arg hm mm))
    have e1 : repN x Q z (.op "\\notin" [t, .op x args]) =
        .op "~" [.bind .ex z (.op "{}" [t]) (.op Q (.name z :: args))] := by simp [repN, repNAtom]
    rw [e1, mf_den_conn1 (c' _ (by simp [posOps])) _ (by decide)] at hd
    rw [mf_den_conn (c _ (by simp [posOps])) _ _ (by decide)]
    change M.holds (M.not _) at hd
    rw [holds_not] at hd
    change M.holds (M.not _)
    rw [holds_not]
    intro hm
    refine hd (r.atom h hzQ c c' hqt hqa hza m ?_)
    rw [mf_den_conn (c _ (by simp [posOps])) _ _ (by decide)]
    exact hm

/-- `a` expanding `x` `n + 1` times, `Q` first the set `y \in S` it is a part of, then each
level's set one expansion of the last: an upper bound of the fixed point. -/
def chainU (x Q z y : _root_.String) (ps : List _root_.String) (S p a : Expr) : _root_.Nat → Expr
  | 0 => repN x Q z a
  | n + 1 => .letIn Q (y :: ps) (qBody x Q z y S p) (chainU x Q z y ps S p a n)

def unfoldN (x Q z y : _root_.String) (ps : List _root_.String) (S p a : Expr) (n : _root_.Nat) : Expr :=
  .letIn Q (y :: ps) (.op "\\in" [.name y, S]) (chainU x Q z y ps S p a n)

/-- A member `v` of the fixed point `G` at `as` is in `S`. -/
theorem fold_mem_S (h : M.Axioms) {x Q z y : _root_.String} {ps S p} (u : Unf x Q z y ps S p) {Δ β : Scope U}
    (hc : Clean Δ) (hcβ : Clean β) (hβ : ∀ w, w ≠ Q → β.lookup w = Δ.lookup w) {G : List (Arg U) → Exp U}
    (hfix : ∀ as m, G as m = M.den (M.bindParams ps as ++ Δ) (.bind .filter y S p) m)
    (as : List (Arg U)) (m : Moment U) (v : U) (hv : M.holds (M.mem v (G as m))) :
    M.holds (M.den ((y, Meaning.exp fun _ => v) :: (M.bindParams ps as ++ β)) (.op "\\in" [.name y, S]) m) := by
  have c1 : Clean ((y, Meaning.exp fun _ => v) :: (M.bindParams ps as ++ β)) :=
    (mf_clean_params u.hps hcβ as).cons u.hy _
  rw [mf_den_conn (c1 _ (by simp [posOps])) _ _ (by decide)]
  have hy : M.den ((y, Meaning.exp fun _ => v) :: (M.bindParams ps as ++ β)) (.name y) m = v := by
    rw [den]; simp [List.lookup]
  have hS : M.den ((y, Meaning.exp fun _ => v) :: (M.bindParams ps as ++ β)) S m =
      M.den (M.bindParams ps as ++ Δ) S m :=
    congrFun (den_agree S fun w hw => mf_cons_params (y := y) (fun e => u.hSy (e ▸ hw))
      (hβ w (fun e => u.hSQ (e ▸ hw))) (c := fun _ => v)) m
  rw [hfix as m, mf_den_filter, holds_mem_subsetOf h] at hv
  change M.holds (M.mem (M.den _ (.name y) m) (M.den _ S m))
  rw [hy, hS]; exact hv.1

theorem chain_foldU (h : M.Axioms) {x Q z y : _root_.String} {ps S p} (u : Unf x Q z y ps S p) {Δ : Scope U}
    (hc : Clean Δ) {G : List (Arg U) → Exp U} (hG : Δ.lookup x = some (.op G))
    (hfix : ∀ as m, G as m = M.den (M.bindParams ps as ++ Δ) (.bind .filter y S p) m)
    {a : Expr} (na : Neg x a) (haQ : ¬ Mentions Q a) (haz : ¬ Mentions z a) :
    ∀ (n : _root_.Nat) (β : Scope U), Clean β → (∀ w, w ≠ Q → β.lookup w = Δ.lookup w) →
      (∃ FQ : List (Arg U) → Exp U, β.lookup Q = some (.op FQ) ∧
        ∀ as m v, M.holds (M.mem v (G as m)) → M.holds (FQ (.exp (fun _ => v) :: as) m)) →
      ∀ m, M.holds (M.den β (chainU x Q z y ps S p a n) m) → M.holds (M.den Δ a m) := by
  intro n
  induction n with
  | zero =>
    intro β hcβ hβ ⟨FQ, hFQ, hP⟩ m hd
    exact Neg.fold h u.hzQ na ⟨⟨G, FQ, hG, hFQ, hP⟩, fun w hw => (hβ w hw).symm⟩ hc hcβ haQ haz m hd
  | succ n ih =>
    intro β hcβ hβ ⟨FQ, hFQ, hP⟩ m hd
    have e1 : M.den β (.letIn Q (y :: ps) (qBody x Q z y S p) (chainU x Q z y ps S p a n)) =
        M.den ((Q, Meaning.op fun as => M.den (M.bindParams (y :: ps) as ++ β) (qBody x Q z y S p)) :: β)
          (chainU x Q z y ps S p a n) := by
      rw [den]; simp
    rw [chainU, e1] at hd
    refine ih _ (hcβ.cons u.hQ _) (fun w hw => ?_)
      ⟨fun as => M.den (M.bindParams (y :: ps) as ++ β) (qBody x Q z y S p), by simp [List.lookup], ?_⟩ m hd
    · simp only [List.lookup, beq_false_of_ne hw]; exact hβ w hw
    · intro as m' v hv
      simp only
      rw [mf_params_cons, List.cons_append]
      have c1 : Clean ((y, Meaning.exp fun _ => v) :: (M.bindParams ps as ++ β)) :=
        (mf_clean_params u.hps hcβ as).cons u.hy _
      have c0 : Clean ((y, Meaning.exp fun _ => v) :: (M.bindParams ps as ++ Δ)) :=
        (mf_clean_params u.hps hc as).cons u.hy _
      have hv' := hv
      rw [hfix as m', mf_den_filter, holds_mem_subsetOf h] at hv'
      rw [qBody, mf_den_conn (c1 _ (by simp [posOps])) _ _ (by decide)]
      refine holds_conj.2 ⟨fold_mem_S h u hc hcβ hβ hfix as m' v hv, ?_⟩
      refine Pos.fold h u.hx u.hzQ u.hzx u.hp ?_ c0 c1 u.hpQ u.hpz m' hv'.2
      refine ⟨⟨G, FQ, ?_, ?_, hP⟩, fun w hw => ?_⟩
      · simp only [List.lookup, beq_false_of_ne (Ne.symm u.hyx)]
        rw [mf_append_none (mf_params_none u.hxp)]; exact hG
      · simp only [List.lookup, beq_false_of_ne (Ne.symm u.hQy)]
        rw [mf_append_none (mf_params_none u.hQps)]; exact hFQ
      · simp only [List.lookup]
        cases hb : (w == y)
        · simp only []
          rcases hk : (M.bindParams ps as).lookup w with _ | v'
          · rw [mf_append_none hk, mf_append_none hk]; exact (hβ w hw).symm
          · rw [mf_append_some hk, mf_append_some hk]
        · rfl

theorem unfoldN_sound (h : M.Axioms) {x Q z y : _root_.String} {ps S p} (u : Unf x Q z y ps S p) {Δ : Scope U}
    (hc : Clean Δ) {G : List (Arg U) → Exp U} (hG : Δ.lookup x = some (.op G))
    (hfix : ∀ as m, G as m = M.den (M.bindParams ps as ++ Δ) (.bind .filter y S p) m)
    {a : Expr} (na : Neg x a) (haQ : ¬ Mentions Q a) (haz : ¬ Mentions z a) (n : _root_.Nat) (m : Moment U)
    (hd : M.holds (M.den Δ (unfoldN x Q z y ps S p a n) m)) : M.holds (M.den Δ a m) := by
  have e1 : M.den Δ (unfoldN x Q z y ps S p a n) =
      M.den ((Q, Meaning.op fun as => M.den (M.bindParams (y :: ps) as ++ Δ) (.op "\\in" [.name y, S])) :: Δ)
        (chainU x Q z y ps S p a n) := by
    unfold unfoldN; rw [den]; simp
  rw [e1] at hd
  refine chain_foldU h u hc hG hfix na haQ haz n _ (hc.cons u.hQ _) (fun w hw => ?_)
    ⟨fun as => M.den (M.bindParams (y :: ps) as ++ Δ) (.op "\\in" [.name y, S]), by simp [List.lookup], fun as m' v hv => ?_⟩ m hd
  · simp only [List.lookup, beq_false_of_ne hw]
  · simp only
    rw [mf_params_cons, List.cons_append]
    exact fold_mem_S h u hc hc (fun w _ => rfl) hfix as m' v hv

/-- Where `ref` finds the expansion of an assumption TRUE of the upper bound, the assumption
holds in every model: `a` of `x` used only negated (`Neg`), `x(ps) == {y \in S : p}` a definition of the
module of `Mono`'s kind. -/
theorem mono_assume_neg (h : M.Axioms) {κ : Scope U} {defs : List (_root_.String × List _root_.String × Expr)}
    (hl : ∀ pre q post, defs = pre ++ q :: post → (∀ y ∈ post.map (·.1), ¬ Mentions y q.2.2) ∧
      (q.2.1 = [] → ¬ Mentions q.1 q.2.2))
    (hn : (defs.map (·.1)).Nodup) (hnames : ∀ q ∈ defs, q.1 ∉ posOps) (hκ : Clean κ)
    {x Q z y : _root_.String} {ps S p} (hq : (x, ps, Expr.bind .filter y S p) ∈ defs) (u : Unf x Q z y ps S p)
    (hps : ps ≠ []) {a : Expr} (na : Neg x a) (haQ : ¬ Mentions Q a) (haz : ¬ Mentions z a) (n : _root_.Nat)
    (m : Moment U) (hd : M.holds (M.den (M.scopeRec κ defs) (unfoldN x Q z y ps S p a n) m)) :
    M.holds (M.den (M.scopeRec κ defs) a m) := by
  obtain ⟨G, hG, hc, hfix⟩ := scopeRec_fix h hl hn hnames hκ hq u.mono hps
  exact unfoldN_sound h u hc hG hfix na haQ haz n m hd

/-- Whether `q` is a definition `x(ps) == {y \in S : p}` the assumption `a`
uses, and of the kind `Unf` asks for, `a` using it only negated. -/
def unfCandN? (a : Expr) : _root_.String × List _root_.String × Expr → Bool
  | (x, ps, .bind .filter y S p) =>
    !ps.isEmpty && mentions? x a && unf? x (x ++ "!1") (x ++ "!2") y ps S p &&
      neg? x a && !mentions? (x ++ "!1") a && !mentions? (x ++ "!2") a
  | _ => false

/-- Where `ref model` finds an assumption's upper expansion TRUE, `x` a recursive
set `x(ps) == {y \in S : p}` that only grows (`Unf`) and the assumption
using it only negated, of such a module and configuration, the
assumption holds in every model of TLAPS's axioms where the constants are
as `ref` has them: whichever fixed point `x` is there, it lies in the expansion
(`chain_foldU`). -/
theorem model_assume_holds_unfoldN {m : Module} {cfg : Config} (h3 : cfg.rows = [])
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)
      (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hlat : laterOk? (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) = true)
    {x y : _root_.String} {ps : List _root_.String} {S' p a : Expr}
    (hmem : (x, ps, Expr.bind .filter y S' p) ∈ reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order)
    (hc : unfCandN? a (x, ps, Expr.bind .filter y S' p) = true) {k : _root_.Nat}
    (ha : core? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs
      (unfoldN x (x ++ "!1") (x ++ "!2") y ps S' p a k) = true)
    {n : _root_.Nat}
    (ev : ((tie Oracle.exec w n).ev .empty [] (unfoldN x (x ++ "!1") (x ++ "!2") y ps S' p a k) >>= asBool) = .ok true) :
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      M.holds (M.sem (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length))
        (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) a (M.moment ι [] [])) := by
  intro V M hM ι hι
  simp only [unfCandN?, Bool.and_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨⟨⟨hps, -⟩, hu⟩, hna⟩, hQa⟩, hza⟩ := hc
  have H := model_assume_holds h3 hsub hw hord hok ha ev V M hM ι hι
  have hd := H.2 rfl
  have mo := modOk?_sound hok
  have hl := laterOk?_sound hlat
  refine mono_assume_neg hM hl mo.hn (fun q hq ho => (mo.hr q hq).1 (posOps_reserved _ ho)) ?_ hmem (unf?_sound hu)
    (by simpa using hps) (neg?_sound hna) (not_mentions_of (by simp [hQa])) (not_mentions_of (by simp [hza])) k _ hd
  intro o ho
  have : (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)).lookup o = none :=
    mf_lookup_none fun hm => by
      simp only [constScope, List.map_map] at hm
      obtain ⟨p', hp', e⟩ := List.mem_map.1 hm
      have e' : p'.1 = o := e
      exact (mo.hΓ p' hp').1 (e' ▸ posOps_reserved o ho)
  rw [mf_append_none this]
  exact M.preludeScope_none (posOps_not_prelude o ho)

end Manyanlib.Ref.Spec.Model
