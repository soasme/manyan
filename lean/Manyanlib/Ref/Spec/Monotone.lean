import Manyanlib.Ref.Spec.Module

/-!
# Recursive set operators that only grow

`R(n) == {y \in S : p}`, where `S` does not use `R` and `p` uses it only
positively (`Pos`: under `/\`, `\/` and `\E`, and as `t \in R(a)`), has a
fixed point in every model of TLAPS's axioms, though no finite expansion
fixes it (`R(n) == {x \in Nat : x = n \/ x \in R(n + 1)}`): the least
one, by separation and intersection (`Mono.exists`), a device of the
proof, not a new meaning. `Den.knotFn` takes a fixed point where there is
one, so `R` means one in every model (`Mono.knotFn_fixed`), and what
`p` holds of with `R` taken as nothing (`Pos.unfold`), a finite
expansion's leaves, holds of every fixed point (`Pos.mono`).
-/
namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref
universe u
variable {U : Type u}

/-- The connectives `Pos` reads. -/
def posOps : List _root_.String := ["/\\", "\\/", "\\in", "{}"]

/-- `e` uses the operator `x` only positively: not at all, or under `/\`
and `\/`, `\E` over a set that does not use it, and as `t \in x(a, ...)`
of `t` and arguments that do not. -/
inductive Pos (x : _root_.String) (av : List _root_.String) : Expr → Prop
  | free {e} : ¬ Mentions x e → Pos x av e
  | and {a b} : Pos x av a → Pos x av b → Pos x av (.op "/\\" [a, b])
  | or {a b} : Pos x av a → Pos x av b → Pos x av (.op "\\/" [a, b])
  | ex {y s b} : y ∉ posOps → y ∉ av → y ≠ x → ¬ Mentions x s → Pos x av b → Pos x av (.bind .ex y s b)
  | mem {t args} : ¬ Mentions x t → (∀ a ∈ args, ¬ Mentions x a) → Pos x av (.op "\\in" [t, .op x args])

/-- A scope that gives none of the connectives `Pos` reads another meaning. -/
def Clean (ρ : Scope U) : Prop := ∀ o ∈ posOps, ρ.lookup o = none

variable (M : Model U)

/-- `ρ'` gives the operator `x` at least what `ρ` does, and is `ρ` elsewhere. -/
def Grows (x : _root_.String) (ρ ρ' : Scope U) : Prop :=
  (∃ F F', ρ.lookup x = some (.op F) ∧ ρ'.lookup x = some (.op F') ∧
    ∀ as m u, M.holds (M.mem u (F as m)) → M.holds (M.mem u (F' as m))) ∧
  ∀ y, y ≠ x → ρ.lookup y = ρ'.lookup y

variable {M}

theorem Grows.cons {x y : _root_.String} {ρ ρ' : Scope U} (g : Grows M x ρ ρ') (hy : y ≠ x) (w : Meaning U) :
    Grows M x ((y, w) :: ρ) ((y, w) :: ρ') := by
  obtain ⟨⟨F, F', h1, h2, h3⟩, h4⟩ := g
  have hb : (x == y) = false := beq_false_of_ne hy.symm
  refine ⟨⟨F, F', ?_, ?_, h3⟩, fun z hz => ?_⟩
  · simp only [List.lookup, hb]; exact h1
  · simp only [List.lookup, hb]; exact h2
  · simp only [List.lookup]; split
    · rfl
    · exact h4 z hz

theorem Grows.clean {x : _root_.String} (hx : x ∉ posOps) {ρ ρ' : Scope U} (g : Grows M x ρ ρ') (c : Clean ρ) :
    Clean ρ' := fun o ho => by
  rw [← g.2 o (fun e => hx (e ▸ ho))]; exact c o ho

theorem Clean.cons {y : _root_.String} (hy : y ∉ posOps) {ρ : Scope U} (c : Clean ρ) (w : Meaning U) :
    Clean ((y, w) :: ρ) := fun o ho => by
  have : (o == y) = false := beq_false_of_ne fun e => hy (e ▸ ho)
  simp only [List.lookup, this]; exact c o ho

theorem mf_den_conn {o : _root_.String} {ρ : Scope U} (ho : ρ.lookup o = none) (a b : Expr)
    (ho' : o ∉ ["'", "UNCHANGED", "[A]_", "<<A>>_", "ENABLED", "\\cdot"]) (m : Moment U) :
    M.den ρ (.op o [a, b]) m = M.op o [M.den ρ a m, M.den ρ b m] := by
  rw [den, ho]; simp only; rw [prim_op ho']; rfl


theorem mf_denArgs_agree {x : _root_.String} {ρ ρ' : Scope U} (hr : ∀ y, y ≠ x → ρ.lookup y = ρ'.lookup y)
    {args : List Expr} (ha : ∀ a ∈ args, ¬ Mentions x a) : M.denArgs ρ args = M.denArgs ρ' args := by
  have key : ∀ a ∈ args, ∀ y, Mentions y a → ρ.lookup y = ρ'.lookup y := fun a hz y hy =>
    hr y (fun e => ha a hz (e ▸ hy))
  refine denArgs_congr_lam (fun a hz => den_agree a (key a hz)) (fun g hg => key _ hg g .name) fun ps b hm es => ?_
  refine den_agree b (Agree.unders _ fun y hy _ => key _ hm y ?_)
  exact .lamBody hy

theorem Pos.mono (h : M.Axioms) {x : _root_.String} {av : List _root_.String} (hx : x ∉ posOps) {e : Expr} (pe : Pos x av e) :
    ∀ {ρ ρ' : Scope U}, Grows M x ρ ρ' → Clean ρ → ∀ m, M.holds (M.den ρ e m) → M.holds (M.den ρ' e m) := by
  induction pe with
  | free hm =>
    intro ρ ρ' g _ m hd
    rw [← den_agree _ (fun y hy => g.2 y (fun e => hm (e ▸ hy)))]; exact hd
  | and _ _ ia ib =>
    intro ρ ρ' g c m hd
    have c' := g.clean hx c
    rw [mf_den_conn (c _ (by simp [posOps])) _ _ (by decide)] at hd
    rw [mf_den_conn (c' _ (by simp [posOps])) _ _ (by decide)]
    exact holds_conj.2 ⟨ia g c m (holds_conj.1 hd).1, ib g c m (holds_conj.1 hd).2⟩
  | or _ _ ia ib =>
    intro ρ ρ' g c m hd
    have c' := g.clean hx c
    rw [mf_den_conn (c _ (by simp [posOps])) _ _ (by decide)] at hd
    rw [mf_den_conn (c' _ (by simp [posOps])) _ _ (by decide)]
    rcases holds_disj.1 hd with hd | hd
    · exact holds_disj.2 (.inl (ia g c m hd))
    · exact holds_disj.2 (.inr (ib g c m hd))
  | @ex y s b hy _ hyx hs _ ib =>
    intro ρ ρ' g c m hd
    have es : M.den ρ s = M.den ρ' s := den_agree _ fun z hz => g.2 z (fun e => hs (e ▸ hz))
    by_cases h0 : s = .name "$any"
    · subst h0
      have e1 : ∀ ρ'' : Scope U, M.den ρ'' (.bind .ex y (.name "$any") b) m =
          M.Ex (fun u => M.den ((y, Meaning.exp fun _ => u) :: ρ'') b m) := fun ρ'' => by
        rw [den]; rfl
      rw [e1] at hd ⊢
      obtain ⟨u, hu⟩ := holds_Ex.1 hd
      exact holds_Ex.2 ⟨u, ib (g.cons hyx _) (c.cons hy _) m hu⟩
    · have e1 : ∀ ρ'' : Scope U, M.den ρ'' (.bind .ex y s b) m =
          M.bEx (M.den ρ'' s m) (fun u => M.den ((y, Meaning.exp fun _ => u) :: ρ'') b m) := fun ρ'' => by
        rw [den]
        · rfl
        · exact h0
      rw [e1] at hd ⊢
      rw [← es]
      obtain ⟨u, hu1, hu2⟩ := holds_bEx.1 hd
      exact holds_bEx.2 ⟨u, hu1, ib (g.cons hyx _) (c.cons hy _) m hu2⟩
  | @mem t args ht ha =>
    intro ρ ρ' g c m hd
    have c' := g.clean hx c
    obtain ⟨⟨F, F', h1, h2, h3⟩, h4⟩ := g
    rw [mf_den_conn (c _ (by simp [posOps])) _ _ (by decide)] at hd
    rw [mf_den_conn (c' _ (by simp [posOps])) _ _ (by decide)]
    have et : M.den ρ t = M.den ρ' t := den_agree _ fun z hz => h4 z (fun e => ht (e ▸ hz))
    have ea := mf_denArgs_agree (M := M) h4 ha
    have l1 : M.den ρ (.op x args) = F (M.denArgs ρ args) := by rw [den, h1]
    have l2 : M.den ρ' (.op x args) = F' (M.denArgs ρ' args) := by rw [den, h2]
    rw [l1, et] at hd
    rw [l2, ← ea]
    exact h3 _ _ _ hd


/-- An operator's body above `ρ`, as a function of the operator `F`. -/
noncomputable def bodyF (ρ : Scope U) (x : _root_.String) (ps : List _root_.String) (d : Expr)
    (F : List (Arg U) → Exp U) (as : List (Arg U)) : Exp U :=
  M.den (M.bindParams ps as ++ (x, .op F) :: ρ) d

/-- What `R(n) == {y \in S : p}` asks of its parts. -/
structure Mono (x : _root_.String) (ps : List _root_.String) (y : _root_.String) (S p : Expr) : Prop where
  hx : x ∉ posOps
  hxp : x ∉ ps
  hps : ∀ q ∈ ps, q ∉ posOps
  hy : y ∉ posOps
  hyx : y ≠ x
  hS : ¬ Mentions x S
  hp : Pos x [] p

theorem mf_lookup_none {α : Type _} {z : _root_.String} :
    ∀ {l : List (_root_.String × α)}, z ∉ l.map (·.1) → l.lookup z = none
  | [], _ => rfl
  | (k, v) :: l, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [List.lookup, beq_false_of_ne h.1]
    exact mf_lookup_none h.2

theorem mf_append_none {α : Type _} {z : _root_.String} {r : List (_root_.String × α)} :
    ∀ {l : List (_root_.String × α)}, l.lookup z = none → (l ++ r).lookup z = r.lookup z
  | [], _ => rfl
  | (k, v) :: l, h => by
    simp only [List.lookup] at h ⊢
    split at h
    · cases h
    · rename_i hk; simp only [List.cons_append, List.lookup, hk]; exact mf_append_none h

theorem mf_append_some {α : Type _} {z : _root_.String} {r : List (_root_.String × α)} {w : α} :
    ∀ {l : List (_root_.String × α)}, l.lookup z = some w → (l ++ r).lookup z = some w
  | [], h => by cases h
  | (k, v) :: l, h => by
    simp only [List.lookup] at h ⊢
    split at h
    · rename_i hk; simp only [List.cons_append, List.lookup, hk]; exact h
    · rename_i hk; simp only [List.cons_append, List.lookup, hk]; exact mf_append_some h

theorem mf_params_fst (ps : List _root_.String) (as : List (Arg U)) : (M.bindParams ps as).map (·.1) = ps := by
  unfold Model.bindParams; exact List.map_fst_zip (by simp; omega)

theorem mf_params_none {ps : List _root_.String} {as : List (Arg U)} {z : _root_.String} (hz : z ∉ ps) :
    (M.bindParams ps as).lookup z = none :=
  mf_lookup_none (by rw [mf_params_fst]; exact hz)

theorem mf_scope_ne {x : _root_.String} {ps : List _root_.String} {ρ : Scope U} (as : List (Arg U)) (w w' : Meaning U)
    {z : _root_.String} (hz : z ≠ x) :
    (M.bindParams ps as ++ (x, w) :: ρ).lookup z = (M.bindParams ps as ++ (x, w') :: ρ).lookup z := by
  rcases hk : (M.bindParams ps as).lookup z with _ | v
  · rw [mf_append_none hk, mf_append_none hk]
    have : (z == x) = false := beq_false_of_ne hz
    simp [List.lookup, this]
  · rw [mf_append_some hk, mf_append_some hk]

theorem Mono.grows {x : _root_.String} {ps y S p} (mo : Mono x ps y S p) {ρ : Scope U} (as : List (Arg U))
    {F F' : List (Arg U) → Exp U} (hF : ∀ as m u, M.holds (M.mem u (F as m)) → M.holds (M.mem u (F' as m))) :
    Grows M x (M.bindParams ps as ++ (x, .op F) :: ρ) (M.bindParams ps as ++ (x, .op F') :: ρ) := by
  have hn := mf_params_none (M := M) (as := as) mo.hxp
  exact ⟨⟨F, F', by rw [mf_append_none hn]; simp [List.lookup], by rw [mf_append_none hn]; simp [List.lookup],
    hF⟩, fun z hz => mf_scope_ne as _ _ hz⟩

theorem Mono.clean {x : _root_.String} {ps y S p} (mo : Mono x ps y S p) {ρ : Scope U} (hc : Clean ρ) (as : List (Arg U))
    (w : Meaning U) : Clean (M.bindParams ps as ++ (x, w) :: ρ) := fun o ho => by
  have hn : (M.bindParams ps as).lookup o = none :=
    mf_params_none (fun hm => mo.hps o hm ho)
  rw [mf_append_none hn]
  have : (o == x) = false := beq_false_of_ne fun e => mo.hx (e ▸ ho)
  simp only [List.lookup, this]; exact hc o ho

theorem mf_den_filter (σ : Scope U) (y : _root_.String) (S p : Expr) (m : Moment U) :
    M.den σ (.bind .filter y S p) m = M.subsetOf (M.den σ S m) (fun u => M.den ((y, Meaning.exp fun _ => u) :: σ) p m) := by
  rw [den]

theorem Mono.mem_body (h : M.Axioms) {x : _root_.String} {ps y S p} (mo : Mono x ps y S p) {ρ : Scope U}
    (F : List (Arg U) → Exp U) (as : List (Arg U)) (m : Moment U) (u : U) :
    M.holds (M.mem u (bodyF (M := M) ρ x ps (.bind .filter y S p) F as m)) ↔
      M.holds (M.mem u (M.den (M.bindParams ps as ++ (x, .op fun _ _ => M.default) :: ρ) S m)) ∧
      M.holds (M.den ((y, Meaning.exp fun _ => u) :: (M.bindParams ps as ++ (x, .op F) :: ρ)) p m) := by
  unfold bodyF
  rw [mf_den_filter, holds_mem_subsetOf h]
  have : M.den (M.bindParams ps as ++ (x, .op F) :: ρ) S = M.den (M.bindParams ps as ++ (x, .op fun _ _ => M.default) :: ρ) S :=
    den_agree _ fun z hz => mf_scope_ne as _ _ (fun e => mo.hS (e ▸ hz))
  rw [this]

theorem Mono.body_mono (h : M.Axioms) {x : _root_.String} {ps y S p} (mo : Mono x ps y S p) {ρ : Scope U} (hc : Clean ρ)
    {F F' : List (Arg U) → Exp U} (hF : ∀ as m u, M.holds (M.mem u (F as m)) → M.holds (M.mem u (F' as m)))
    (as : List (Arg U)) (m : Moment U) (u : U) :
    M.holds (M.mem u (bodyF (M := M) ρ x ps (.bind .filter y S p) F as m)) →
      M.holds (M.mem u (bodyF (M := M) ρ x ps (.bind .filter y S p) F' as m)) := by
  rw [mo.mem_body h, mo.mem_body h]
  exact fun ⟨a, b⟩ => ⟨a, Pos.mono h mo.hx mo.hp ((mo.grows as hF).cons mo.hyx _) ((mo.clean hc as _).cons mo.hy _) m b⟩

theorem mf_holds_ofProp {P : Prop} : M.holds (M.ofProp P) ↔ P := by
  unfold Model.ofProp; by_cases hP : P
  · simp [hP, Model.holds]
  · simp only [hP, if_false, iff_false, Model.holds]; exact M.falseE

/-- The least fixed point of `R(n) == {y \in S : p}`: in every model the
intersection of the operators the body maps into themselves, taken by
separation from `S`. -/
theorem Mono.exists (h : M.Axioms) {x : _root_.String} {ps y S p} (mo : Mono x ps y S p) {ρ : Scope U} (hc : Clean ρ) :
    ∃ F : List (Arg U) → Exp U, ∀ as m, F as m = bodyF (M := M) ρ x ps (.bind .filter y S p) F as m := by
  classical
  let T := bodyF (M := M) ρ x ps (.bind .filter y S p)
  let A := fun (as : List (Arg U)) (m : Moment U) =>
    M.den (M.bindParams ps as ++ (x, .op fun _ _ => M.default) :: ρ) S m
  let Pre : (List (Arg U) → Exp U) → Prop :=
    fun F => ∀ as m u, M.holds (M.mem u (T F as m)) → M.holds (M.mem u (F as m))
  let L : List (Arg U) → Exp U := fun as m =>
    M.subsetOf (A as m) (fun u => M.ofProp (∀ F, Pre F → M.holds (M.mem u (F as m))))
  have memL : ∀ as m u, M.holds (M.mem u (L as m)) ↔
      M.holds (M.mem u (A as m)) ∧ ∀ F, Pre F → M.holds (M.mem u (F as m)) := fun as m u => by
    simp only [L]; rw [holds_mem_subsetOf h, mf_holds_ofProp]
  have Tmono : ∀ {F F' : List (Arg U) → Exp U}, (∀ as m u, M.holds (M.mem u (F as m)) → M.holds (M.mem u (F' as m))) →
      ∀ as m u, M.holds (M.mem u (T F as m)) → M.holds (M.mem u (T F' as m)) :=
    fun hF as m u => mo.body_mono h hc hF as m u
  have LleF : ∀ F, Pre F → ∀ as m u, M.holds (M.mem u (L as m)) → M.holds (M.mem u (F as m)) :=
    fun F hF as m u hu => ((memL as m u).1 hu).2 F hF
  have hPre : Pre L := fun as m u hu =>
    (memL as m u).2 ⟨((mo.mem_body h L as m u).1 hu).1, fun F hF =>
      hF as m u (Tmono (fun as m u hu => LleF F hF as m u hu) as m u hu)⟩
  have hPreT : Pre (T L) := fun as m u hu => Tmono (fun as m u hu => hPre as m u hu) as m u hu
  exact ⟨L, fun as m => ext h fun u => ⟨fun hu => LleF (T L) hPreT as m u hu, fun hu => hPre as m u hu⟩⟩

theorem Pos.weaken {x : _root_.String} {av av' : List _root_.String} (hav : ∀ a ∈ av', a ∈ av) {e : Expr}
    (pe : Pos x av e) : Pos x av' e := by
  induction pe with
  | free h => exact .free h
  | and _ _ ia ib => exact .and ia ib
  | or _ _ ia ib => exact .or ia ib
  | ex h1 h2 h3 h4 _ ih => exact .ex h1 (fun e => h2 (hav _ e)) h3 h4 ih
  | mem h1 h2 => exact .mem h1 h2

/-- `e` where each `t \in x(args)` of its positive positions is read as
`\E z \in {t} : Q(z, args)`: `x` as `Q` of a first argument `z`. -/
def repAtom (x Q z o : _root_.String) (a b : Expr) : Expr :=
  match b with
  | .op x' args => if x' == x then .bind .ex z (.op "{}" [a]) (.op Q (.name z :: args)) else .op o [a, b]
  | _ => .op o [a, b]

def rep (x Q z : _root_.String) : Expr → Expr
  | .op o [a, b] =>
    if o == "/\\" || o == "\\/" then .op o [rep x Q z a, rep x Q z b]
    else if o == "\\in" then repAtom x Q z o a b
    else .op o [a, b]
  | .bind .ex y s b => if y == x then .bind .ex y s b else .bind .ex y s (rep x Q z b)
  | e => e
termination_by e => sizeOf e
decreasing_by all_goals (simp_wf; omega)

theorem rep_free {x Q z : _root_.String} : ∀ {e : Expr}, ¬ Mentions x e → rep x Q z e = e
  | .op o [a, b], h => by
    have ha : ¬ Mentions x a := fun m => h (.arg (by simp) m)
    have hb : ¬ Mentions x b := fun m => h (.arg (by simp) m)
    unfold rep
    by_cases hc : (o == "/\\" || o == "\\/") = true
    · simp only [hc, ↓reduceIte]; rw [rep_free ha, rep_free hb]
    · simp only [hc, ↓reduceIte]
      by_cases hi : (o == "\\in") = true
      · simp only [hi, ↓reduceIte]
        unfold repAtom
        match b, hb with
        | .op x' args, hb =>
          have : (x' == x) = false := by
            rw [beq_eq_false_iff_ne]; rintro rfl; exact hb .op
          simp only [this]; simp
        | .bool _, _ | .int _, _ | .str _, _ | .name _, _ | .bind .., _ | .lambda .., _ | .record _, _
        | .recordSet _, _ | .except .., _ | .letIn .., _ | .case .., _ => rfl
      · simp only [hi]; simp
  | .bind .ex y s b, h => by
    unfold rep
    by_cases hy : (y == x) = true
    · simp only [hy, ↓reduceIte]
    · simp only [hy]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hyx : y ≠ x := fun e => hy (by simp [e])
      have hb : ¬ Mentions x b := fun m => h (.bindBody (Ne.symm hyx) m)
      rw [rep_free hb]
  | .op o [], _ => by simp [rep]
  | .op o [_], _ => by simp [rep]
  | .op o (_ :: _ :: _ :: _), _ => by simp [rep]
  | .bool _, _ | .int _, _ | .str _, _ | .name _, _ | .lambda .., _ | .record _, _ | .recordSet _, _
  | .except .., _ | .letIn .., _ | .case .., _ => by simp [rep]
  | .bind .all .., _ | .bind .choose .., _ | .bind .filter .., _ | .bind .map .., _ | .bind .fcn .., _
  | .bind .recfcn .., _ | .bind .select .., _ => by simp [rep]
termination_by e => sizeOf e
decreasing_by all_goals (simp_wf; omega)

theorem mf_den_conn1 {o : _root_.String} {ρ : Scope U} (ho : ρ.lookup o = none) (a : Expr)
    (ho' : o ∉ ["'", "UNCHANGED", "[A]_", "<<A>>_", "ENABLED", "\\cdot"]) (m : Moment U) :
    M.den ρ (.op o [a]) m = M.op o [M.den ρ a m] := by
  rw [den, ho]; simp only; rw [prim_op ho']; rfl

/-- `σ'` gives `Q` what `σ` gives `x`, at least: a member `u` of `Q`'s
set (where `Q` takes `u` first) is one of `x`'s; and is `σ` elsewhere. -/
structure Rel (M : Model U) (x Q : _root_.String) (σ σ' : Scope U) : Prop where
  hx : ∃ G FQ : List (Arg U) → Exp U, σ.lookup x = some (.op G) ∧ σ'.lookup Q = some (.op FQ) ∧
    ∀ as m u, M.holds (FQ (.exp (fun _ => u) :: as) m) → M.holds (M.mem u (G as m))
  ag : ∀ w, w ≠ Q → σ.lookup w = σ'.lookup w

theorem Rel.cons {M : Model U} {x Q y : _root_.String} {σ σ' : Scope U} (r : Rel M x Q σ σ') (hyx : y ≠ x)
    (hyQ : y ≠ Q) (w : Meaning U) : Rel M x Q ((y, w) :: σ) ((y, w) :: σ') := by
  obtain ⟨⟨G, FQ, h1, h2, h3⟩, h4⟩ := r
  refine ⟨⟨G, FQ, ?_, ?_, h3⟩, fun z hz => ?_⟩
  · simp only [List.lookup, beq_false_of_ne (Ne.symm hyx)]; exact h1
  · simp only [List.lookup, beq_false_of_ne (Ne.symm hyQ)]; exact h2
  · simp only [List.lookup]; split
    · rfl
    · exact h4 z hz

theorem rep_and {x Q z : _root_.String} (a b : Expr) :
    rep x Q z (.op "/\\" [a, b]) = .op "/\\" [rep x Q z a, rep x Q z b] := by
  rw [rep]; simp

theorem rep_or {x Q z : _root_.String} (a b : Expr) :
    rep x Q z (.op "\\/" [a, b]) = .op "\\/" [rep x Q z a, rep x Q z b] := by
  rw [rep]; simp

theorem Pos.unfold (h : M.Axioms) {x Q z : _root_.String} (hx : x ∉ posOps) (hzQ : z ≠ Q) (hzx : z ≠ x)
    {e : Expr} (pe : Pos x [Q, z] e) :
    ∀ {σ σ' : Scope U}, Rel M x Q σ σ' → Clean σ → Clean σ' → ¬ Mentions Q e → ¬ Mentions z e →
      ∀ m, M.holds (M.den σ' (rep x Q z e) m) → M.holds (M.den σ e m) := by
  induction pe with
  | free hm =>
    intro σ σ' r _ _ hq _ m hd
    rw [rep_free hm] at hd
    rw [den_agree _ (fun w hw => r.ag w (fun e => hq (e ▸ hw)))]; exact hd
  | @and a b pa pb ia ib =>
    intro σ σ' r c c' hq hz m hd
    have hqa : ¬ Mentions Q a := fun m => hq (.arg (by simp) m)
    have hqb : ¬ Mentions Q b := fun m => hq (.arg (by simp) m)
    have hza : ¬ Mentions z a := fun m => hz (.arg (by simp) m)
    have hzb : ¬ Mentions z b := fun m => hz (.arg (by simp) m)
    have e1 : rep x Q z (.op "/\\" [a, b]) = .op "/\\" [rep x Q z a, rep x Q z b] := rep_and a b
    rw [e1, mf_den_conn (c' _ (by simp [posOps])) _ _ (by decide)] at hd
    rw [mf_den_conn (c _ (by simp [posOps])) _ _ (by decide)]
    exact holds_conj.2 ⟨ia r c c' hqa hza m (holds_conj.1 hd).1, ib r c c' hqb hzb m (holds_conj.1 hd).2⟩
  | @or a b pa pb ia ib =>
    intro σ σ' r c c' hq hz m hd
    have hqa : ¬ Mentions Q a := fun m => hq (.arg (by simp) m)
    have hqb : ¬ Mentions Q b := fun m => hq (.arg (by simp) m)
    have hza : ¬ Mentions z a := fun m => hz (.arg (by simp) m)
    have hzb : ¬ Mentions z b := fun m => hz (.arg (by simp) m)
    have e1 : rep x Q z (.op "\\/" [a, b]) = .op "\\/" [rep x Q z a, rep x Q z b] := rep_or a b
    rw [e1, mf_den_conn (c' _ (by simp [posOps])) _ _ (by decide)] at hd
    rw [mf_den_conn (c _ (by simp [posOps])) _ _ (by decide)]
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
    rw [e1] at hd
    have r' := r.cons hyx hyQ
    by_cases h0 : s = .name "$any"
    · subst h0
      have e2 : ∀ ρ'' : Scope U, M.den ρ'' (.bind .ex y (.name "$any") (rep x Q z b)) m =
          M.Ex (fun u => M.den ((y, Meaning.exp fun _ => u) :: ρ'') (rep x Q z b) m) := fun ρ'' => by rw [den]; rfl
      have e3 : ∀ ρ'' : Scope U, M.den ρ'' (.bind .ex y (.name "$any") b) m =
          M.Ex (fun u => M.den ((y, Meaning.exp fun _ => u) :: ρ'') b m) := fun ρ'' => by rw [den]; rfl
      rw [e2] at hd; rw [e3]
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
      rw [e2] at hd; rw [e3, es]
      obtain ⟨u, hu1, hu2⟩ := holds_bEx.1 hd
      exact holds_bEx.2 ⟨u, hu1, ib (r.cons hyx hyQ _) (c.cons hy _) (c'.cons hy _) hqb hzb m hu2⟩
  | @mem t args ht ha =>
    intro σ σ' r c c' hq hz m hd
    obtain ⟨⟨G, FQ, h1, h2, h3⟩, h4⟩ := r
    have hqt : ¬ Mentions Q t := fun m => hq (.arg (by simp) m)
    have hqa : ∀ a ∈ args, ¬ Mentions Q a := fun a hm mm => hq (Mentions.arg (a := .op x args) (by simp) (Mentions.arg hm mm))
    have hzt : ¬ Mentions z t := fun m => hz (.arg (by simp) m)
    have hza : ∀ a ∈ args, ¬ Mentions z a := fun a hm mm => hz (Mentions.arg (a := .op x args) (by simp) (Mentions.arg hm mm))
    have e1 : rep x Q z (.op "\\in" [t, .op x args]) = .bind .ex z (.op "{}" [t]) (.op Q (.name z :: args)) := by
      simp [rep, repAtom]
    rw [e1] at hd
    have e2 : M.den σ' (.bind .ex z (.op "{}" [t]) (.op Q (.name z :: args))) m =
        M.bEx (M.den σ' (.op "{}" [t]) m) (fun u => M.den ((z, Meaning.exp fun _ => u) :: σ') (.op Q (.name z :: args)) m) := by
      rw [den]
      all_goals first | rfl | simp
    rw [e2] at hd
    obtain ⟨u, hu1, hu2⟩ := holds_bEx.1 hd
    rw [mf_den_conn1 (c' _ (by simp [posOps])) _ (by decide)] at hu1
    change M.holds (M.mem u (M.enum [M.den σ' t m])) at hu1
    rw [holds_mem_enum h] at hu1
    simp only [List.mem_singleton] at hu1
    have hl : ((z, Meaning.exp fun _ => u) :: σ').lookup Q = some (.op FQ) := by
      simp only [List.lookup, beq_false_of_ne hzQ.symm]; exact h2
    have e3 : M.den ((z, Meaning.exp fun _ => u) :: σ') (.op Q (.name z :: args)) m =
        FQ (.exp (fun _ => u) :: M.denArgs σ' args) m := by
      rw [den, hl]; simp only [denArgs]
      have : ((z, Meaning.exp fun _ => u) :: σ').lookup z = some (.exp fun _ => u) := by simp [List.lookup]
      rw [den, this]; simp only
      rw [mf_denArgs_agree (M := M) (x := z) (ρ := (z, Meaning.exp fun _ => u) :: σ') (ρ' := σ')
        (fun y hy => by simp only [List.lookup, beq_false_of_ne hy]) hza]
    rw [e3] at hu2
    have ea : M.denArgs σ args = M.denArgs σ' args := mf_denArgs_agree (M := M) (x := Q) h4 hqa
    have hem := h3 (M.denArgs σ args) m u (by rw [ea]; exact hu2)
    rw [mf_den_conn (c _ (by simp [posOps])) _ _ (by decide)]
    have l1 : M.den σ (.op x args) = G (M.denArgs σ args) := by rw [den, h1]
    have et : M.den σ t m = u := by
      rw [den_agree _ (fun w hw => h4 w (fun e => hqt (e ▸ hw)))]; exact hu1.symm
    change M.holds (M.mem (M.den σ t m) (M.den σ (.op x args) m))
    rw [l1, et]; exact hem

theorem mf_params_cons (y : _root_.String) (ps : List _root_.String) (c : Exp U) (as : List (Arg U)) :
    M.bindParams (y :: ps) (.exp c :: as) = (y, Meaning.exp c) :: M.bindParams ps as := by
  unfold Model.bindParams
  simp [List.zip_cons_cons, Nat.succ_sub_succ]

/-- What `R(ps) == {y \in S : p}` and the fresh names `Q` and `z` of its
expansions ask of each other. -/
structure Unf (x Q z y : _root_.String) (ps : List _root_.String) (S p : Expr) : Prop where
  hx : x ∉ posOps
  hxp : x ∉ ps
  hps : ∀ q ∈ ps, q ∉ posOps
  hy : y ∉ posOps
  hyx : y ≠ x
  hSy : ¬ Mentions y S
  hS : ¬ Mentions x S
  hp : Pos x [Q, z] p
  hQ : Q ∉ posOps
  hQy : y ≠ Q
  hQps : Q ∉ ps
  hzQ : z ≠ Q
  hzx : z ≠ x
  hSQ : ¬ Mentions Q S
  hpQ : ¬ Mentions Q p
  hpz : ¬ Mentions z p

theorem Unf.mono {x Q z y : _root_.String} {ps S p} (u : Unf x Q z y ps S p) : Mono x ps y S p :=
  ⟨u.hx, u.hxp, u.hps, u.hy, u.hyx, u.hS, u.hp.weaken (by simp)⟩

/-- `Q(y, ps) == y \in S /\ p`, `x` read as `Q`. -/
def qBody (x Q z y : _root_.String) (S p : Expr) : Expr :=
  .op "/\\" [.op "\\in" [.name y, S], rep x Q z p]

/-- `a` expanding `x` `n + 1` times: `Q` is the empty set, then each
level's set one expansion of the last. -/
def chain (x Q z y : _root_.String) (ps : List _root_.String) (S p a : Expr) : _root_.Nat → Expr
  | 0 => rep x Q z a
  | n + 1 => .letIn Q (y :: ps) (qBody x Q z y S p) (chain x Q z y ps S p a n)

def unfoldA (x Q z y : _root_.String) (ps : List _root_.String) (S p a : Expr) (n : _root_.Nat) : Expr :=
  .letIn Q (y :: ps) (.bool false) (chain x Q z y ps S p a n)

theorem mf_cons_params {y : _root_.String} {ps : List _root_.String} {c : Exp U} {as : List (Arg U)}
    {β Δ : Scope U} {w : _root_.String} (hwy : w ≠ y) (hβ : β.lookup w = Δ.lookup w) :
    ((y, Meaning.exp c) :: (M.bindParams ps as ++ β)).lookup w = ((M.bindParams ps as ++ Δ)).lookup w := by
  simp only [List.lookup, beq_false_of_ne hwy]
  rcases hk : (M.bindParams ps as).lookup w with _ | v
  · rw [mf_append_none hk, mf_append_none hk]; exact hβ
  · rw [mf_append_some hk, mf_append_some hk]

theorem mf_clean_params {ps : List _root_.String} (hps : ∀ q ∈ ps, q ∉ posOps) {β : Scope U} (c : Clean β)
    (as : List (Arg U)) : Clean (M.bindParams ps as ++ β) := fun o ho => by
  rw [mf_append_none (mf_params_none (fun hm => hps o hm ho))]; exact c o ho

theorem chain_sound (h : M.Axioms) {x Q z y : _root_.String} {ps S p} (u : Unf x Q z y ps S p) {Δ : Scope U}
    (hc : Clean Δ) {G : List (Arg U) → Exp U} (hG : Δ.lookup x = some (.op G))
    (hfix : ∀ as m, G as m = M.den (M.bindParams ps as ++ Δ) (.bind .filter y S p) m)
    {a : Expr} (pa : Pos x [Q, z] a) (haQ : ¬ Mentions Q a) (haz : ¬ Mentions z a) :
    ∀ (n : _root_.Nat) (β : Scope U), Clean β → (∀ w, w ≠ Q → β.lookup w = Δ.lookup w) →
      (∃ FQ : List (Arg U) → Exp U, β.lookup Q = some (.op FQ) ∧
        ∀ as m u, M.holds (FQ (.exp (fun _ => u) :: as) m) → M.holds (M.mem u (G as m))) →
      ∀ m, M.holds (M.den β (chain x Q z y ps S p a n) m) → M.holds (M.den Δ a m) := by
  intro n
  induction n with
  | zero =>
    intro β hcβ hβ ⟨FQ, hFQ, hP⟩ m hd
    exact Pos.unfold h u.hx u.hzQ u.hzx pa ⟨⟨G, FQ, hG, hFQ, hP⟩, fun w hw => (hβ w hw).symm⟩ hc hcβ haQ haz m hd
  | succ n ih =>
    intro β hcβ hβ ⟨FQ, hFQ, hP⟩ m hd
    have e1 : M.den β (.letIn Q (y :: ps) (qBody x Q z y S p) (chain x Q z y ps S p a n)) =
        M.den ((Q, Meaning.op fun as => M.den (M.bindParams (y :: ps) as ++ β) (qBody x Q z y S p)) :: β)
          (chain x Q z y ps S p a n) := by
      rw [den]; simp
    rw [chain, e1] at hd
    refine ih _ (hcβ.cons u.hQ _) (fun w hw => ?_)
      ⟨fun as => M.den (M.bindParams (y :: ps) as ++ β) (qBody x Q z y S p), by simp [List.lookup], ?_⟩ m hd
    · simp only [List.lookup, beq_false_of_ne hw]; exact hβ w hw
    · intro as m' v hv
      simp only at hv
      rw [mf_params_cons, List.cons_append] at hv
      have c1 : Clean ((y, Meaning.exp fun _ => v) :: (M.bindParams ps as ++ β)) :=
        (mf_clean_params u.hps hcβ as).cons u.hy _
      have c0 : Clean ((y, Meaning.exp fun _ => v) :: (M.bindParams ps as ++ Δ)) :=
        (mf_clean_params u.hps hc as).cons u.hy _
      rw [qBody, mf_den_conn (c1 _ (by simp [posOps])) _ _ (by decide)] at hv
      obtain ⟨hv1, hv2⟩ := holds_conj.1 hv
      rw [mf_den_conn (c1 _ (by simp [posOps])) _ _ (by decide)] at hv1
      have hy : M.den ((y, Meaning.exp fun _ => v) :: (M.bindParams ps as ++ β)) (.name y) m' = v := by
        rw [den]; simp [List.lookup]
      have hS : M.den ((y, Meaning.exp fun _ => v) :: (M.bindParams ps as ++ β)) S m' =
          M.den (M.bindParams ps as ++ Δ) S m' :=
        congrFun (den_agree S fun w hw => mf_cons_params (y := y) (fun e => u.hSy (e ▸ hw))
          (hβ w (fun e => u.hSQ (e ▸ hw))) (c := fun _ => v)) m'
      rw [hfix as m', mf_den_filter, holds_mem_subsetOf h]
      refine ⟨?_, ?_⟩
      · change M.holds (M.mem (M.den _ (.name y) m') (M.den _ S m')) at hv1
        rw [hy, hS] at hv1; exact hv1
      · refine Pos.unfold h u.hx u.hzQ u.hzx u.hp ?_ c0 c1 u.hpQ u.hpz m' hv2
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

theorem mf_clean_scopeOf {κ : Scope U} (hκ : Clean κ) {defs : List (_root_.String × List _root_.String × Expr)}
    (hd : ∀ q ∈ defs, q.1 ∉ posOps) : Clean (M.scopeOf κ defs) := fun o ho => by
  rw [scopeOf_lookup (fun hm => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hm; exact hd q hq ho)]
  exact hκ o ho

/-- In a module's scope, where no definition mentions one after it, an
operator `R(ps) == {y \in S : p}` of `Mono` is bound to an operator that
satisfies its definition there, whether or not any finite expansion
fixes it. -/
theorem scopeRec_fix (h : M.Axioms) {κ : Scope U} {defs : List (_root_.String × List _root_.String × Expr)}
    (hl : ∀ pre q post, defs = pre ++ q :: post → (∀ y ∈ post.map (·.1), ¬ Mentions y q.2.2) ∧
      (q.2.1 = [] → ¬ Mentions q.1 q.2.2))
    (hn : (defs.map (·.1)).Nodup) (hnames : ∀ q ∈ defs, q.1 ∉ posOps) (hκ : Clean κ)
    {x : _root_.String} {ps y S p} (hq : (x, ps, Expr.bind .filter y S p) ∈ defs) (mo : Mono x ps y S p) (hps : ps ≠ []) :
    ∃ G : List (Arg U) → Exp U, (M.scopeRec κ defs).lookup x = some (.op G) ∧ Clean (M.scopeRec κ defs) ∧
      ∀ as m, G as m = M.den (M.bindParams ps as ++ M.scopeRec κ defs) (.bind .filter y S p) m := by
  obtain ⟨pre, post, e⟩ := List.mem_iff_append.1 hq
  have hl' := hl pre _ post e
  have hflat : M.scopeRec κ defs = M.scopeOf κ defs :=
    scopeRec_flat fun pre' q' post' e' => ⟨fun y hy hu => (hl pre' q' post' e').1 y hy hu.1, (hl pre' q' post' e').2⟩
  rw [hflat, e, scopeOf_append, scopeOf_cons]
  have hxpost : x ∉ post.map (·.1) := by
    have := hn; rw [e] at this
    simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at this
    exact this.2.1.1
  have hcρ : Clean (M.scopeOf κ pre) := mf_clean_scopeOf hκ fun q hq' => hnames q (by rw [e]; simp [hq'])
  generalize M.scopeOf κ pre = ρ at hcρ ⊢
  have hex := mo.exists h hcρ
  have hfix := M.opOf_fix (ρ := ρ) (x := x) (ps := ps) (d := .bind .filter y S p) hex
  have hlookup : (M.scopeOf ((x, M.meaningOf ρ x ps (.bind .filter y S p)) :: ρ) post).lookup x =
      some (.op (M.opOf ρ x ps (.bind .filter y S p))) := by
    rw [scopeOf_lookup hxpost]
    have : ps.isEmpty = false := by cases ps; exact absurd rfl hps; rfl
    simp [List.lookup, meaningOf, this]
  refine ⟨M.opOf ρ x ps (.bind .filter y S p), hlookup, ?_, fun as m => ?_⟩
  · refine fun o ho => ?_
    have ho' : o ∉ post.map (·.1) := fun hm => by
      obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hm; exact hnames q (by rw [e]; simp [hq']) ho
    rw [scopeOf_lookup ho']
    have : (o == x) = false := beq_false_of_ne fun e => mo.hx (e ▸ ho)
    simp only [List.lookup, this]; exact hcρ o ho
  · rw [hfix as m]
    refine congrFun (den_agree _ (Agree.unders _ fun w hw hwp => ?_)) m
    by_cases hwx : w = x
    · subst hwx; rw [hlookup]; simp [List.lookup]
    · have hw' : w ∉ post.map (·.1) := fun hm => hl'.1 w hm hw
      rw [scopeOf_lookup hw']
      have : (w == x) = false := beq_false_of_ne hwx
      simp only [List.lookup, this]

theorem unfold_sound (h : M.Axioms) {x Q z y : _root_.String} {ps S p} (u : Unf x Q z y ps S p) {Δ : Scope U}
    (hc : Clean Δ) {G : List (Arg U) → Exp U} (hG : Δ.lookup x = some (.op G))
    (hfix : ∀ as m, G as m = M.den (M.bindParams ps as ++ Δ) (.bind .filter y S p) m)
    {a : Expr} (pa : Pos x [Q, z] a) (haQ : ¬ Mentions Q a) (haz : ¬ Mentions z a) (n : _root_.Nat) (m : Moment U)
    (hd : M.holds (M.den Δ (unfoldA x Q z y ps S p a n) m)) : M.holds (M.den Δ a m) := by
  have e1 : M.den Δ (unfoldA x Q z y ps S p a n) =
      M.den ((Q, Meaning.op fun as => M.den (M.bindParams (y :: ps) as ++ Δ) (.bool false)) :: Δ)
        (chain x Q z y ps S p a n) := by
    unfold unfoldA; rw [den]; simp
  rw [e1] at hd
  refine chain_sound h u hc hG hfix pa haQ haz n _ (hc.cons u.hQ _) (fun w hw => ?_)
    ⟨fun as => M.den (M.bindParams (y :: ps) as ++ Δ) (.bool false), by simp [List.lookup], fun as m' v hv => ?_⟩ m hd
  · simp only [List.lookup, beq_false_of_ne hw]
  · exfalso
    simp only [den] at hv
    exact M.falseE hv

/-- Where `ref` finds the expansion of an assumption TRUE, the assumption
holds in every model: `a` of `x` used only positively (`Pos`),
`x(ps) == {y \in S : p}` a definition of the module of `Mono`'s kind. -/
theorem mono_assume (h : M.Axioms) {κ : Scope U} {defs : List (_root_.String × List _root_.String × Expr)}
    (hl : ∀ pre q post, defs = pre ++ q :: post → (∀ y ∈ post.map (·.1), ¬ Mentions y q.2.2) ∧
      (q.2.1 = [] → ¬ Mentions q.1 q.2.2))
    (hn : (defs.map (·.1)).Nodup) (hnames : ∀ q ∈ defs, q.1 ∉ posOps) (hκ : Clean κ)
    {x Q z y : _root_.String} {ps S p} (hq : (x, ps, Expr.bind .filter y S p) ∈ defs) (u : Unf x Q z y ps S p)
    (hps : ps ≠ []) {a : Expr} (pa : Pos x [Q, z] a) (haQ : ¬ Mentions Q a) (haz : ¬ Mentions z a) (n : _root_.Nat)
    (m : Moment U) (hd : M.holds (M.den (M.scopeRec κ defs) (unfoldA x Q z y ps S p a n) m)) :
    M.holds (M.den (M.scopeRec κ defs) a m) := by
  obtain ⟨G, hG, hc, hfix⟩ := scopeRec_fix h hl hn hnames hκ hq u.mono hps
  exact unfold_sound h u hc hG hfix pa haQ haz n m hd

end Manyanlib.Ref.Spec.Model
