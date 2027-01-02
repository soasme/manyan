import Manyanlib.Ref.Spec.Module

/-!
# A side ref cannot evaluate

`(CHOOSE x : P) \in S`, of a `CHOOSE` over all values that `unbind?` does not read as a bounded one, has no value
ref finds, whatever `S` is: `x` ranges over a set ref does not have (`constant "$any"`), so `ev` of the set is
`unknown`, and each operator that needs its operand passes that on. A disjunction of such a side and a side ref
does decide is decided by that side alone (`connective_or_open`).
-/
namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref

theorem ev_any_err {w : World} {n : _root_.Nat} {σ : St} {ρ : Env} (hρ : ρ.lookup "$any" = none)
    (hd : w.defs.lookup "$any" = none) (hv : w.vars.contains "$any" = false) {v : Val} :
    (tie Oracle.exec w n).ev σ ρ (.name "$any") ≠ .ok v := by
  intro h
  cases n with
  | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at h
  | succ m =>
    rw [tie_ev] at h
    obtain ⟨v', h', -⟩ := map_ok h
    have hl : (tie Oracle.exec w m).lookup ρ "$any" = none := by rw [lookup_eq, hρ, hd]; rfl
    have hv' : "$any" ∉ w.vars := by simpa using hv
    simp [Ctx.eval, hl, hv', Ctx.constant, unknown, throw, throwThe, MonadExceptOf.throw] at h'


theorem ev_choose_any_err {w : World} {n : _root_.Nat} {σ : St} {ρ : Env} (hρ : ρ.lookup "$any" = none)
    (hd : w.defs.lookup "$any" = none) (hv : w.vars.contains "$any" = false) {x : _root_.String} {body : Expr}
    (hu : unbindParts? .choose x body = none) {v : Val} :
    (tie Oracle.exec w n).ev σ ρ (.bind .choose x (.name "$any") body) ≠ .ok v := by
  intro h
  cases n with
  | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at h
  | succ m =>
    rw [tie_ev] at h
    obtain ⟨v', h', -⟩ := map_ok h
    have hl : (tie Oracle.exec w m).lookup ρ "$any" = none := by rw [lookup_eq, hρ, hd]; rfl
    have hv' : "$any" ∉ w.vars := by simpa using hv
    have hun : (tie Oracle.exec w m).unbind ρ .choose x (.name "$any") body = none := by
      simp [Ctx.unbind, hl, hv', unbind?, hu]
    simp only [Ctx.eval, hun] at h'
    obtain ⟨S, eS, -⟩ := bind_ok h'
    obtain ⟨S0, es, -⟩ := bind_ok eS
    exact ev_any_err hρ hd hv es

/-- `(CHOOSE x : P) \in S` and `\notin`, of a `CHOOSE` over all values that is no point, has no value ref finds. -/
theorem ev_open_mem {w : World} {n : _root_.Nat} {σ : St} {ρ : Env} (hρ : ρ.lookup "$any" = none)
    (hd : w.defs.lookup "$any" = none) (hv : w.vars.contains "$any" = false) {o : _root_.String}
    (ho : o = "\\in" ∨ o = "\\notin") (hρo : ρ.lookup o = none) (hdo : w.defs.lookup o = none)
    {x : _root_.String} {body S : Expr} (hu : unbindParts? .choose x body = none) {v : Val} :
    (tie Oracle.exec w n).ev σ ρ (.op o [.bind .choose x (.name "$any") body, S]) ≠ .ok v := by
  intro h
  cases n with
  | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at h
  | succ m =>
    rw [tie_ev] at h
    obtain ⟨v', h', -⟩ := map_ok h
    have hl : (tie Oracle.exec w m).lookup ρ o = none := by rw [lookup_eq, hρo, hdo]; rfl
    have hco : o ∈ coreOps := by rcases ho with rfl | rfl <;> decide
    simp only [Ctx.eval] at h'
    rcases op_shape (tie Oracle.exec w m) (σ := σ) (args := [.bind .choose x (.name "$any") body, S]) hl hco with
      e1 | ⟨_, _, _, h1, -⟩ | ⟨_, _, h1, -⟩ | ⟨_, _, h1, -⟩
    · rw [e1] at h'
      obtain ⟨vs, e2, -⟩ := strictOp_ok h'
      simp only [List.mapM_cons, List.mapM_nil, bind, Except.bind, pure, Except.pure] at e2
      rcases ea : operand o ((tie Oracle.exec w m).ev σ ρ (.bind .choose x (.name "$any") body)) with _ | va
      · rw [ea] at e2; cases e2
      · exact ev_choose_any_err hρ hd hv hu (operand_ok_iff.1 ea)
    all_goals (rcases ho with rfl | rfl <;> exact absurd h1 (by decide))
    all_goals (rcases h1 with h1 | h1 <;> rcases ho with rfl | rfl <;> exact absurd h1 (by decide))

/-- A side ref cannot evaluate: `(CHOOSE x : P) \in S` or `\notin` of a `CHOOSE` over all values that is no point. -/
inductive OpenE : Expr → Prop
  | mem {o x body S} : (o = "\\in" ∨ o = "\\notin") → unbindParts? .choose x body = none →
      OpenE (.op o [.bind .choose x (.name "$any") body, S])

theorem ev_open {w : World} {n : _root_.Nat} {σ : St} {ρ : Env} (hρ : ρ.lookup "$any" = none)
    (hd : w.defs.lookup "$any" = none) (hv : w.vars.contains "$any" = false) {a : Expr} (oa : OpenE a)
    (hl : ∀ o, (o = "\\in" ∨ o = "\\notin") → ρ.lookup o = none ∧ w.defs.lookup o = none) {v : Val} :
    (tie Oracle.exec w n).ev σ ρ a ≠ .ok v := by
  cases oa with
  | mem ho hu => exact ev_open_mem hρ hd hv ho (hl _ ho).1 (hl _ ho).2 hu

/-- Of `a \/ b` of an open `a`, ref finds TRUE only where it does of `b`. -/
theorem connective_or_open {x y : Ref.M Bool} {e} (hx : x = .error e) {r : Bool}
    (h : connective "\\/" x y = .ok r) : y = .ok true ∧ r = true := by
  unfold connective at h
  replace h := boolean_ok h
  simp only [show ("\\/" == "/\\") = false from rfl, show ("\\/" == "\\/") = true from rfl, Bool.false_eq_true, ↓reduceIte] at h
  subst hx
  rcases y with (_ | _ | _) | b
  · simp [anyOf, pure, Except.pure] at h
  · simp [anyOf, pure, Except.pure] at h
  · simp [anyOf, pure, Except.pure] at h
  · cases b <;> simp [anyOf, pure, Except.pure] at h ⊢
    · exact h

/-- `bothOpen` of a side that has no value has none. -/
theorem bothOpen_err_right {α β} {a b : Ref.M α} {k : α → α → Ref.M β} (hb : ∀ y, b ≠ .ok y) {r : β} :
    bothOpen a b k ≠ .ok r := by
  intro h
  rcases b with (_ | _ | _) | y
  all_goals first
    | exact hb y rfl
    | (rcases a with (_ | _ | _) | x <;> simp [bothOpen, unknown, throw, throwThe, MonadExceptOf.throw] at h)

/-- `bothOpen` of a side that has no value has none. -/
theorem bothOpen_err_left {α β} {a b : Ref.M α} {k : α → α → Ref.M β} (ha : ∀ x, a ≠ .ok x) {r : β} :
    bothOpen a b k ≠ .ok r := by
  intro h
  rcases a with (_ | _ | _) | x
  all_goals first
    | exact ha x rfl
    | (rcases b with (_ | _ | _) | y <;> simp [bothOpen, unknown, throw, throwThe, MonadExceptOf.throw] at h)

/-- `(CHOOSE x : P) = v` and `#`, of a `CHOOSE` over all values that is no point and a `v` written another way, has no
value ref finds. -/
theorem ev_open_eq {w : World} {n : _root_.Nat} {σ : St} {ρ : Env} (hρ : ρ.lookup "$any" = none)
    (hd : w.defs.lookup "$any" = none) (hv : w.vars.contains "$any" = false) {o : _root_.String}
    (ho : o = "=" ∨ o = "#") (hρo : ρ.lookup o = none) (hdo : w.defs.lookup o = none)
    {x : _root_.String} {body v : Expr} (hu : unbindParts? .choose x body = none)
    (hs : (Expr.bind .choose x (.name "$any") body).same v = false) {r : Val} :
    (tie Oracle.exec w n).ev σ ρ (.op o [.bind .choose x (.name "$any") body, v]) ≠ .ok r := by
  intro h
  cases n with
  | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at h
  | succ m =>
    rw [tie_ev] at h
    obtain ⟨v', h', -⟩ := map_ok h
    have hl : (tie Oracle.exec w m).lookup ρ o = none := by rw [lookup_eq, hρo, hdo]; rfl
    have hco : o ∈ coreOps := by rcases ho with rfl | rfl <;> decide
    have hne : ∀ y, operand o ((tie Oracle.exec w m).ev σ ρ (.bind .choose x (.name "$any") body)) ≠ .ok y :=
      fun y e => ev_choose_any_err hρ hd hv hu (operand_ok_iff.1 e)
    simp only [Ctx.eval] at h'
    rcases op_shape (tie Oracle.exec w m) (σ := σ) (args := [.bind .choose x (.name "$any") body, v]) hl hco with
      e1 | ⟨_, _, _, h1, -⟩ | ⟨a, v2, _, h1, e3⟩ | ⟨_, _, h1, -⟩
    · rw [e1] at h'
      obtain ⟨vs, e2, -⟩ := strictOp_ok h'
      simp only [List.mapM_cons, List.mapM_nil, bind, Except.bind, pure, Except.pure] at e2
      rcases ea : operand o ((tie Oracle.exec w m).ev σ ρ (.bind .choose x (.name "$any") body)) with _ | va
      · rw [ea] at e2; cases e2
      · exact hne va ea
    · rcases ho with rfl | rfl <;> exact absurd h1 (by decide)
    · injection h1 with h2 h3
      injection h3 with h4 _
      subst h2; subst h4
      rw [e3] at h'
      simp only [hs, Bool.false_eq_true, ↓reduceIte] at h'
      exact bothOpen_err_left hne (predicate_ok h')
    · rcases h1 with h1 | h1 | h1 <;> rcases ho with rfl | rfl <;> exact absurd h1 (by decide)

/-- `v = (CHOOSE x : P)` and `#`, likewise. -/
theorem ev_open_eq_r {w : World} {n : _root_.Nat} {σ : St} {ρ : Env} (hρ : ρ.lookup "$any" = none)
    (hd : w.defs.lookup "$any" = none) (hv : w.vars.contains "$any" = false) {o : _root_.String}
    (ho : o = "=" ∨ o = "#") (hρo : ρ.lookup o = none) (hdo : w.defs.lookup o = none)
    {x : _root_.String} {body v : Expr} (hu : unbindParts? .choose x body = none)
    (hs : v.same (Expr.bind .choose x (.name "$any") body) = false) {r : Val} :
    (tie Oracle.exec w n).ev σ ρ (.op o [v, .bind .choose x (.name "$any") body]) ≠ .ok r := by
  intro h
  cases n with
  | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at h
  | succ m =>
    rw [tie_ev] at h
    obtain ⟨v', h', -⟩ := map_ok h
    have hl : (tie Oracle.exec w m).lookup ρ o = none := by rw [lookup_eq, hρo, hdo]; rfl
    have hco : o ∈ coreOps := by rcases ho with rfl | rfl <;> decide
    have hne : ∀ y, operand o ((tie Oracle.exec w m).ev σ ρ (.bind .choose x (.name "$any") body)) ≠ .ok y :=
      fun y e => ev_choose_any_err hρ hd hv hu (operand_ok_iff.1 e)
    simp only [Ctx.eval] at h'
    rcases op_shape (tie Oracle.exec w m) (σ := σ) (args := [v, .bind .choose x (.name "$any") body]) hl hco with
      e1 | ⟨_, _, _, h1, -⟩ | ⟨a, v2, _, h1, e3⟩ | ⟨_, _, h1, -⟩
    · rw [e1] at h'
      obtain ⟨vs, e2, -⟩ := strictOp_ok h'
      simp only [List.mapM_cons, List.mapM_nil, bind, Except.bind, pure, Except.pure] at e2
      rcases ea : operand o ((tie Oracle.exec w m).ev σ ρ (.bind .choose x (.name "$any") body)) with _ | va
      · rcases eb : operand o ((tie Oracle.exec w m).ev σ ρ v) with _ | vb <;> rw [eb, ea] at e2 <;> cases e2
      · exact hne va ea
    · rcases ho with rfl | rfl <;> exact absurd h1 (by decide)
    · injection h1 with h2 h3
      injection h3 with h4 _
      subst h2; subst h4
      rw [e3] at h'
      simp only [hs, Bool.false_eq_true, ↓reduceIte] at h'
      exact bothOpen_err_right hne (predicate_ok h')
    · rcases h1 with h1 | h1 | h1 <;> rcases ho with rfl | rfl <;> exact absurd h1 (by decide)

/-- `~ a` of an `a` that has no value has none. -/
theorem ev_open_not {w : World} {n : _root_.Nat} {σ : St} {ρ : Env} (hρo : ρ.lookup "~" = none)
    (hdo : w.defs.lookup "~" = none) {a : Expr} (hn : ∀ v, (tie Oracle.exec w n).ev σ ρ a ≠ .ok v) {r : Val} :
    (tie Oracle.exec w (n + 1)).ev σ ρ (.op "~" [a]) ≠ .ok r := by
  intro h
  rw [tie_ev] at h
  obtain ⟨v', h', -⟩ := map_ok h
  have hl : (tie Oracle.exec w n).lookup ρ "~" = none := by rw [lookup_eq, hρo, hdo]; rfl
  simp only [Ctx.eval] at h'
  rcases op_shape (tie Oracle.exec w n) (σ := σ) (args := [a]) hl (show "~" ∈ coreOps by decide) with
    e1 | ⟨_, _, _, h1, -⟩ | ⟨_, _, h1, -⟩ | ⟨_, _, h1, -⟩
  · rw [e1] at h'
    obtain ⟨vs, e2, -⟩ := strictOp_ok h'
    simp only [List.mapM_cons, List.mapM_nil, bind, Except.bind, pure, Except.pure] at e2
    rcases ea : operand "~" ((tie Oracle.exec w n).ev σ ρ a) with _ | va
    · rw [ea] at e2; cases e2
    · exact hn va (operand_ok_iff.1 ea)
  · exact absurd h1 (by decide)
  · rcases h1 with h1 | h1 <;> exact absurd h1 (by decide)
  · rcases h1 with h1 | h1 | h1 <;> exact absurd h1 (by decide)

/-- A side ref cannot evaluate that TLC does not evaluate either where the other side of a connective decides: the
right side of `\/`, `/\` and `=>`. It is `OpenE`, or `(CHOOSE x : P) = v` and `#` (`ev_open_eq`). -/
inductive OpenR : Expr → Prop
  | mem {a} : OpenE a → OpenR a
  | eq {o x body v} : (o = "=" ∨ o = "#") → unbindParts? .choose x body = none →
      (Expr.bind .choose x (.name "$any") body).same v = false → OpenR (.op o [.bind .choose x (.name "$any") body, v])
  | eqR {o x body v} : (o = "=" ∨ o = "#") → unbindParts? .choose x body = none →
      v.same (Expr.bind .choose x (.name "$any") body) = false → OpenR (.op o [v, .bind .choose x (.name "$any") body])
  | not {a} : OpenR a → OpenR (.op "~" [a])

theorem ev_openR {w : World} {n : _root_.Nat} {σ : St} {ρ : Env} (hρ : ρ.lookup "$any" = none)
    (hd : w.defs.lookup "$any" = none) (hv : w.vars.contains "$any" = false) {a : Expr} (oa : OpenR a)
    (hl : ∀ o, (o = "\\in" ∨ o = "\\notin" ∨ o = "=" ∨ o = "#" ∨ o = "~") → ρ.lookup o = none ∧ w.defs.lookup o = none) :
    ∀ v : Val, (tie Oracle.exec w n).ev σ ρ a ≠ .ok v := by
  induction oa generalizing n with
  | mem oa => exact fun v => ev_open hρ hd hv oa (fun o ho => hl o (by rcases ho with rfl | rfl <;> simp))
  | eq ho hu hs =>
    exact fun v => ev_open_eq hρ hd hv ho (hl _ (by rcases ho with rfl | rfl <;> simp)).1 (hl _ (by rcases ho with rfl | rfl <;> simp)).2 hu hs
  | eqR ho hu hs =>
    exact fun v => ev_open_eq_r hρ hd hv ho (hl _ (by rcases ho with rfl | rfl <;> simp)).1 (hl _ (by rcases ho with rfl | rfl <;> simp)).2 hu hs
  | not _ ih =>
    intro v
    cases n with
    | zero => intro h; simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at h
    | succ m => exact ev_open_not (hl "~" (by simp)).1 (hl "~" (by simp)).2 (fun v' => ih (n := m) v')

theorem lookup_none_split {w : World} {ρ : Env} {x : _root_.String}
    (h : (ρ.lookup x <|> w.defs.lookup x) = none) : ρ.lookup x = none ∧ w.defs.lookup x = none := by
  cases h1 : ρ.lookup x <;> cases h2 : w.defs.lookup x <;> simp_all

end Manyanlib.Ref.Spec.Model
