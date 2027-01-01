import Manyanlib.Ref.Mono
import Manyanlib.Ref.Fast
import Manyanlib.Ref.Unbind

/-!
# A step checked along the part of the action that gave it

Enumeration (`Manyanlib/Ref/Gen.lean`) lists the states an action may allow, and each
is checked by `sem` after. `chk` checks a state along a `Hint` instead,
the disjunct, `\E` member and conjunct that gave it, at a context `low`
below the depth `sem` evaluates at: a part that is `TRUE` there is `TRUE`
at every depth above (`sem_mono`), and `TRUE` decides `\/` and `\E`
whatever the other disjuncts are. So `chk`'s `true` is the action's
(`chk_sound`), and anything else leaves the step to `sem`.
-/
namespace Manyanlib.Ref

theorem tie_lookup (O w n k) : (tie O w n).lookup = (tie O w k).lookup := by
  funext ρ x; unfold Ctx.lookup; rw [tie_w, tie_w]

theorem tie_arg (O w n k) : (tie O w n).arg = (tie O w k).arg := by
  funext ρ e; unfold Ctx.arg; rw [tie_w, tie_w]

/-- Which part of an action gave a state: a side of `\/` or of `[A]_v`,
each side of `/\`, the `i`th member `\E` takes, or anything (`full`). -/
inductive Hint where
  | full
  | left (h : Hint)
  | right (h : Hint)
  | both (a b : Hint)
  | pick (i : Nat) (h : Hint)

/-- `r` is `TRUE`. -/
def sure : M Val → Bool
  | .ok (.bool true) => true
  | _ => false

/-- Whether `e` is surely `TRUE`, checked along `h`, `d` bounding the parts
gone through, each evaluated in `c`, the world's definitions read from `tb`. -/
def chk (c : Ctx) (tb : Std.HashMap String Def) : Nat → St → Env → Expr → Hint → Bool
  | 0, σ, ρ, e, _ => sure (c.ev σ ρ e)
  | d + 1, σ, ρ, e, h => match e, h with
    | .op f args, h => match Ctx.lookupT tb ρ f with
      | some (.op ps body ρ') => ps.length == args.length && chk c tb d σ (ps.zip (args.map (Ctx.argT tb ρ)) ++ ρ') body h
      | some _ => sure (c.ev σ ρ e)
      | none => match f, args, h with
        | "\\/", [a, _], .left h => chk c tb d σ ρ a h
        | "\\/", [_, b], .right h => chk c tb d σ ρ b h
        | "/\\", [a, b], .both ha hb => chk c tb d σ ρ a ha && chk c tb d σ ρ b hb
        | "[A]_", [a, _], .left h => chk c tb d σ ρ a h
        | "IF", [p, a, b], h => match guard (c.ev σ ρ p) with
          | .ok true => chk c tb d σ ρ a h
          | .ok false => chk c tb d σ ρ b h
          | .error _ => false
        | _, _, _ => sure (c.ev σ ρ e)
    | .bind .ex x S body, .pick i h => match c.ev σ ρ S with
      | .ok (.set l) => match l[i]? with
        | some v => chk c tb d σ ((x, .val v) :: ρ) body h
        | none => false
      | _ => false
    | .case arms other, h => match arms.mapM fun (p, _) => guard (c.ev σ ρ p) with
      | .ok gs => match ((arms.zip gs).filter (·.2)).map (·.1.2), other with
        | [], some o => chk c tb d σ ρ o h
        | [a], _ => chk c tb d σ ρ a h
        | _, _ => false
      | .error _ => false
    | .letIn x ps df body, h => chk c tb d σ ((x, if ps.isEmpty then .expr df ρ else .op ps df ρ) :: ρ) body h
    | .name x, h => match Ctx.lookupT tb ρ x with
      | some (.expr df ρ') | some (.op [] df ρ') => chk c tb d σ ρ' df h
      | _ => sure (c.ev σ ρ e)
    | _, _ => sure (c.ev σ ρ e)

theorem sure_eq {r : M Val} (h : sure r = true) : r = .ok (.bool true) := by
  unfold sure at h; split at h <;> first | rfl | cases h

/-- An answer at depth `L` is every deeper one's. -/
theorem ev_up {w L m} (hm : L ≤ m) {σ ρ e v} (h : (tie .exec w L).ev σ ρ e = .ok v) :
    (tie .exec w m).ev σ ρ e = .ok v := by
  have := sem_mono .exec w mono_exec hm σ ρ e
  simp only [sem, h, Refines] at this
  exact this

theorem guard_up {w L m} (hm : L ≤ m) {σ ρ p b} (h : guard ((tie .exec w L).ev σ ρ p) = .ok b) :
    guard ((tie .exec w m).ev σ ρ p) = .ok b := by
  have h1 := soft_ok h
  cases hp : (tie .exec w L).ev σ ρ p with
  | error => rw [hp] at h1; cases h1
  | ok v => unfold guard at h ⊢; rw [ev_up hm hp, ← hp]; exact h

theorem guards_up {w L m} (hm : L ≤ m) {σ ρ} : ∀ {arms : List (Expr × Expr)} {gs},
    arms.mapM (fun (p, _) => guard ((tie .exec w L).ev σ ρ p)) = .ok gs →
    arms.mapM (fun (p, _) => guard ((tie .exec w m).ev σ ρ p)) = .ok gs
  | [], _, h => h
  | (p, a) :: arms, gs, h => by
    simp only [List.mapM_cons] at h ⊢
    cases hg : guard ((tie .exec w L).ev σ ρ p) with
    | error => rw [hg] at h; cases h
    | ok b =>
      rw [hg] at h
      cases hr : arms.mapM (fun (p, _) => guard ((tie .exec w L).ev σ ρ p)) with
      | error => rw [hr] at h; cases h
      | ok r =>
        rw [hr] at h
        rw [guard_up hm hg, guards_up hm hr]
        exact h

/-- `TRUE` at depth `m + 1` where `m`'s evaluation of `e` is. -/
theorem ev_succ_true {O w m σ ρ e} (h : (tie O w m).eval σ ρ e = .ok (.bool true)) :
    (tie O w (m + 1)).ev σ ρ e = .ok (.bool true) := by
  show Val.canon <$> (tie O w m).eval σ ρ e = _
  rw [h]; simp only [Functor.map, Except.map]; unfold Val.canon; rfl

theorem or_left {y : M Bool} : connective "\\/" (.ok true) y = .ok true := rfl

theorem or_right {x : M Bool} : connective "\\/" x (.ok true) = .ok true := by
  rcases x with (_ | _ | _) | (_ | _) <;> rfl

theorem and_both : connective "/\\" (.ok true) (.ok true) = .ok true := rfl

theorem asBool_true : (Except.ok (Val.bool true) >>= asBool : M Bool) = .ok true := rfl

/-- `chk`'s `true` is `TRUE` at every depth `d` above `low`'s. -/
theorem chk_sound {w L tb} (ht : (tie .exec w L).Table tb) :
    ∀ d σ ρ e h, chk (tie .exec w L) tb d σ ρ e h = true →
      ∀ m, L + d ≤ m → (tie .exec w m).ev σ ρ e = .ok (.bool true) := by
  have hl : ∀ m, Ctx.lookupT tb = (tie .exec w m).lookup := fun m =>
    funext fun ρ => funext fun x => by rw [Ctx.lookupT_eq _ ht, tie_lookup]
  have ha : ∀ m, Ctx.argT tb = (tie .exec w m).arg := fun m =>
    funext fun ρ => by rw [Ctx.argT_eq _ ht, tie_arg]
  have leaf : ∀ {d σ ρ e} m, L + d ≤ m → sure ((tie .exec w L).ev σ ρ e) = true →
      (tie .exec w m).ev σ ρ e = .ok (.bool true) := fun m hm h =>
    ev_up (by omega) (sure_eq h)
  intro d
  induction d with
  | zero => intro σ ρ e h hc m hm; exact leaf m hm hc
  | succ d ih =>
  intro σ ρ e h hc m hm
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hm' : L + d ≤ m := by omega
  unfold chk at hc
  have lf : sure ((tie .exec w L).ev σ ρ e) = true → _ := leaf (m + 1) hm
  split at hc
  · next hh f args =>
    split at hc
    · next ps body ρ' hf =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      apply ev_succ_true
      show (tie .exec w m).op σ ρ f args = _
      unfold Ctx.op
      rw [← hl m, hf, ← ha m]
      simp only [hc.1, bne_self_eq_false, Bool.false_eq_true, ite_false]
      exact ih _ _ _ _ hc.2 m hm'
    · exact lf hc
    · next hf =>
      have bin : ∀ {a b} (o : String) (r : M Bool),
          (tie .exec w m).op σ ρ o [a, b] = Val.bool <$> r → r = .ok true →
          (tie .exec w (m + 1)).ev σ ρ (.op o [a, b]) = .ok (.bool true) := by
        intro a b o r e hr; apply ev_succ_true; show (tie .exec w m).op σ ρ o [a, b] = _; rw [e, hr]; rfl
      have op : ∀ {o args}, Ctx.lookupT tb ρ o = none → (tie .exec w m).op σ ρ o args = _ := fun hf => by
        unfold Ctx.op; rw [← hl m, hf]
      split at hc
      · next a b h' =>
        refine bin _ _ (op hf) ?_
        simp only [ih _ _ _ _ hc m hm', asBool_true, or_left]
      · next a b h' =>
        refine bin _ _ (op hf) ?_
        simp only [ih _ _ _ _ hc m hm', asBool_true, or_right]
      · next a b ha' hb' =>
        simp only [Bool.and_eq_true] at hc
        refine bin _ _ (op hf) ?_
        simp only [ih _ _ _ _ hc.1 m hm', ih _ _ _ _ hc.2 m hm', asBool_true, and_both]
      · next a b h' =>
        refine bin _ _ (op hf) ?_
        simp only [ih _ _ _ _ hc m hm', asBool_true, or_left]
      · next h' p a b =>
        apply ev_succ_true
        show (tie .exec w m).op σ ρ "IF" [p, a, b] = _
        rw [op hf]
        dsimp only
        simp only [beq_self_eq_true, ite_true]
        split at hc
        · next hg =>
          rw [guard_up (show L ≤ m by omega) hg]
          simp only [bind, Except.bind]
          exact ih _ _ _ _ hc m hm'
        · next hg =>
          rw [guard_up (show L ≤ m by omega) hg]
          simp only [bind, Except.bind, Bool.false_eq_true, ite_false]
          exact ih _ _ _ _ hc m hm'
        · cases hc
      · exact lf hc
  · next x S body i h' =>
    split at hc
    · next l hS =>
      split at hc
      · next v hv =>
        apply ev_succ_true
        have hS' := ev_up (show L ≤ m by omega) hS
        simp only [Ctx.eval, tie_unbind_of_ev_ok hS']
        show (do (tie .exec w m).binder σ ρ .ex x (← (tie .exec w m).ev σ ρ S >>= (tie .exec w m).force) body) = _
        rw [hS']
        simp only [bind, Except.bind, Ctx.force, Ctx.binder, pure, Except.pure]
        rw [Ctx.anyOf_of_mem_true (List.mem_map.2 ⟨v, List.mem_of_getElem? hv, by
          rw [ih _ _ _ _ hc m hm']; rfl⟩)]
        rfl
      · cases hc
    · cases hc
  · next h' arms other =>
    split at hc
    · next gs hgs =>
      apply ev_succ_true
      show (tie .exec w m).eval σ ρ (.case arms other) = _
      simp only [Ctx.eval]
      rw [guards_up (show L ≤ m by omega) hgs]
      simp only [bind, Except.bind]
      split at hc
      · next o ht' => rw [ht']; exact ih _ _ _ _ hc m hm'
      · next a ht' => rw [ht']; exact ih _ _ _ _ hc m hm'
      · cases hc
    · cases hc
  · next h' x ps df body =>
    apply ev_succ_true
    exact ih _ _ _ _ hc m hm'
  · next h' x =>
    split at hc
    · next df ρ' hx =>
      apply ev_succ_true
      show (tie .exec w m).eval σ ρ (.name x) = _
      simp only [Ctx.eval]; rw [← hl m, hx]; exact ih _ _ _ _ hc m hm'
    · next df ρ' hx =>
      apply ev_succ_true
      show (tie .exec w m).eval σ ρ (.name x) = _
      simp only [Ctx.eval]; rw [← hl m, hx]; exact ih _ _ _ _ hc m hm'
    · exact lf hc
  · exact lf hc

/-- Where `chk` checks the steps of a model whose context is `c`: a
context `depth` levels at least below `c`'s, and its definitions in a table. -/
structure Guide (c : Ctx) where
  low : Ctx
  depth : Nat
  tb : Std.HashMap String Def
  ok : ∃ w L N, c = tie .exec w N ∧ low = tie .exec w L ∧ L + depth ≤ N ∧ low.Table tb

/-- `c` itself, which `chk` goes through no part in. -/
def Guide.top (w : World) (n : Nat) : Guide (tie .exec w n) :=
  ⟨tie .exec w n, 0, table w.defs, w, n, n, rfl, rfl, Nat.le_refl _, fun x => by rw [table_get, tie_w]⟩

/-- `chk`'s `true` is `TRUE` in `c`. -/
theorem Guide.sound {c} (g : Guide c) {σ ρ e h} (hc : chk g.low g.tb g.depth σ ρ e h = true) :
    c.ev σ ρ e = .ok (.bool true) := by
  obtain ⟨w, L, N, rfl, hl, hN, ht⟩ := g.ok
  rw [hl] at hc ht
  exact chk_sound ht _ _ _ _ _ hc N hN

end Manyanlib.Ref
