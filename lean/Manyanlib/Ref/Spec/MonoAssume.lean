import Manyanlib.Ref.Spec.Decide
import Manyanlib.Ref.Spec.Monotone

/-!
# Assumptions of recursive sets that only grow

`R(n) == {x \in Nat : x = n \/ x \in R(n + 1)}` has no finite expansion
that fixes it, so `Den.knotFn` takes a function the definition gives
back (`Mono.exists`), and `3 \in R(0)` holds in every model if `ref`
finds the assumption TRUE after expanding `R` finitely often with the
set it leaves out taken as empty (`unfoldA`): what a finite evaluation
finds true is true of every fixed point (`mono_assume`).
-/
namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref

theorem not_mentions_of {x : _root_.String} {e : Expr} (h : (!mentions? x e) = true) : ¬ Mentions x e :=
  fun hm => by simp [mentions?_complete hm] at h

theorem pos?_sound {x : _root_.String} {av : List _root_.String} : ∀ {e : Expr}, pos? x av e = true → Pos x av e
  | .op o [a, b], h => by
    unfold pos? at h
    by_cases hm : (!mentions? x (.op o [a, b])) = true
    · exact .free (not_mentions_of hm)
    · simp only [hm, Bool.false_or] at h
      by_cases hc : (o == "/\\" || o == "\\/") = true
      · simp only [hc, ↓reduceIte, Bool.and_eq_true] at h
        rcases Bool.or_eq_true_iff.1 hc with hc | hc
        · obtain rfl := beq_iff_eq.1 hc
          exact .and (pos?_sound h.1) (pos?_sound h.2)
        · obtain rfl := beq_iff_eq.1 hc
          exact .or (pos?_sound h.1) (pos?_sound h.2)
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hi : (o == "\\in") = true
        · simp only [hi, ↓reduceIte] at h
          obtain rfl := beq_iff_eq.1 hi
          match b, h with
          | .op x' args, h =>
            simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
            obtain ⟨⟨rfl, h1⟩, h2⟩ := h
            exact .mem (not_mentions_of h1) fun c hc => not_mentions_of (h2 c hc)
          | .bool _, h | .int _, h | .str _, h | .name _, h | .bind .., h | .lambda .., h | .record _, h
          | .recordSet _, h | .except .., h | .letIn .., h | .case .., h => simp at h
        · simp [hi] at h
  | .bind .ex y s b, h => by
    unfold pos? at h
    by_cases hm : (!mentions? x (.bind .ex y s b)) = true
    · exact .free (not_mentions_of hm)
    · simp only [hm, Bool.false_or, Bool.and_eq_true, decide_eq_false_iff_not, bne_iff_ne, ne_eq,
        Bool.not_eq_true'] at h
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
      exact .ex h1 h2 h3 (not_mentions_of (by simp [h4])) (pos?_sound h5)
  | .op o [], h | .op o [_], h | .op o (_ :: _ :: _ :: _), h => .free (not_mentions_of (by simpa [pos?] using h))
  | .bool _, h | .int _, h | .str _, h | .name _, h | .lambda .., h | .record _, h | .recordSet _, h
  | .except .., h | .letIn .., h | .case .., h => .free (not_mentions_of (by simpa [pos?] using h))
  | .bind .all .., h | .bind .choose .., h | .bind .filter .., h | .bind .map .., h | .bind .fcn .., h
  | .bind .recfcn .., h | .bind .select .., h => .free (not_mentions_of (by simpa [pos?] using h))
termination_by e => sizeOf e
decreasing_by all_goals (simp_wf; omega)

theorem unf?_sound {x Q z y : _root_.String} {ps : List _root_.String} {S p : Expr}
    (h : unf? x Q z y ps S p = true) : Unf x Q z y ps S p := by
  simp only [unf?, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.all_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩ := h
  exact ⟨h1, h2, fun q hq => by simpa using h3 q hq, h4, h5, not_mentions_of (by simp [h6]),
    not_mentions_of (by simp [h7]), pos?_sound h8, h9, h10, h11, h12, h13, not_mentions_of (by simp [h14]),
    not_mentions_of (by simp [h15]), not_mentions_of (by simp [h16])⟩

theorem posOps_reserved : ∀ o ∈ posOps, o ∈ reserved := by
  intro o ho
  simp only [posOps, List.mem_cons, List.not_mem_nil, or_false] at ho
  simp only [reserved, List.mem_cons, List.mem_append, coreOps]
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem posOps_not_prelude : ∀ o ∈ posOps, o ∉ prelude.map (·.1) := by decide

/-- Whether `q` is a definition `x(ps) == {y \in S : p}` the assumption `a`
uses, and of the kind `Unf` asks for, `x ++ "!1"` and `x ++ "!2"` fresh. -/
def unfCand? (a : Expr) : _root_.String × List _root_.String × Expr → Bool
  | (x, ps, .bind .filter y S p) =>
    !ps.isEmpty && mentions? x a && unf? x (x ++ "!1") (x ++ "!2") y ps S p &&
      pos? x [x ++ "!1", x ++ "!2"] a && !mentions? (x ++ "!1") a && !mentions? (x ++ "!2") a
  | _ => false

universe u in
/-- Where `ref model` finds an assumption's expansion TRUE, `x` a recursive
set `x(ps) == {y \in S : p}` that only grows (`Unf`) and the assumption
using it only positively, of such a module and configuration, the
assumption holds in every model of TLAPS's axioms where the constants are
as `ref` has them: `x` is a fixed point there (`Mono.exists`, `scopeRec_fix`),
and what `ref` finds of its expansion is true of every one
(`mono_assume`). -/
theorem model_assume_holds_unfold {m : Module} {cfg : Config} (h3 : cfg.rows = [])
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)
      (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hlat : laterOk? (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) = true)
    {x y : _root_.String} {ps : List _root_.String} {S' p a : Expr}
    (hmem : (x, ps, Expr.bind .filter y S' p) ∈ reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order)
    (hc : unfCand? a (x, ps, Expr.bind .filter y S' p) = true) {k : _root_.Nat}
    (ha : core? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs
      (unfoldA x (x ++ "!1") (x ++ "!2") y ps S' p a k) = true)
    {n : _root_.Nat}
    (ev : ((tie Oracle.exec w n).ev .empty [] (unfoldA x (x ++ "!1") (x ++ "!2") y ps S' p a k) >>= asBool) = .ok true) :
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      M.holds (M.sem (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length))
        (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) a (M.moment ι [] [])) := by
  intro V M hM ι hι
  simp only [unfCand?, Bool.and_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨⟨⟨hps, -⟩, hu⟩, hpa⟩, hQa⟩, hza⟩ := hc
  have H := model_assume_holds h3 hsub hw hord hok ha ev V M hM ι hι
  have hd := H.2 rfl
  have mo := modOk?_sound hok
  have hl := laterOk?_sound hlat
  refine mono_assume hM hl mo.hn (fun q hq ho => (mo.hr q hq).1 (posOps_reserved _ ho)) ?_ hmem (unf?_sound hu)
    (by simpa using hps) (pos?_sound hpa) (not_mentions_of (by simp [hQa])) (not_mentions_of (by simp [hza])) k _ hd
  intro o ho
  have : (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)).lookup o = none :=
    mf_lookup_none fun hm => by
      simp only [constScope, List.map_map] at hm
      obtain ⟨p', hp', e⟩ := List.mem_map.1 hm
      have e' : p'.1 = o := e
      exact (mo.hΓ p' hp').1 (e' ▸ posOps_reserved o ho)
  rw [mf_append_none this]
  exact M.preludeScope_none (posOps_not_prelude o ho)

section Fails
universe u
variable {U : Type u} {M : Model U}

/-- The claim `a'` that `a` denies: `a` is `~ a'`, or `t \notin r` of `a'` `t \in r`. -/
def dual? : Expr → Option Expr
  | .op "~" [a] => some a
  | .op "\\notin" [t, r] => some (.op "\\in" [t, r])
  | _ => none

/-- Whether `q` is a definition `x(ps) == {y \in S : p}` that the claim `a` denies uses, as `unfCand?`
asks of a claim it makes. -/
def unfCandF? (a : Expr) (q : _root_.String × List _root_.String × Expr) : Bool :=
  match dual? a with
  | some a' => unfCand? a' q
  | none => false

/-- Where an assumption denies a claim that holds in every fixed point of `x`, a recursive set that
only grows, the assumption fails there: the claim is `a'` of `x` used only positively, and holds in
every fixed point where its expansion holds (`mono_assume`, the lower bound `Pos.mono` gives; no
fixed point need be the least). -/
theorem mono_assume_fails (h : M.Axioms) {κ : Scope U} {defs : List (_root_.String × List _root_.String × Expr)}
    (hl : ∀ pre q post, defs = pre ++ q :: post → (∀ y ∈ post.map (·.1), ¬ Mentions y q.2.2) ∧
      (q.2.1 = [] → ¬ Mentions q.1 q.2.2))
    (hn : (defs.map (·.1)).Nodup) (hnames : ∀ q ∈ defs, q.1 ∉ posOps) (hκ : Clean κ)
    {x Q z y : _root_.String} {ps S p} (hq : (x, ps, Expr.bind .filter y S p) ∈ defs) (u : Unf x Q z y ps S p)
    (hps : ps ≠ []) {a a' : Expr} (hd : dual? a = some a') (pa : Pos x [Q, z] a') (haQ : ¬ Mentions Q a')
    (haz : ¬ Mentions z a') (n : _root_.Nat) (m : Moment U)
    (hu : M.holds (M.den (M.scopeRec κ defs) (unfoldA x Q z y ps S p a' n) m)) :
    ¬ M.holds (M.den (M.scopeRec κ defs) a m) := by
  have H := mono_assume h hl hn hnames hκ hq u hps pa haQ haz n m hu
  obtain ⟨-, -, hc, -⟩ := scopeRec_fix h hl hn hnames hκ hq u.mono hps
  unfold dual? at hd
  split at hd
  · cases hd
    rw [mf_den_conn1 (hc "~" (by simp [posOps])) _ (by decide)]
    exact fun hh => holds_not.1 hh H
  · cases hd
    rw [mf_den_conn (hc "\\notin" (by simp [posOps])) _ _ (by decide)]
    rw [mf_den_conn (hc "\\in" (by simp [posOps])) _ _ (by decide)] at H
    exact fun hh => (holds_not (A := M.mem _ _)).1 hh H
  · cases hd

end Fails

universe u in
/-- Where `ref model` finds the expansion of the claim an assumption denies TRUE, `x` a recursive set
`x(ps) == {y \in S : p}` that only grows (`Unf`) and the claim using it only positively, of such a module and
configuration, the assumption fails in every model of TLAPS's axioms where the constants are as `ref`
has them: the claim holds of every fixed point of `x`, though the fixed point is not unique
(`R(n) == {x \in Nat : x = n \/ x \in R(n + 1)}` is solved by `Nat` and by `{x \in Nat : x >= n}`), by the lower
bound its expansion gives (`mono_assume_fails`). -/
theorem model_assume_fails_unfold {m : Module} {cfg : Config} (h3 : cfg.rows = [])
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)
      (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hlat : laterOk? (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) = true)
    {x y : _root_.String} {ps : List _root_.String} {S' p a a' : Expr} (hd : dual? a = some a')
    (hmem : (x, ps, Expr.bind .filter y S' p) ∈ reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order)
    (hc : unfCand? a' (x, ps, Expr.bind .filter y S' p) = true) {k : _root_.Nat}
    (ha : core? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs
      (unfoldA x (x ++ "!1") (x ++ "!2") y ps S' p a' k) = true)
    {n : _root_.Nat}
    (ev : ((tie Oracle.exec w n).ev .empty [] (unfoldA x (x ++ "!1") (x ++ "!2") y ps S' p a' k) >>= asBool) = .ok true) :
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      ¬ M.holds (M.sem (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length))
        (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) a (M.moment ι [] [])) := by
  intro V M hM ι hι
  simp only [unfCand?, Bool.and_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨⟨⟨hps, -⟩, hu⟩, hpa⟩, hQa⟩, hza⟩ := hc
  have H := model_assume_holds h3 hsub hw hord hok ha ev V M hM ι hι
  have hd' := H.2 rfl
  have mo := modOk?_sound hok
  have hl := laterOk?_sound hlat
  refine mono_assume_fails hM hl mo.hn (fun q hq ho => (mo.hr q hq).1 (posOps_reserved _ ho)) ?_ hmem (unf?_sound hu)
    (by simpa using hps) hd (pos?_sound hpa) (not_mentions_of (by simp [hQa])) (not_mentions_of (by simp [hza])) k _ hd'
  intro o ho
  have : (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)).lookup o = none :=
    mf_lookup_none fun hm => by
      simp only [constScope, List.map_map] at hm
      obtain ⟨p', hp', e⟩ := List.mem_map.1 hm
      have e' : p'.1 = o := e
      exact (mo.hΓ p' hp').1 (e' ▸ posOps_reserved o ho)
  rw [mf_append_none this]
  exact M.preludeScope_none (posOps_not_prelude o ho)

/-- Whether `r` is `.ok true`. -/
def okTrue? {ε : Type _} : Except ε Bool → Bool
  | .ok true => true
  | _ => false

theorem okTrue?_eq {ε : Type _} {r : Except ε Bool} (h : okTrue? r = true) : r = .ok true := by
  cases r with
  | error e => simp [okTrue?] at h
  | ok b => cases b <;> simp [okTrue?] at h ⊢

end Manyanlib.Ref.Spec.Model
