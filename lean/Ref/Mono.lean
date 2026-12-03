import Ref.Sound

/-!
# Answers do not change with depth

`sem O w n` evaluates at most `n` deep and is `unknown` deeper. A deeper
evaluation answers where a shallower one did not, but where the
shallower one answers it answers alike: the same value, or `undef` again
(`sem_mono`). So the definition is one, whatever the depth: the answer of
any depth that answers. The proof follows the evaluator one level at a
time, as `Ref/Sound.lean` does, with `Refines` for `Agree`: the oracles
answer a question only where nothing it depends on is `unknown`
(`mono_classical`).
-/
namespace Ref

/-- `b` answers as `a` does, where `a` answers: the same value, or
`undef` where `a` is; where `a` is `unknown`, anything. -/
def Refines {α} : M α → M α → Prop
  | .ok x, b => b = .ok x
  | .error (.undef _), b => ∃ why, b = .error (.undef why)
  | .error (.unknown _), _ => True

namespace Refines

theorem refl {α} : ∀ {a : M α}, Refines a a
  | .ok _ => rfl
  | .error (.undef _) => ⟨_, rfl⟩
  | .error (.unknown _) => trivial

theorem unknown {α} {why} {b : M α} : Refines (.error (.unknown why)) b := trivial

theorem undef {α} {why why'} : Refines (.error (.undef why) : M α) (.error (.undef why')) := ⟨_, rfl⟩

/-- Where `a` answers, `b` has the same values. -/
theorem ok_iff {α} {a b : M α} (h : Refines a b) (k : known a) (x) : a = .ok x ↔ b = .ok x := by
  rcases a with (_ | _) | _
  · obtain ⟨_, rfl⟩ := h; simp
  · exact absurd rfl (k _)
  · cases h; simp

theorem known {α} {a b : M α} (h : Refines a b) (k : Ref.known a) : Ref.known b := by
  rcases a with (_ | _) | _
  · obtain ⟨_, rfl⟩ := h; intro _; simp
  · exact absurd rfl (k _)
  · cases h; intro _; simp

theorem bind {α β} {a b : M α} {f g : α → M β} (h : Refines a b) (hf : ∀ x, Refines (f x) (g x)) :
    Refines (a >>= f) (b >>= g) := by
  rcases a with (_ | _) | x
  · obtain ⟨_, rfl⟩ := h; exact undef
  · exact unknown
  · cases h; exact hf x

theorem map {α β} {a b : M α} (f : α → β) (h : Refines a b) : Refines (f <$> a) (f <$> b) := by
  have : ∀ (c : M α), f <$> c = c >>= fun x => pure (f x) := fun c => by cases c <;> rfl
  rw [this, this]
  exact bind h fun _ => refl

theorem ite {α} {p : Prop} [Decidable p] {a b c d : M α} (h1 : Refines a b) (h2 : Refines c d) :
    Refines (if p then a else c) (if p then b else d) := by
  split <;> assumption

/-- A question asked of `b` only where it is asked of `a`. -/
theorem ite_iff {α} {p q : Prop} [Decidable p] [Decidable q] (e : p ↔ q) {a b c d : M α}
    (h1 : Refines a b) (h2 : Refines c d) : Refines (if p then a else c) (if q then b else d) := by
  by_cases hp : p
  · rw [ite_eq_left hp, ite_eq_left (e.1 hp)]; exact h1
  · rw [ite_eq_right hp, ite_eq_right (mt e.2 hp)]; exact h2

/-- `a` answers only where its guard holds, and then so does `b`'s. -/
theorem guard {α} {p q : Prop} [Decidable p] [Decidable q] (e : p → q) {a b d : M α} {why}
    (h : p → Refines a b) : Refines (if p then a else .error (.unknown why)) (if q then b else d) := by
  by_cases hp : p
  · rw [ite_eq_left hp, ite_eq_left (e hp)]; exact h hp
  · rw [ite_eq_right hp]; exact unknown

theorem decide {p q : Prop} [Decidable p] [Decidable q] (e : p ↔ q) :
    Refines (pure (decide p) : M Bool) (pure (decide q)) := by
  show Except.ok _ = Except.ok _
  rw [decide_eq_decide.2 e]

theorem mapM {α β} {f g : α → M β} : ∀ {l : List α}, (∀ x ∈ l, Refines (f x) (g x)) →
    Refines (l.mapM f) (l.mapM g)
  | [], _ => refl
  | x :: l, h => by
    simp only [List.mapM_cons]
    exact bind (h x (.head _)) fun u => bind (mapM fun y hy => h y (.tail _ hy)) fun _ => refl

theorem foldlM {α β} {f g : β → α → M β} : ∀ {l : List α} {init : β},
    (∀ acc, ∀ x ∈ l, Refines (f acc x) (g acc x)) → Refines (l.foldlM f init) (l.foldlM g init)
  | [], _, _ => refl
  | x :: l, _, h => by
    simp only [List.foldlM_cons]
    exact bind (h _ x (.head _)) fun _ => foldlM fun acc y hy => h acc y (.tail _ hy)

theorem filterAuxM {α} {p q : α → M Bool} : ∀ {l acc : List α}, (∀ x ∈ l, Refines (p x) (q x)) →
    Refines (List.filterAuxM p l acc) (List.filterAuxM q l acc)
  | [], _, _ => refl
  | x :: l, _, h => by
    simp only [List.filterAuxM]
    exact bind (h x (.head _)) fun _ => filterAuxM fun y hy => h y (.tail _ hy)

theorem filterM {α} {p q : α → M Bool} {l : List α} (h : ∀ x ∈ l, Refines (p x) (q x)) :
    Refines (l.filterM p) (l.filterM q) := by
  simp only [List.filterM]
  exact bind (filterAuxM h) fun _ => refl

theorem anyStep {a b r1 r2 : M Bool} (hab : Refines a b) (hr : Refines r1 r2) :
    Refines (Agree.anyStep a r1) (Agree.anyStep b r2) := by
  rcases a with (_ | _) | ⟨_ | _⟩ <;> rcases b with (_ | _) | ⟨_ | _⟩ <;>
    rcases r1 with (_ | _) | ⟨_ | _⟩ <;> rcases r2 with (_ | _) | ⟨_ | _⟩ <;>
    simp_all [Refines, Agree.anyStep]

theorem anyOf : ∀ {l1 l2 : List (M Bool)}, Pointwise Refines l1 l2 → Refines (Ref.anyOf l1) (Ref.anyOf l2)
  | [], [], _ => refl
  | _ :: _, _ :: _, .cons hab hl => by
    rw [Agree.anyOf_cons, Agree.anyOf_cons]; exact anyStep hab (anyOf hl)

theorem forall₂_map {α} {f g : α → M Bool} : ∀ {l : List α}, (∀ x ∈ l, Refines (f x) (g x)) →
    Pointwise Refines (l.map f) (l.map g)
  | [], _ => .nil
  | x :: _, h => .cons (h x (.head _)) (forall₂_map fun y hy => h y (.tail _ hy))

theorem pointwise_append : ∀ {a1 a2 b1 b2 : List (M Bool)}, Pointwise Refines a1 a2 →
    Pointwise Refines b1 b2 → Pointwise Refines (a1 ++ b1) (a2 ++ b2)
  | _, _, _, _, .nil, hb => hb
  | _, _, _, _, .cons h t, hb => .cons h (pointwise_append t hb)

theorem not {a b : M Bool} (h : Refines a b) : Refines ((! ·) <$> a) ((! ·) <$> b) := map _ h

theorem allOf {l1 l2 : List (M Bool)} (h : Pointwise Refines l1 l2) : Refines (Ref.allOf l1) (Ref.allOf l2) := by
  unfold Ref.allOf
  apply not; apply anyOf
  induction h with
  | nil => exact .nil
  | cons hab _ ih => exact .cons (not hab) ih

theorem strictAll {l1 l2 : List (M Bool)} (h : Pointwise Refines l1 l2) :
    Refines (Ref.strictAll l1) (Ref.strictAll l2) := by
  unfold Ref.strictAll
  refine bind ?_ fun _ => refl
  induction h with
  | nil => exact refl
  | cons hab _ ih =>
    simp only [List.mapM_cons]
    exact bind hab fun _ => bind ih fun _ => refl

theorem trans {α} {a b c : M α} (h1 : Refines a b) (h2 : Refines b c) : Refines a c := by
  rcases a with (_ | _) | _
  · obtain ⟨_, rfl⟩ := h1; exact h2
  · exact unknown
  · cases h1; exact h2

end Refines

/-- Two oracles answer alike, where the first answers, of questions
whose answers the second's refine. -/
structure OMono (O1 O2 : Oracle) : Prop where
  all : ∀ m1 m2 p1 p2, (∀ v, Refines (m1 v) (m2 v)) → (∀ v, Refines (p1 v) (p2 v)) →
    Refines (O1.all m1 p1) (O2.all m2 p2)
  same : ∀ a1 a2 b1 b2, (∀ v, Refines (a1 v) (a2 v)) → (∀ v, Refines (b1 v) (b2 v)) →
    Refines (O1.same a1 b1) (O2.same a2 b2)
  finite : ∀ e1 e2 m1 m2, (∀ u v, Refines (e1 u v) (e2 u v)) → (∀ v, Refines (m1 v) (m2 v)) →
    Refines (O1.finite e1 m1) (O2.finite e2 m2)
  card : ∀ e1 e2 m1 m2, (∀ u v, Refines (e1 u v) (e2 u v)) → (∀ v, Refines (m1 v) (m2 v)) →
    Refines (O1.card e1 m1) (O2.card e2 m2)
  choose : ∀ s1 s2 h, (∀ v, Refines (s1 v) (s2 v)) → Refines (O1.choose s1 h) (O2.choose s2 h)
  apart : ∀ why, Refines (O1.apart why) (O2.apart why)

theorem mono_exec : OMono Oracle.exec Oracle.exec where
  all _ _ _ _ _ _ := Refines.unknown
  same _ _ _ _ _ _ := Refines.unknown
  finite _ _ _ _ _ _ := Refines.unknown
  card _ _ _ _ _ _ := Refines.unknown
  choose _ _ _ _ := Refines.refl
  apart _ := Refines.refl

section
variable {χ : (Val → Prop) → Val}
open Classical

theorem decided_of {m1 m2 : Val → M Bool} (hm : ∀ v, Refines (m1 v) (m2 v)) (d : decided m1) : decided m2 :=
  fun v => (hm v).known (d v)

theorem decidedOn_of {e1 e2 : Val → Val → M Bool} {m1 m2 : Val → M Bool} (he : ∀ u v, Refines (e1 u v) (e2 u v))
    (hm : ∀ v, Refines (m1 v) (m2 v)) (d : decided m1) (k : decidedOn e1 m1) : decidedOn e2 m2 :=
  fun v w hv hw => (he v w).known (k v w (((hm v).ok_iff (d v) true).2 hv) (((hm w).ok_iff (d w) true).2 hw))

/-- The classical oracle answers alike at every depth where it answers. -/
theorem mono_classical (χ) : OMono (Oracle.classical χ) (Oracle.classical χ) where
  all m1 m2 p1 p2 hm hp := by
    simp only [Oracle.classical]
    apply Refines.guard fun ⟨d, k⟩ =>
      ⟨decided_of hm d, fun v hv => (hp v).known (k v (((hm v).ok_iff (d v) true).2 hv))⟩
    rintro ⟨d, k⟩
    have em v : m1 v = .ok true ↔ m2 v = .ok true := (hm v).ok_iff (d v) true
    have ep v (hv : m1 v = .ok true) x : p1 v = .ok x ↔ p2 v = .ok x := (hp v).ok_iff (k v hv) x
    apply Refines.ite_iff
    · exact forall_congr' fun v => imp_congr_ctx (em v) fun hv => by
        rw [ep v ((em v).2 hv), ep v ((em v).2 hv)]
    · exact Refines.decide (forall_congr' fun v => imp_congr_ctx (em v) fun hv => ep v ((em v).2 hv) true)
    · exact Refines.undef
  same a1 a2 b1 b2 ha hb := by
    simp only [Oracle.classical]
    apply Refines.guard fun ⟨da, db⟩ => ⟨decided_of ha da, decided_of hb db⟩
    rintro ⟨da, db⟩
    exact Refines.decide (forall_congr' fun v =>
      iff_congr ((ha v).ok_iff (da v) true) ((hb v).ok_iff (db v) true))
  finite e1 e2 m1 m2 he hm := by
    simp only [Oracle.classical]
    apply Refines.guard fun ⟨d, k⟩ => ⟨decided_of hm d, decidedOn_of he hm d k⟩
    rintro ⟨d, k⟩
    have em v : m1 v = .ok true ↔ m2 v = .ok true := (hm v).ok_iff (d v) true
    have ee v w (hv : m1 v = .ok true) (hw : m1 w = .ok true) x : e1 v w = .ok x ↔ e2 v w = .ok x :=
      (he v w).ok_iff (k v w hv hw) x
    apply Refines.decide
    constructor
    · rintro ⟨l, hl, hc⟩
      refine ⟨l, fun w hw => (em w).1 (hl w hw), fun v hv => ?_⟩
      obtain ⟨w, hw, e⟩ := hc v ((em v).2 hv)
      exact ⟨w, hw, (ee v w ((em v).2 hv) (hl w hw) true).1 e⟩
    · rintro ⟨l, hl, hc⟩
      have hl' w (hw : w ∈ l) := (em w).2 (hl w hw)
      refine ⟨l, hl', fun v hv => ?_⟩
      obtain ⟨w, hw, e⟩ := hc v ((em v).1 hv)
      exact ⟨w, hw, (ee v w hv (hl' w hw) true).2 e⟩
  card e1 e2 m1 m2 he hm := by
    simp only [Oracle.classical]
    apply Refines.guard fun ⟨d, k⟩ => ⟨decided_of hm d, decidedOn_of he hm d k⟩
    rintro ⟨d, k⟩
    have em v : m1 v = .ok true ↔ m2 v = .ok true := (hm v).ok_iff (d v) true
    have ee v w (hv : m1 v = .ok true) (hw : m1 w = .ok true) x : e1 v w = .ok x ↔ e2 v w = .ok x :=
      (he v w).ok_iff (k v w hv hw) x
    have hc : Counts e1 m1 = Counts e2 m2 := by
      funext n; apply propext
      constructor
      · rintro ⟨l, hn, hl, hc, hp⟩
        refine ⟨l, hn, fun w hw => (em w).1 (hl w hw), fun v hv => ?_,
          List.Pairwise.imp_of_mem (fun ha hb e => (ee _ _ (hl _ ha) (hl _ hb) false).1 e) hp⟩
        obtain ⟨w, hw, e⟩ := hc v ((em v).2 hv)
        exact ⟨w, hw, (ee v w ((em v).2 hv) (hl w hw) true).1 e⟩
      · rintro ⟨l, hn, hl, hc, hp⟩
        have hl' w (hw : w ∈ l) := (em w).2 (hl w hw)
        refine ⟨l, hn, hl', fun v hv => ?_,
          List.Pairwise.imp_of_mem (fun ha hb e => (ee _ _ (hl' _ ha) (hl' _ hb) false).2 e) hp⟩
        obtain ⟨w, hw, e⟩ := hc v ((em v).1 hv)
        exact ⟨w, hw, (ee v w hv (hl' w hw) true).2 e⟩
    rw [hc]
    exact Refines.refl
  choose s1 s2 h hs := by
    cases h with
    | some l => cases l <;> exact Refines.refl
    | none =>
      simp only [Oracle.classical]
      apply Refines.guard (decided_of hs)
      intro d
      have es v : s1 v = .ok true ↔ s2 v = .ok true := (hs v).ok_iff (d v) true
      apply Refines.ite_iff (exists_congr es)
      · rw [show (fun v => s1 v = .ok true) = (fun v => s2 v = .ok true) from funext fun v => propext (es v)]
        exact Refines.refl
      · exact Refines.undef
  apart _ := Refines.refl

end

/-- A context and a deeper one: the same world, and answers that refine. -/
structure CMono (c1 c2 : Ctx) : Prop where
  w : c1.w = c2.w
  O : OMono c1.O c2.O
  ev : ∀ σ ρ e, Refines (c1.ev σ ρ e) (c2.ev σ ρ e)
  mem : ∀ a b, Refines (c1.mem a b) (c2.mem a b)
  eq : ∀ a b, Refines (c1.eq a b) (c2.eq a b)
  app : ∀ a b, Refines (c1.app a b) (c2.app a b)

/-- One step of refinement of the same code over a context and a deeper one. -/
syntax "mono_step" : tactic
syntax "mono" : tactic
macro_rules | `(tactic| mono) => `(tactic| repeat' mono_step)
macro_rules | `(tactic| mono_step) => `(tactic| first | split | with_reducible first
  | exact Refines.refl
  | exact (‹CMono _ _›).ev _ _ _
  | exact (‹CMono _ _›).mem _ _
  | exact (‹CMono _ _›).eq _ _
  | exact (‹CMono _ _›).app _ _
  | (apply Refines.bind; intro _)
  | (apply Refines.bind)
  | apply Refines.map
  | apply Refines.ite
  | (apply Refines.mapM; intro _ _)
  | (apply Refines.filterM; intro _ _)
  | (apply Refines.foldlM; intro _ _ _)
  | apply Refines.anyOf
  | apply Refines.allOf
  | apply Refines.strictAll
  | exact Pointwise.nil
  | apply Pointwise.cons
  | apply Refines.pointwise_append
  | (apply Refines.forall₂_map; intro _ _)
  | (apply (‹CMono _ _›).O.choose; intro _)
  | exact (‹CMono _ _›).O.apart _
  | (apply (‹CMono _ _›).O.same <;> intro _)
  | exact (‹CMono _ _›).O.card _ _ _ _ (fun _ _ => (‹CMono _ _›).eq _ _) (fun _ => (‹CMono _ _›).mem _ _)
  | exact (‹CMono _ _›).O.finite _ _ _ _ (fun _ _ => (‹CMono _ _›).eq _ _) (fun _ => (‹CMono _ _›).mem _ _)
  | (intro _; skip))

namespace Ctx
variable {c1 c2 : Ctx} (h : CMono c1 c2)
include h

theorem lookup_mono : c1.lookup = c2.lookup := by
  funext ρ x; unfold Ctx.lookup; rw [h.w]

theorem arg_mono : c1.arg = c2.arg := by
  funext ρ e; unfold Ctx.arg; rw [h.w]

theorem mkSet_mono (vs) : Refines (c1.mkSet vs) (c2.mkSet vs) := by
  unfold Ctx.mkSet
  apply Refines.ite Refines.refl
  apply Refines.map; apply Refines.foldlM; intro out v _
  apply Refines.bind (Refines.anyOf (Refines.forall₂_map fun y _ => h.eq v y)); intro _; exact Refines.refl

theorem mkFcn_mono (g) : Refines (c1.mkFcn g) (c2.mkFcn g) := by
  unfold Ctx.mkFcn
  apply Refines.map; apply Refines.foldlM; intro out kv _
  apply Refines.bind (Refines.anyOf (Refines.forall₂_map fun y _ => h.eq _ _)); intro _; exact Refines.refl

theorem all_mono (S) {p1 p2 : Val → M Bool} (hp : ∀ v, Refines (p1 v) (p2 v)) :
    Refines (c1.all S p1) (c2.all S p2) := by
  unfold Ctx.all
  split
  · apply Refines.strictAll; apply Refines.forall₂_map; intro v _; exact hp v
  all_goals first
    | exact Refines.refl
    | exact h.O.all _ _ _ _ (fun v => h.mem _ _) hp

theorem any_mono (S) {p1 p2 : Val → M Bool} (hp : ∀ v, Refines (p1 v) (p2 v)) :
    Refines (c1.any S p1) (c2.any S p2) :=
  Refines.map _ (all_mono h S fun v => Refines.map _ (hp v))

theorem subseteq_mono (A B) : Refines (c1.subseteq A B) (c2.subseteq A B) :=
  all_mono h A fun v => h.mem v B

theorem update_mono (σ ρ) : ∀ f path e, Refines (c1.update σ ρ f path e) (c2.update σ ρ f path e)
  | f, [], e => by unfold Ctx.update; mono
  | f, k :: path, e => by
    unfold Ctx.update
    split
    · apply Refines.map; apply Refines.mapM; intro _ _
      apply Refines.bind (h.eq _ _); intro b
      apply Refines.ite
      · exact Refines.bind (update_mono σ ρ _ path e) fun _ => Refines.refl
      · exact Refines.refl
    · exact Refines.refl

end Ctx

macro_rules | `(tactic| mono_step) => `(tactic| with_reducible first
  | exact Ctx.mkSet_mono ‹CMono _ _› _
  | exact Ctx.mkFcn_mono ‹CMono _ _› _
  | exact Ctx.subseteq_mono ‹CMono _ _› _ _
  | (apply Ctx.all_mono ‹CMono _ _›; intro _)
  | (apply Ctx.any_mono ‹CMono _ _›; intro _))

namespace Ctx
variable {c1 c2 : Ctx} (h : CMono c1 c2)
include h

theorem binder_mono (σ ρ b x S body) :
    Refines (c1.binder σ ρ b x S body) (c2.binder σ ρ b x S body) := by
  unfold Ctx.binder
  cases b <;> dsimp only
  case select => cases S.seq? <;> dsimp only <;> mono
  all_goals mono

theorem strict1_mono (o S) : Refines (c1.strict1 o S) (c2.strict1 o S) := by
  unfold Ctx.strict1; mono

theorem strict2_mono (o A B) : Refines (c1.strict2 o A B) (c2.strict2 o A B) := by
  unfold Ctx.strict2; mono

theorem strict_mono (o vs) : Refines (c1.strict o vs) (c2.strict o vs) := by
  unfold Ctx.strict
  split
  all_goals first
    | exact mkSet_mono h _
    | exact strict1_mono h _ _
    | exact strict2_mono h _ _ _
    | mono

theorem unchanged_mono (σ ρ e) : Refines (c1.unchanged σ ρ e) (c2.unchanged σ ρ e) := by
  unfold Ctx.unchanged; mono

theorem force_mono (v) : Refines (c1.force v) (c2.force v) := by
  unfold Ctx.force; mono

theorem lookupIn_mono (a) : ∀ g, Refines (c1.lookupIn a g) (c2.lookupIn a g)
  | [] => Refines.refl
  | _ :: g => by unfold Ctx.lookupIn; apply Refines.bind (h.eq _ _); intro _; exact Refines.ite Refines.refl (lookupIn_mono a g)

end Ctx

macro_rules | `(tactic| mono_step) => `(tactic| with_reducible first
  | exact Ctx.strict_mono ‹CMono _ _› _ _
  | exact Ctx.binder_mono ‹CMono _ _› _ _ _ _ _ _
  | exact Ctx.update_mono ‹CMono _ _› _ _ _ _ _
  | exact Ctx.unchanged_mono ‹CMono _ _› _ _ _
  | exact Ctx.force_mono ‹CMono _ _› _
  | exact Ctx.lookupIn_mono ‹CMono _ _› _ _)

namespace Ctx
variable {c1 c2 : Ctx} (h : CMono c1 c2)
include h

theorem op_mono (σ ρ o args) : Refines (c1.op σ ρ o args) (c2.op σ ρ o args) := by
  unfold Ctx.op Ctx.op.strictOp
  rw [lookup_mono h, arg_mono h, h.w]
  mono

theorem eval_mono (σ ρ e) : Refines (c1.eval σ ρ e) (c2.eval σ ρ e) := by
  unfold Ctx.eval
  rw [lookup_mono h, h.w]
  cases e <;> dsimp only
  all_goals first
    | exact op_mono h _ _ _ _
    | mono

theorem member_mono (v S) : Refines (c1.member v S) (c2.member v S) := by
  unfold Ctx.member; mono

theorem equal_mono (a b) : Refines (c1.equal a b) (c2.equal a b) := by
  unfold Ctx.equal; mono

theorem apply_mono (f a) : Refines (c1.apply f a) (c2.apply f a) := by
  unfold Ctx.apply; mono

end Ctx

/-- At every depth, evaluating one level deeper answers alike where the
shallower evaluation answers. -/
theorem tie_mono (O w) (hO : OMono O O) : ∀ n, CMono (tie O w n) (tie O w (n + 1))
  | 0 => ⟨rfl, hO, fun _ _ _ => Refines.unknown, fun _ _ => Refines.unknown,
          fun _ _ => Refines.unknown, fun _ _ => Refines.unknown⟩
  | n + 1 =>
    have h := tie_mono O w hO n
    ⟨rfl, hO, fun σ ρ e => Refines.map _ (Ctx.eval_mono h σ ρ e), Ctx.member_mono h,
     Ctx.equal_mono h, Ctx.apply_mono h⟩

/-- Where an evaluation answers, a deeper one answers alike. -/
theorem sem_mono (O w) (hO : OMono O O) {n m} (hnm : n ≤ m) (σ ρ e) :
    Refines (sem O w n σ ρ e) (sem O w m σ ρ e) := by
  induction hnm with
  | refl => exact Refines.refl
  | step _ ih => exact ih.trans ((tie_mono O w hO _).ev σ ρ e)

/-- So the definition's value, where a depth gives one, is every deeper one's. -/
theorem sem_classical_mono (χ w) {n m} (hnm : n ≤ m) {σ ρ e v}
    (h : sem (.classical χ) w n σ ρ e = .ok v) : sem (.classical χ) w m σ ρ e = .ok v := by
  have := sem_mono (.classical χ) w (mono_classical χ) hnm σ ρ e
  rw [h] at this
  exact this

end Ref
